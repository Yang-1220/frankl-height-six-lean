import AcceptanceSlotAdapter
import AcceptanceSelected

/-! Concrete line-indexed finite schedule for the original Section 4.
    A source is the pair (A,M); the preference and globally fixed
    generators are data. Noise is determined on actual cyclic choices
    *before* ticket routing. No degree/capacity assumption. -/
namespace AcceptanceSchedule
open FranklGenerators FranklDouble FranklSingle FranklSelected FranklNoise
open FranklRankThreeCore AcceptanceTicketFibers AcceptanceSlotAdapter
open Classical

structure Plan (α : Type) where
  R : Slot α → Region α
  g : Slot α → α
  q : Slot α → α
  x : Region α → α
  y : Region α → α
  z : Region α → α

structure Inc (α : Type) where
  p : Slot α
  u : α
  v : α
  w : α

variable {α : Type} {F : Region α → Prop} {lt : Preference α}
variable {P : Plan α} {ps : List (Slot α)} {a b : Ends α}
variable {B M R D : Region α} {e : Inc α} {t : List (Inc α)}

structure Ready (F : Region α → Prop) (lt : Preference α)
    (P : Plan α) (p : Slot α) : Prop where
  src : Source F p.1 p.2 (P.R p) (P.g p) (P.q p)
  least : Least F lt p.1 p.2 (P.R p) (P.g p) (P.q p)
  gen : tri F (P.x (P.R p)) (P.y (P.R p)) (P.z (P.R p)) = P.R p

/-- Use one fixed generating pair per line, allowing both hit orientations. -/
def Coherent (a b : Ends α) (P : Plan α) (ps : List (Slot α)) : Prop :=
  ∀ p ∈ ps, (P.g p = a p.1 ∧ P.q p = b p.1) ∨
             (P.g p = b p.1 ∧ P.q p = a p.1)

def batch (P : Plan α) (p : Slot α) : List (Inc α) :=
  let R := P.R p
  [⟨p,P.x R,P.y R,P.z R⟩, ⟨p,P.y R,P.x R,P.z R⟩, ⟨p,P.z R,P.x R,P.y R⟩]

def target (F : Region α → Prop) (P : Plan α) (e : Inc α) :=
  span2 F e.u (P.q e.p)

def plane (F : Region α → Prop) (P : Plan α) (e : Inc α) :=
  tri F (P.g e.p) e.v e.w

def Listed (F : Region α → Prop) (lt : Preference α) (P : Plan α)
    (t : List (Inc α)) : Prop :=
  ∀ e ∈ t, Ready F lt P e.p ∧ tri F e.u e.v e.w = P.R e.p

def Distinct (F : Region α → Prop) (P : Plan α) (t : List (Inc α)) : Prop :=
  t.Pairwise (fun e d => e.p ≠ d.p ∨ target F P e ≠ target F P d)

theorem origin {p : Slot α} (h : e ∈ batch P p) : e.p = p := by
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> rfl

theorem listed (hr : ∀ p ∈ ps, Ready F lt P p) :
    Listed F lt P (ps.flatMap (batch P)) := by
  intro e he
  obtain ⟨p,hp,hh⟩ := List.mem_flatMap.mp he
  have h := hr p hp
  have hg := h.gen
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl
  · exact ⟨h,hg⟩
  · refine ⟨h,?_⟩
    have H (x y z : α) : tri F y x z = tri F x y z := by
      unfold tri
      apply congrArg (cl F)
      funext t
      simp [labels,or_left_comm]
    exact (H _ _ _).trans hg
  · refine ⟨h,?_⟩
    have H (x y z : α) : tri F z x y = tri F x y z := by
      unfold tri
      apply congrArg (cl F)
      funext t
      simp [labels,or_comm,or_left_comm]
    exact (H _ _ _).trans hg

theorem distinct (hr : ∀ p ∈ ps, Ready F lt P p) (hn : ps.Nodup) :
    Distinct F P (ps.flatMap (batch P)) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.nodup_cons.mp hn
    have h := hr p (by simp)
    have hT := ih (fun y hy => hr y (by simp [hy])) ht
    apply List.pairwise_append.mpr
    refine ⟨?_,hT,?_⟩
    · obtain ⟨hu,hv,hw⟩ := h.src.distinct_lines h.gen
      simp [batch, List.pairwise_cons,target,hu,hv,hw]
    · intro e he d hd
      obtain ⟨q,hq,hd'⟩ := List.mem_flatMap.mp hd
      left
      rw [origin he,origin hd']
      exact fun hq' => hp (hq'.symm ▸ hq)

def sched (F : Region α → Prop) (P : Plan α) (t : List (Inc α)) : Schedule α :=
  fun B M R u q => ∃ e ∈ t, target F P e = B ∧ e.p.2 = M ∧
    P.R e.p = R ∧ e.u = u ∧ P.q e.p = q

theorem sched_sound (h : Listed F lt P t) : Sound F lt (sched F P t) := by
  rintro _ _ _ _ _ ⟨e,he,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨hr,hgen⟩ := h e he
  exact ⟨e.p.1,P.g e.p,e.v,e.w,hr.src,hr.least,hgen,rfl⟩

noncomputable def offer (F : Region α → Prop) (P : Plan α) (t : List (Inc α))
    (e : Inc α) : Candidate (Slot α) :=
  if Busy (sched F P t) (target F P e) e.p.2 (P.R e.p)
  then .noisy (target F P e,e.p.2)
  else .clean (target F P e,plane F P e)

noncomputable def row (F : Region α → Prop) (P : Plan α) (t : List (Inc α))
    (p : Slot α) : Choices (Slot α) :=
  let R := P.R p
  (offer F P t ⟨p,P.x R,P.y R,P.z R⟩,
   offer F P t ⟨p,P.y R,P.x R,P.z R⟩,
   offer F P t ⟨p,P.z R,P.x R,P.y R⟩)

noncomputable def bucket (F : Region α → Prop) (P : Plan α) (t : List (Inc α))
    (j : Key α) : List (Inc α) :=
  t.filter (fun e => decide (key (offer F P t e) = j))

theorem demand_count (F : Region α → Prop) (P : Plan α) (t : List (Inc α))
    (ps : List (Slot α)) (j : Key α) :
    count (ps.map (row F P t)) (fun c => demand c j) =
      fiber (ps.flatMap (batch P)) (fun e => key (offer F P t e)) j := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, batch,List.cons_append,List.nil_append,
      row,demand,fiber,count,List.sum_cons] at ih ⊢
    omega

theorem bucket_card (F : Region α → Prop) (P : Plan α) (ps : List (Slot α)) (j : Key α) :
    let t := ps.flatMap (batch P)
    count (ps.map (row F P t)) (fun c => demand c j) = (bucket F P t j).length := by
  intro t
  rw [demand_count]
  change fiber t (fun e => key (offer F P t e)) j = _
  unfold bucket
  suffices aux : ∀ us : List (Inc α), fiber us (fun e => key (offer F P t e)) j =
      (us.filter (fun e => decide (key (offer F P t e) = j))).length from aux t
  intro us
  induction us with
  | nil => rfl
  | cons e es ih =>
    change hit (key (offer F P t e)) j + fiber es (fun e => key (offer F P t e)) j = _
    rw [ih]
    by_cases h : key (offer F P t e) = j <;> simp [hit,h,Nat.add_comm]

theorem clean_mem : e ∈ bucket F P t (.clean (B,D)) ↔
    e ∈ t ∧ ¬ Busy (sched F P t) (target F P e) e.p.2 (P.R e.p) ∧
    target F P e = B ∧ plane F P e = D := by
  unfold bucket offer
  rw [List.mem_filter, decide_eq_true_eq]
  by_cases hh : Busy (sched F P t) (target F P e) e.p.2 (P.R e.p) <;> simp [key,hh]

theorem noisy_mem : e ∈ bucket F P t (.noisy (B,M)) ↔
    e ∈ t ∧ Busy (sched F P t) (target F P e) e.p.2 (P.R e.p) ∧
    target F P e = B ∧ e.p.2 = M := by
  unfold bucket offer
  rw [List.mem_filter, decide_eq_true_eq]
  by_cases hh : Busy (sched F P t) (target F P e) e.p.2 (P.R e.p) <;> simp [key,hh]

def joined (F : Region α → Prop) (B D : Region α) := cl F (merge B D)

theorem clean_data (hl : Listed F lt P t)
    (h : e ∈ bucket F P t (.clean (B,D))) :
    target F P e = B ∧ e.p.2 = joined F B D ∧
    sched F P t B (joined F B D) (P.R e.p) e.u (P.q e.p) ∧
    ¬ Busy (sched F P t) B (joined F B D) (P.R e.p) ∧
    Source F e.p.1 (joined F B D) (P.R e.p) (P.g e.p) (P.q e.p) ∧
    Cyclic F (joined F B D) (P.R e.p) B D e.u e.v e.w := by
  obtain ⟨he,hn,hb,hd⟩ := clean_mem.mp h
  obtain ⟨hr,hg⟩ := hl e he
  have c : Cyclic F e.p.2 (P.R e.p) B D e.u e.v e.w := by
    rw [← hb,← hd]
    exact hr.src.cyclic hg
  have eq : e.p.2 = joined F B D := c.join.symm
  refine ⟨hb,eq,⟨e,he,hb,eq,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · rwa [← eq,← hb]
  · rw [← eq]; exact hr.src
  · rw [← eq]; exact c

theorem clean_triple (ho : Order4 F lt) (hl : Listed F lt P t)
    {d f : Inc α}
    (he : e ∈ bucket F P t (.clean (B,D)))
    (hd : d ∈ bucket F P t (.clean (B,D)))
    (hf : f ∈ bucket F P t (.clean (B,D))) :
    e.p = d.p ∨ e.p = f.p ∨ d.p = f.p := by
  obtain ⟨_,e₂,ej,ec,es,_⟩ := clean_data hl he
  obtain ⟨_,d₂,dj,dc,ds,_⟩ := clean_data hl hd
  obtain ⟨_,f₂,fj,_,fs,_⟩ := clean_data hl hf
  rcases scheduled_clean_at_most_two ho (sched_sound hl) ej dj fj ec dc es ds fs
    with hh|hh|hh
  · exact Or.inl (Prod.ext hh (e₂.trans d₂.symm))
  · exact Or.inr (Or.inl (Prod.ext hh (e₂.trans f₂.symm)))
  · exact Or.inr (Or.inr (Prod.ext hh (d₂.trans f₂.symm)))

theorem clean_size (ho : Order4 F lt) (hl : Listed F lt P t) (hn : Distinct F P t)
    (B D : Region α) : (bucket F P t (.clean (B,D))).length ≤ 2 := by
  let xs := bucket F P t (.clean (B,D))
  have hdist : Distinct F P xs := List.Pairwise.sublist List.filter_sublist hn
  have hpair : xs.Pairwise (fun e d => e.p ≠ d.p) := by
    apply List.Pairwise.imp_of_mem _ hdist
    intro e d he hd h
    exact h.resolve_right (fun hn' =>
      hn' ((clean_mem.mp he).2.2.1.trans (clean_mem.mp hd).2.2.1.symm))
  have htr : ∀ e ∈ xs, ∀ d ∈ xs, ∀ f ∈ xs,
      e.p = d.p ∨ e.p = f.p ∨ d.p = f.p :=
    fun _ he _ hd _ hf => clean_triple ho hl he hd hf
  change xs.length ≤ 2
  clear hdist
  generalize xs = ys at hpair htr ⊢
  cases ys with
  | nil => simp
  | cons e es =>
    cases es with
    | nil => simp
    | cons d ds =>
      cases ds with
      | nil => simp
      | cons f fs =>
        obtain ⟨he,ht⟩ := List.pairwise_cons.mp hpair
        obtain ⟨hd,_⟩ := List.pairwise_cons.mp ht
        rcases htr e (by simp) d (by simp) f (by simp) with eq|eq|eq
        · exact False.elim (he d (by simp) eq)
        · exact False.elim (he f (by simp) eq)
        · exact False.elim (hd f (by simp) eq)

def groupQ (P : Plan α) (us : List (Inc α)) := us.map (fun e => P.q e.p)

theorem busy_at (h : e ∈ bucket F P t (.noisy (B,M))) :
    Busy (sched F P t) B M (P.R e.p) := by
  obtain ⟨_,hb,ht,hm⟩ := noisy_mem.mp h
  rwa [← ht,← hm]

theorem noisy_inc (ho : Order4 F lt) (hl : Listed F lt P t)
    {d : Inc α} (he : e ∈ bucket F P t (.noisy (B,M)))
    (hd : d ∈ bucket F P t (.noisy (B,M))) :
    P.R d.p = P.R e.p ∧ d.u = e.u := by
  have hs := sched_sound hl
  have eq := (busy_at hd).unique hs ho (busy_at he)
  obtain ⟨ht,_,hb,hm⟩ := noisy_mem.mp he
  obtain ⟨ht',_,hb',hm'⟩ := noisy_mem.mp hd
  have hh : AtLine F lt B M (P.R e.p) e.u (P.q e.p) :=
    hs _ _ _ _ _ ⟨e,ht,hb,hm,rfl,rfl,rfl⟩
  have hh' : AtLine F lt B M (P.R e.p) d.u (P.q d.p) :=
    hs _ _ _ _ _ ⟨d,ht',hb',hm',eq,rfl,rfl⟩
  exact ⟨eq,hh'.intersection_unique hh⟩

theorem noisy_distinct (ho : Order4 F lt) (hl : Listed F lt P t)
    (hn : Distinct F P t) (B M : Region α) :
    (groupQ P (bucket F P t (.noisy (B,M)))).Nodup := by
  have hd : Distinct F P (bucket F P t (.noisy (B,M))) :=
    List.Pairwise.sublist List.filter_sublist hn
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ hd
  intro e d he h' hpair heq
  obtain ⟨hR,_⟩ := noisy_inc ho hl he h'
  obtain ⟨ht,_,hb,_⟩ := noisy_mem.mp he
  obtain ⟨ht',_,hb',_⟩ := noisy_mem.mp h'
  have hr := (hl e ht).1.src
  have hr' := (hl d ht').1.src
  change P.q e.p = P.q d.p at heq
  rw [hR,← heq] at hr'
  obtain ⟨ha,hm⟩ := same_source hr hr'
  exact hpair.elim (fun hne => hne (Prod.ext ha.symm hm.symm))
    (fun hne => hne (hb.trans hb'.symm))

theorem busy_member {u q : α} (h : Busy (sched F P t) B M R)
    (hs : sched F P t B M R u q) :
    q ∈ groupQ P (bucket F P t (.noisy (B,M))) := by
  obtain ⟨e,he,hb,hm,hr,_,hq⟩ := hs
  refine List.mem_map.mpr ⟨e,noisy_mem.mpr ⟨he,?_,hb,hm⟩,hq⟩
  rwa [hb,hm,hr]

theorem noisy_ge_two (h : Busy (sched F P t) B M R) :
    2 ≤ (groupQ P (bucket F P t (.noisy (B,M)))).length := by
  have hcopy := h
  obtain ⟨_,q,_,q',hr,hs,hne⟩ := h
  have hm := busy_member hcopy hr
  have hm' := busy_member hcopy hs
  generalize groupQ P (bucket F P t (.noisy (B,M))) = L at hm hm' ⊢
  cases L with
  | nil => simp at hm
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hm hm'
      exact False.elim (hne (hm.trans hm'.symm))
    | cons y ys => simp

theorem noisy_group (ho : Order4 F lt) (hl : Listed F lt P t)
    (he : e ∈ bucket F P t (.noisy (B,M))) :
    Group F M (P.R e.p) B e.u (groupQ P (bucket F P t (.noisy (B,M)))) := by
  intro j hj
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hj
  obtain ⟨hr,hu⟩ := noisy_inc ho hl he hd
  obtain ⟨ht,_,hb,hm⟩ := noisy_mem.mp hd
  refine ⟨d.p.1,P.g d.p,?_,?_⟩
  · rw [← hm,← hr]
    exact (hl d ht).1.src
  · rw [← hu]
    exact hb

theorem schedule_data (ho : Order4 F lt) (hr : ∀ p ∈ ps, Ready F lt P p)
    (hn : ps.Nodup) (j : Key α) :
    SourceData F (ps.map (row F P (ps.flatMap (batch P)))) j := by
  have hl := listed hr
  have hd := distinct hr hn
  cases j with
  | clean p =>
    obtain ⟨B,D⟩ := p
    simp only [SourceData,bucket_card]
    refine ⟨clean_size ho hl hd B D, ?_⟩
    intro hpos
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hpos)
    obtain ⟨_,_,_,_,s,c⟩ := clean_data hl he
    exact ⟨_,_,_,_,_,s.target,c⟩
  | noisy p =>
    obtain ⟨B,M⟩ := p
    simp only [SourceData,bucket_card]
    intro hpos
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hpos)
    exact ⟨_,_,_,_,_,noisy_group ho hl he,(hl e (noisy_mem.mp he).1).2,
      noisy_distinct ho hl hd B M,noisy_ge_two (busy_at he),List.length_map _⟩
  | doubleHit _ => trivial

/-- A finite support for the keys exists constructively given decidable
equality; no global enumeration of regions is required. -/
theorem support {δ : Type} (xs : List δ) :
    ∃ ys : List δ, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨[],by simp,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,hy,hm⟩ := ih
    by_cases h : x ∈ ys
    · refine ⟨ys,hy,?_⟩
      intro z
      rw [List.mem_cons]
      exact ⟨fun hz => Or.inr ((hm z).mp hz),
        fun hz => hz.elim (fun e => e.symm ▸ h) ((hm z).mpr)⟩
    · exact ⟨x :: ys,List.nodup_cons.mpr ⟨h,hy⟩,fun z => by simp only [List.mem_cons,hm z]⟩

def rowKeys (c : Choices (Slot α)) : List (Key α) :=
  [key c.1,key c.2.1,key c.2.2]

theorem key_support (ss : List (Choices (Slot α))) (ds : List (Slot α))
    (dest : Slot α → Slot α) :
    ∃ ks : List (Key α), ks.Nodup ∧ (∀ c ∈ ss, covered ks c) ∧
      (∀ p ∈ ds, Bucket.doubleHit (dest p) ∈ ks) := by
  obtain ⟨ks,hn,hm⟩ := support (ss.flatMap rowKeys ++ ds.map (fun p => Bucket.doubleHit (dest p)))
  refine ⟨ks,hn,?_,?_⟩
  · intro c hc
    have hh : ∀ j ∈ rowKeys c, j ∈ ks :=
      fun j hj => (hm j).mpr (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨c,hc,hj⟩)))
    exact ⟨hh _ (by simp [rowKeys]),hh _ (by simp [rowKeys]),hh _ (by simp [rowKeys])⟩
  · intro p hp
    exact (hm _).mpr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,hp,rfl⟩)))

/-- The anchor choice at a geometric line is fixed for all its targets.
A hit can be at either endpoint. The plan has one global generator per R. -/
structure Fixed (F : Region α → Prop) (lt : Preference α) (a b : Ends α)
    (P : Plan α) (ps : List (Slot α)) : Prop where
  endpoints : Endpoints F a b
  side : Coherent a b P ps
  ready : ∀ p ∈ ps, Ready F lt P p

theorem fixed_priority (h : Fixed F lt a b P ps) {p : Slot α} (hp : p ∈ ps)
    (K : List α) (hk : Minimum F p.1 p.2 K) :
    cl F (labels K) (a p.1) ∨ cl F (labels K) (b p.1) := by
  have hv := (h.ready p hp).src.priority _ hk
  rcases h.side p hp with ⟨h1,h2⟩|⟨h1,h2⟩
  · rwa [h1,h2] at hv
  · rw [h1,h2] at hv
    exact Or.symm hv

/-- Full schedule-to-slots bridge: no clean/noisy classification,
clean degree bound, endpoint enumeration, keys, or aggregate charge
inequality is assumed. The source selection and spare inventory remain
inputs. Distinctness is per (line,target) on each source side. -/
theorem scheduled_tickets (hc : ClosedWhenGood F) (hp : UniformPairs F)
    (ho : Order4 F lt) (h : Fixed F lt a b P ps) (hne : ps.Nodup)
    (ds : List (Slot α)) (dest : Slot α → Slot α)
    (slots : List (Slot α)) (hn : slots.Nodup) (hv : Complete F a b slots)
    (hd : ds.Nodup) (hrec : ∀ p ∈ ds, ∃ w, Receipt F p.1 p.2 (dest p).1 (dest p).2 w) :
    ∃ T : List (Slot α), T.Sublist slots ∧ T.Nodup ∧
      (∀ p ∈ T, Spare F a b p.1 p.2) ∧ ps.length + ds.length ≤ T.length := by
  let ss := ps.map (row F P (ps.flatMap (batch P)))
  obtain ⟨ks,hks,hs,hds⟩ := key_support ss ds dest
  obtain ⟨T,hT,hnd,hsp,hl⟩ := geometric_tickets hc hp h.endpoints ks hks ss ds dest
    slots hn hv hd hrec hs hds (fun j _ => schedule_data ho h.ready hne j)
  exact ⟨T,hT,hnd,hsp,by simpa only [ss,List.length_map] using hl⟩

end AcceptanceSchedule

#print axioms AcceptanceSchedule.distinct
#print axioms AcceptanceSchedule.clean_size
#print axioms AcceptanceSchedule.noisy_distinct
#print axioms AcceptanceSchedule.noisy_ge_two
#print axioms AcceptanceSchedule.noisy_group
#print axioms AcceptanceSchedule.schedule_data
#print axioms AcceptanceSchedule.key_support
#print axioms AcceptanceSchedule.fixed_priority
#print axioms AcceptanceSchedule.scheduled_tickets

