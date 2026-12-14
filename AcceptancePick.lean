import AcceptanceSchedule

/-! Section 4 adapter: no selected order, chosen Plan, or uniform generating
triple is supplied. Construct all three from any list covering the closed
sets and a single-hit existence certificate in either fixed orientation. -/
namespace AcceptanceSchedule
open FranklGenerators FranklDouble FranklSingle FranklSelected AcceptanceSlotAdapter
open Classical
variable {α : Type} {F : Region α → Prop} {a b : Ends α}
variable {fs : List (Region α)} {ps : List (Slot α)}

noncomputable def prefer (fs : List (Region α)) : Preference α :=
  fun x y => fs.idxOf x < fs.idxOf y

def FlatCover (F : Region α → Prop) (fs : List (Region α)) : Prop :=
  ∀ x, F x → x ∈ fs

theorem order_of_cover (hf : FlatCover F fs) : Order4 F (prefer fs) := by
  refine ⟨fun X _ => Nat.lt_irrefl _, ?_, fun _ _ _ _ _ _ h h' => Nat.lt_trans h h'⟩
  intro X Y hx hy hne
  have h₁ : fs.idxOf X < fs.length :=
    List.idxOf_lt_length_iff.mpr (hf X (depth_closed F hx.1))
  have h₂ : fs.idxOf Y < fs.length :=
    List.idxOf_lt_length_iff.mpr (hf Y (depth_closed F hy.1))
  have ne : fs.idxOf X ≠ fs.idxOf Y := by
    intro he
    apply hne
    exact (List.getElem_idxOf h₁).symm.trans
      ((show fs[fs.idxOf X] = fs[fs.idxOf Y] from by simp [he]).trans
        (List.getElem_idxOf h₂))
  unfold prefer
  omega

theorem least_nat {δ : Type} (xs : List δ) (f : δ → Nat) (P : δ → Prop)
    (h : ∃ x ∈ xs, P x) : ∃ x ∈ xs, P x ∧ ∀ y ∈ xs, P y → ¬ f y < f x := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ht : ∃ x ∈ xs, P x
    · obtain ⟨x,hx,hp,hmin⟩ := ih ht
      by_cases ha : P a ∧ f a < f x
      · refine ⟨a,by simp,ha.1,?_⟩
        intro y hy hpy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact Nat.lt_irrefl _
        · exact fun hlt => hmin y hy hpy (Nat.lt_trans hlt ha.2)
      · refine ⟨x,by simp [hx],hp,?_⟩
        intro y hy hpy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact fun hlt => ha ⟨hpy,hlt⟩
        · exact hmin y hy hpy
    · obtain ⟨x,hx,hp⟩ := h
      have he : x = a := (List.mem_cons.mp hx).resolve_right (fun hx' => ht ⟨x,hx',hp⟩)
      subst x
      refine ⟨a,by simp,hp,?_⟩
      intro y hy hpy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Nat.lt_irrefl _
      · exact False.elim (ht ⟨y,hy,hpy⟩)

def Hits (F : Region α → Prop) (a b : Ends α) (p : Slot α) (R : Region α) :=
  Source F p.1 p.2 R (a p.1) (b p.1) ∨ Source F p.1 p.2 R (b p.1) (a p.1)

theorem best_hit (hf : FlatCover F fs) (p : Slot α) (h : ∃ R, Hits F a b p R) :
    ∃ R g q, Source F p.1 p.2 R g q ∧ Least F (prefer fs) p.1 p.2 R g q ∧
      ((g = a p.1 ∧ q = b p.1) ∨ (g = b p.1 ∧ q = a p.1)) := by
  have sub : ∀ R, Hits F a b p R → R ∈ fs :=
    fun R hr => hf R (hr.elim Source.inside Source.inside)
  obtain ⟨R,hr⟩ := h
  obtain ⟨S,_,hs,hmin⟩ := least_nat fs (fun R => fs.idxOf R) (Hits F a b p)
    ⟨R,sub R hr,hr⟩
  rcases hs with hs|hs
  · exact ⟨S,_,_,hs,fun T ht => hmin T (sub T ht) ht,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨S,_,_,hs,fun T ht => hmin T (sub T ht.symm) ht.symm,Or.inr ⟨rfl,rfl⟩⟩

theorem fixed_of_hits (hf : FlatCover F fs) (he : Endpoints F a b)
    (hs : ∀ p ∈ ps, ∃ R, Hits F a b p R) :
    ∃ P, Fixed F (prefer fs) a b P ps := by
  have src : ∀ p : Slot α, ∃ t : Region α × α × α, p ∈ ps →
      Source F p.1 p.2 t.1 t.2.1 t.2.2 ∧
      Least F (prefer fs) p.1 p.2 t.1 t.2.1 t.2.2 ∧
      ((t.2.1 = a p.1 ∧ t.2.2 = b p.1) ∨ (t.2.1 = b p.1 ∧ t.2.2 = a p.1)) := by
    intro p
    by_cases h : p ∈ ps
    · obtain ⟨R,g,q,hg⟩ := best_hit hf p (hs p h)
      exact ⟨(R,g,q),fun _ => hg⟩
    · exact ⟨(p.1,a p.1,b p.1),fun h' => False.elim (h h')⟩
  obtain ⟨sel, hsel⟩ := Classical.skolem.mp src
  have bases : ∀ R : Region α, ∃ t : α × α × α,
      (∃ x y z, tri F x y z = R) → tri F t.1 t.2.1 t.2.2 = R := by
    intro R
    by_cases h : ∃ x y z, tri F x y z = R
    · obtain ⟨x,y,z,hg⟩ := h
      exact ⟨(x,y,z),fun _ => hg⟩
    · exact ⟨(a R,a R,a R),fun h' => False.elim (h h')⟩
  obtain ⟨bas,hbas⟩ := Classical.skolem.mp bases
  let P : Plan α := ⟨fun p => (sel p).1,fun p => (sel p).2.1,fun p => (sel p).2.2,
    fun R => (bas R).1,fun R => (bas R).2.1,fun R => (bas R).2.2⟩
  refine ⟨P,he,fun p hp => (hsel p hp).2.2,?_⟩
  intro p hp
  obtain ⟨s,hmin,_⟩ := hsel p hp
  obtain ⟨x,y,z,_,hg⟩ := s.witness
  exact ⟨s,hmin,hbas (P.R p) ⟨x,y,z,hg⟩⟩

/-- A minimum-cost three event for which every minimum payment hits
at least one endpoint of the fixed basis. -/
def Stranded (F : Region α → Prop) (a b : Ends α) (p : Slot α) : Prop :=
  F p.1 ∧ F p.2 ∧ a p.1 ≠ b p.1 ∧ span2 F (a p.1) (b p.1) = p.1 ∧
  (∃ x y z, Minimum F p.1 p.2 [x,y,z]) ∧
  (∀ L, Minimum F p.1 p.2 L → cl F (labels L) (a p.1) ∨ cl F (labels L) (b p.1))

def DoubleCase (F : Region α → Prop) (a b : Ends α) (p : Slot α) :=
  DoubleHit F (a p.1) (b p.1) p.1 p.2

theorem length_three {L : List α} (h : L.length = 3) : ∃ x y z, L = [x,y,z] := by
  cases L with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      cases ys with
      | nil => simp at h
      | cons z zs =>
        have he : zs = [] := by simpa using h
        exact ⟨x,y,z,by rw [he]⟩

theorem single_case (hc : ClosedWhenGood F) (cap : Cap F 5) (hp : UniformPairs F)
    {p : Slot α} (h : Stranded F a b p) (hs : ¬ DoubleCase F a b p) :
    ∃ R, Hits F a b p R := by
  obtain ⟨ha,hm,hab,hline,⟨x,y,z,hmin⟩,priority⟩ := h
  have ex : ∃ L, Minimum F p.1 p.2 L ∧
      ¬ (cl F (labels L) (a p.1) ∧ cl F (labels L) (b p.1)) := by
    apply Classical.byContradiction
    intro no
    exact hs (fun K hk => Classical.byContradiction (fun bad => no ⟨K,hk,bad⟩))
  obtain ⟨L,hL,hbad⟩ := ex
  have hlen : L.length = 3 :=
    Nat.le_antisymm (hL.2 _ hmin.1) (hmin.2 _ hL.1)
  obtain ⟨u,v,w,rfl⟩ := length_three hlen
  refine ⟨tri F u v w,?_⟩
  rcases priority _ hL with h1|h2
  · exact Or.inl ⟨hc,cap,hp,hab,hline,ha,hm,⟨u,v,w,hL,rfl⟩,h1,
      fun h2 => hbad ⟨h1,h2⟩,priority⟩
  · exact Or.inr ⟨hc,cap,hp,Ne.symm hab,(span2_swap F _ _).trans hline,ha,hm,
      ⟨u,v,w,hL,rfl⟩,h2,fun h1 => hbad ⟨h1,h2⟩,fun K hk => (priority K hk).symm⟩

theorem double_case (hc : ClosedWhenGood F) (cap : Cap F 5) (hp : UniformPairs F)
    {p : Slot α} (h : Stranded F a b p) (hd : DoubleCase F a b p) :
    ∃ d : Slot α, ∃ w, Receipt F p.1 p.2 d.1 d.2 w := by
  obtain ⟨ha,hm,hab,hline,⟨x,y,z,hmin⟩,_⟩ := h
  exact ⟨(span2 F x y,step F p.1 z),z,
    double_receipt F hc cap hp hab hline.symm ha hm hmin hd⟩

theorem split_length {δ : Type} (xs : List δ) (f : δ → Bool) :
    (xs.filter (fun x => !f x)).length + (xs.filter f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f x <;> simp [hx] <;> omega

/-- End-to-end transfer starting with the actual NoDup list of unpaid
targets (line,closed set). No prechosen sources, schedule, preference,
key support, or degree inequality. -/
theorem stranded_tickets (hc : ClosedWhenGood F) (cap : Cap F 5) (hp : UniformPairs F)
    (hf : FlatCover F fs) (he : Endpoints F a b)
    (hps : ps.Nodup) (hbad : ∀ p ∈ ps, Stranded F a b p)
    (slots : List (Slot α)) (hn : slots.Nodup) (hv : Complete F a b slots) :
    ∃ T : List (Slot α), T.Sublist slots ∧ T.Nodup ∧
      (∀ p ∈ T, Spare F a b p.1 p.2) ∧ ps.length ≤ T.length := by
  let f := fun p => decide (DoubleCase F a b p)
  let singles := ps.filter (fun p => !f p)
  let doubles := ps.filter f
  have hs : ∀ p ∈ singles, ∃ R, Hits F a b p R := by
    intro p h
    obtain ⟨hmem,hflag⟩ := List.mem_filter.mp h
    apply single_case hc cap hp (hbad p hmem)
    simpa [f] using hflag
  obtain ⟨P,hfix⟩ := fixed_of_hits hf he hs
  have hd : ∀ p : Slot α, ∃ d : Slot α, p ∈ doubles →
      ∃ w, Receipt F p.1 p.2 d.1 d.2 w := by
    intro p
    by_cases h : p ∈ doubles
    · obtain ⟨hmem,hflag⟩ := List.mem_filter.mp h
      have hdbl : DoubleCase F a b p := of_decide_eq_true hflag
      obtain ⟨d,hw⟩ := double_case hc cap hp (hbad p hmem) hdbl
      exact ⟨d,fun _ => hw⟩
    · exact ⟨p,fun h' => False.elim (h h')⟩
  obtain ⟨dest,hdest⟩ := Classical.skolem.mp hd
  have ns : singles.Nodup := hps.sublist List.filter_sublist
  have nd : doubles.Nodup := hps.sublist List.filter_sublist
  obtain ⟨T,hT,nt,st,hsize⟩ := scheduled_tickets hc hp (order_of_cover hf)
    hfix ns doubles dest slots hn hv nd hdest
  have hl : singles.length + doubles.length = ps.length := split_length ps f
  exact ⟨T,hT,nt,st,hl ▸ hsize⟩

end AcceptanceSchedule

#print axioms AcceptanceSchedule.order_of_cover
#print axioms AcceptanceSchedule.least_nat
#print axioms AcceptanceSchedule.best_hit
#print axioms AcceptanceSchedule.fixed_of_hits
#print axioms AcceptanceSchedule.single_case
#print axioms AcceptanceSchedule.double_case
#print axioms AcceptanceSchedule.stranded_tickets

