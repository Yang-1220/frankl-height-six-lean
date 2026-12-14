import AcceptanceTicketFibers
import AcceptanceNoise

/-!
Original line-indexed proof, Section 4. A slot is an actual (line,closed set)
pair, not a copy tagged by a source. Clean and double labels are (B,D).
A noisy label is (B,M), where M is the join, not the individual witness D.
No comparison or computability on predicate-valued regions is required.
-/
namespace AcceptanceSlotAdapter
open FranklGenerators FranklDouble FranklSingle FranklNoise
open FranklRankThreeCore AcceptanceTicketFibers
open Classical

abbrev Slot (α : Type) := Region α × Region α
abbrev Key (α : Type) := Bucket (Slot α)
abbrev Ends (α : Type) := Region α → α

variable {α : Type} {F : Region α → Prop} {a b : Ends α}
variable {B D M A R : Region α} {k k' : Key α}

/-- A proper join is required: an unbounded union must not become a
spurious top by taking the intersection over an empty family. -/
inductive Tagged (F : Region α → Prop) (a b : Ends α)
    (B D : Region α) : Key α → Prop where
  | clean {M R : Region α} {u v w : α}
      (hm : F M) (c : Cyclic F M R B D u v w) :
      Tagged F a b B D (.clean (B,D))
  | noisy {M : Region α} {t v w : α}
      (hm : F M) (hl : Exact F B 2) (h : Witness F M B D t v w)
      (ha : ¬ D (a B)) (hb : ¬ D (b B)) :
      Tagged F a b B D (.noisy (B,M))
  | doubleHit {A M : Region α} {w : α}
      (d : Receipt F A M B D w) :
      Tagged F a b B D (.doubleHit (B,D))

theorem tag_unique (h : Tagged F a b B D k) (h' : Tagged F a b B D k') : k = k' := by
  cases h with
  | clean _ c =>
    cases h' with
    | clean => rfl
    | noisy _ _ t _ _ => exact False.elim (t.excludes_plane c.plane)
    | doubleHit d => exact False.elim (c.excludes_double d)
  | noisy _ _ t _ _ =>
    cases h' with
    | clean _ c => exact False.elim (t.excludes_plane c.plane)
    | noisy _ _ t' _ _ => rw [t.recovers_target t']
    | doubleHit d => exact False.elim (t.excludes_plane d.plane)
  | doubleHit d =>
    cases h' with
    | clean _ c => exact False.elim (c.excludes_double d)
    | noisy _ _ t _ _ => exact False.elim (t.excludes_plane d.plane)
    | doubleHit => rfl

def Endpoints (F : Region α → Prop) (a b : Ends α) : Prop :=
  ∀ B, Exact F B 2 → B (a B) ∧ B (b B) ∧ a B ≠ b B

/-- The actual lower-witness condition. In particular, *any* minimum
representation of length >=2 is excluded, not just one selected payment. -/
structure Spare (F : Region α → Prop) (a b : Ends α)
    (B D : Region α) : Prop where
  line : Exact F B 2
  closed : F D
  high : Exact F D 3 ∨ Exact F D 4
  left : ¬ D (a B)
  right : ¬ D (b B)
  bounded : Good F (merge B D)
  unpaid : ∀ N L, F N → Minimum F B N L → 2 ≤ L.length → cl F (labels L) ≠ D

theorem good_of_join (hm : F M) (hj : cl F (merge B D) = M) :
    Good F (merge B D) := by
  refine ⟨M,hm,?_⟩
  rw [← hj]
  exact extensive F _

theorem tagged_spare (h : Tagged F a b B D k)
    (hc : ClosedWhenGood F) (hp : UniformPairs F) (he : Endpoints F a b) :
    Spare F a b B D := by
  cases h with
  | clean hm c =>
    obtain ⟨ha,hb,_⟩ := he B c.line
    exact ⟨c.line, depth_closed F c.plane.1, .inl c.plane,
      fun ha' => c.disjoint _ ha' ha, fun hb' => c.disjoint _ hb' hb,
      good_of_join hm c.join,
      fun _ _ hn hl hlen hcl => c.unpaid hc hp hn hl hcl hlen⟩
  | noisy hm hl t ha hb =>
    exact ⟨hl, depth_closed F t.rank.1, .inr t.rank, ha, hb,
      good_of_join hm t.join, fun _ _ hn hk hlen => t.unpaid hp hc hm hn hk hlen⟩
  | doubleHit d =>
    obtain ⟨ha,hb,_⟩ := he B d.line
    exact ⟨d.line, depth_closed F d.plane.1, .inl d.plane,
      fun ha' => d.disjoint _ ha' ha, fun hb' => d.disjoint _ hb' hb,
      good_of_join (depth_closed F d.top.1) d.join,
      fun _ _ hn hl hlen hcl => receipt_unpaid F d hn hl hcl hlen⟩

/-- Concrete tag data classify both exact rank and shortest join cost. -/
theorem tag_signature (h : Tagged F a b B D k) :
    ∃ M L, F M ∧ cl F (merge B D) = M ∧ Minimum F B M L ∧
      match k with
      | .clean _ => Exact F D 3 ∧ L.length = 2
      | .noisy _ => Exact F D 4 ∧ L.length = 2
      | .doubleHit _ => Exact F D 3 ∧ L.length = 1 := by
  cases h with
  | clean hm c => exact ⟨_,_,hm,c.join,c.cost,c.plane,rfl⟩
  | noisy hm _ t _ _ => exact ⟨_,_,hm,t.join,t.cost,t.rank,rfl⟩
  | doubleHit d => exact ⟨_,_,depth_closed F d.top.1,d.join,d.cost,d.plane,rfl⟩

noncomputable def pool (F : Region α → Prop) (a b : Ends α) (s : Slot α) : Key α :=
  if h : ∃ j, Tagged F a b s.1 s.2 j then h.choose else .clean s

theorem pool_eq (h : Tagged F a b B D k) : pool F a b (B,D) = k := by
  have ex : ∃ j, Tagged F a b (B,D).1 (B,D).2 j := ⟨k,h⟩
  unfold pool
  rw [dite_eq_left ex]
  exact tag_unique ex.choose_spec h

/-- Retain exactly the geometric slots occurring at listed keys. -/
noncomputable def used (F : Region α → Prop) (a b : Ends α) (ks : List (Key α))
    (slots : List (Slot α)) : List (Slot α) :=
  slots.filter (fun p => decide (∃ j ∈ ks, Tagged F a b p.1 p.2 j))

theorem used_mem {ks : List (Key α)} {slots : List (Slot α)} {p : Slot α} :
    p ∈ used F a b ks slots ↔ p ∈ slots ∧ ∃ j ∈ ks, Tagged F a b p.1 p.2 j := by
  simp [used]

theorem used_nodup (ks : List (Key α)) (slots : List (Slot α)) (hn : slots.Nodup) :
    (used F a b ks slots).Nodup := hn.sublist List.filter_sublist

theorem used_pool {ks : List (Key α)} {slots : List (Slot α)} {p : Slot α}
    (h : p ∈ used F a b ks slots) : pool F a b p ∈ ks := by
  obtain ⟨_,j,hj,t⟩ := used_mem.mp h
  have he : pool F a b p = j := pool_eq t
  exact he.symm ▸ hj

theorem used_spare {ks : List (Key α)} {slots : List (Slot α)} {p : Slot α}
    (h : p ∈ used F a b ks slots)
    (hc : ClosedWhenGood F) (hp : UniformPairs F) (he : Endpoints F a b) :
    Spare F a b p.1 p.2 := by
  obtain ⟨_,_,_,t⟩ := used_mem.mp h
  exact tagged_spare t hc hp he

theorem fiber_filter (xs : List (Slot α)) (f : Slot α → Key α) (j : Key α) :
    fiber xs f j = (xs.filter (fun p => decide (f p = j))).length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change hit (f p) j + fiber xs f j = _
    rw [ih]
    by_cases h : f p = j
    · simp [hit,h,Nat.add_comm]
    · simp [hit,h]

def Complete (F : Region α → Prop) (a b : Ends α) (slots : List (Slot α)) : Prop :=
  ∀ B D, Spare F a b B D → (B,D) ∈ slots

/-- A list of distinct geometric witnesses injects into the correct
fiber, even if another bucket uses the same B or the same D. -/
theorem lower_fiber (hc : ClosedWhenGood F) (hp : UniformPairs F)
    (he : Endpoints F a b) {ks : List (Key α)} {slots : List (Slot α)}
    (hv : Complete F a b slots) (hk : k ∈ ks)
    (P : List (Region α)) (hn : P.Nodup)
    (ht : ∀ D ∈ P, Tagged F a b B D k) :
    P.length ≤ fiber (used F a b ks slots) (pool F a b) k := by
  let f := fun D : Region α => (B,D)
  have hnd : (P.map f).Nodup :=
    List.Pairwise.map f (fun _ _ h e => h (congrArg Prod.snd e)) hn
  rw [fiber_filter, ← List.length_map (f := f)]
  apply hnd.length_le_of_subset
  intro p h
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h
  have tt := ht D hD
  apply List.mem_filter.mpr
  refine ⟨used_mem.mpr ⟨hv B D (tagged_spare tt hc hp he),k,hk,tt⟩,?_⟩
  exact decide_eq_true (pool_eq tt)

theorem one_slot (hc : ClosedWhenGood F) (hp : UniformPairs F)
    (he : Endpoints F a b) {ks : List (Key α)} {slots : List (Slot α)}
    (hv : Complete F a b slots) (hk : k ∈ ks) (ht : Tagged F a b B D k) :
    1 ≤ fiber (used F a b ks slots) (pool F a b) k :=
  lower_fiber hc hp he hv hk [D] (by simp) (B := B) (by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact ht)

/-- The singular input here is an actual geometric list of source
endpoints Q. No lower bound on an abstract slot count is assumed. -/
theorem noise_capacity (hc : ClosedWhenGood F) (hp : UniformPairs F)
    (he : Endpoints F a b) {ks : List (Key α)} {slots : List (Slot α)}
    (hv : Complete F a b slots) (hk : Bucket.noisy (B,M) ∈ ks)
    {Q : List α} {u v w : α}
    (grp : Group F M R B u Q) (gen : tri F u v w = R)
    (hn : Q.Nodup) (hl : 2 ≤ Q.length) :
    Q.length ≤ fiber (used F a b ks slots) (pool F a b) (.noisy (B,M)) + 1 := by
  have hsrc : F M ∧ Exact F B 2 := by
    cases Q with
    | nil => simp at hl
    | cons i is =>
      obtain ⟨_,_,s,e⟩ := grp i (by simp)
      exact ⟨s.target, e ▸ (s.cyclic gen).line⟩
  obtain ⟨ha,hb,_⟩ := he B hsrc.2
  obtain ⟨P,hnp,hlo,_,hdata⟩ := noisy_pool grp gen hn hl ha hb
  have hh := lower_fiber hc hp he hv hk P hnp (B := B) (by
    intro D hd
    obtain ⟨⟨_,_,t⟩,h1,h2,_⟩ := hdata D hd
    exact Tagged.noisy hsrc.1 hsrc.2 t h1 h2)
  omega

/-- A source-to-receipt map for doubles preserves NoDup: no bound
on a double bucket is an extra geometric premise. -/
theorem double_nodup (src : List (Slot α)) (dest : Slot α → Slot α)
    (hn : src.Nodup)
    (h : ∀ p ∈ src, ∃ w, Receipt F p.1 p.2 (dest p).1 (dest p).2 w) :
    (src.map dest).Nodup := by
  induction src with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hnot,htail⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih htail (fun q hq => h q (by simp [hq]))⟩
    intro heq
    obtain ⟨q,hq,he⟩ := List.mem_map.mp heq
    obtain ⟨_,hd⟩ := h p (by simp)
    obtain ⟨_,hd'⟩ := h q (by simp [hq])
    rw [he] at hd'
    obtain ⟨e1,e2⟩ := receipt_injective F hd hd'
    have e : p = q := Prod.ext e1 e2
    exact hnot (e.symm ▸ hq)

theorem double_fiber (ds : List (Slot α)) (hd : ds.Nodup) (p : Slot α) :
    fiber ds Bucket.doubleHit (.doubleHit p) = if p ∈ ds then 1 else 0 := by
  have hn : (ds.map Bucket.doubleHit).Nodup :=
    List.Pairwise.map Bucket.doubleHit (fun _ _ h e => h (Bucket.doubleHit.inj e)) hd
  have h := one_key (ds.map Bucket.doubleHit) hn (.doubleHit p)
  simp [count, Function.comp_def, hit, eq_comm] at h
  simpa [fiber,count,hit,eq_comm] using h

/-- Geometry adapter input for clean/single candidates, explicitly before
any routing. At a noisy key Q must enumerate exactly the raw incidents.
The clean multiplicity is the remaining schedule-to-list obligation. -/
def SourceData (F : Region α → Prop) (ss : List (Choices (Slot α))) (j : Key α) : Prop :=
  let n := count ss (fun e => demand e j)
  match j with
  | .clean p => n ≤ 2 ∧ (0 < n → ∃ M R u v w, F M ∧ Cyclic F M R p.1 p.2 u v w)
  | .noisy p => 0 < n → ∃ R u v w Q, Group F p.2 R p.1 u Q ∧ tri F u v w = R ∧
      Q.Nodup ∧ 2 ≤ Q.length ∧ Q.length = n
  | .doubleHit _ => True

theorem local_geometry (hc : ClosedWhenGood F) (hp : UniformPairs F)
    (he : Endpoints F a b) {ks : List (Key α)} {slots : List (Slot α)}
    (hv : Complete F a b slots) (hk : k ∈ ks)
    (ss : List (Choices (Slot α))) (ds : List (Slot α))
    (hs : SourceData F ss k) (hd : ds.Nodup)
    (hr : ∀ p ∈ ds, ∃ A M w, Receipt F A M p.1 p.2 w) :
    LocalGeometry ss ds (used F a b ks slots) (pool F a b) k := by
  cases k with
  | clean p =>
    refine ⟨hs.1,?_⟩
    intro hpos
    obtain ⟨_,_,_,_,_,hm,c⟩ := hs.2 hpos
    exact one_slot hc hp he hv hk (.clean hm c)
  | noisy p =>
    intro hpos
    obtain ⟨_,_,_,_,_,grp,gen,hn,hl,hq⟩ := hs hpos
    have hh := noise_capacity hc hp he hv hk grp gen hn hl
    rw [hq] at hh hl
    exact ⟨hl,hh⟩
  | doubleHit p =>
    simp only [LocalGeometry,double_fiber ds hd]
    constructor
    · split <;> omega
    · intro hpos
      have hmem : p ∈ ds := by
        apply Classical.byContradiction
        intro hno
        simp [hno] at hpos
      obtain ⟨_,_,_,d⟩ := hr p hmem
      exact one_slot hc hp he hv hk (.doubleHit d)

/-- Actual source events inject in aggregate into a list of distinct
eligible (line,closed set) slots. The usable sublist is constructed by
filter, and its geometric conditions, not only its size, are returned. -/
theorem geometric_tickets (hc : ClosedWhenGood F) (hp : UniformPairs F)
    (he : Endpoints F a b) (ks : List (Key α)) (hks : ks.Nodup)
    (ss : List (Choices (Slot α))) (src : List (Slot α)) (dest : Slot α → Slot α)
    (slots : List (Slot α)) (hn : slots.Nodup) (hv : Complete F a b slots)
    (hsrc : src.Nodup) (hrec : ∀ p ∈ src, ∃ w, Receipt F p.1 p.2 (dest p).1 (dest p).2 w)
    (hcover : ∀ e ∈ ss, covered ks e)
    (hdcover : ∀ p ∈ src, Bucket.doubleHit (dest p) ∈ ks)
    (hgeom : ∀ k ∈ ks, SourceData F ss k) :
    ∃ T : List (Slot α), T.Sublist slots ∧ T.Nodup ∧
      (∀ p ∈ T, Spare F a b p.1 p.2) ∧ ss.length + src.length ≤ T.length := by
  let ds := src.map dest
  have hdsn : ds.Nodup := double_nodup src dest hsrc hrec
  have hd : ∀ p ∈ ds, Bucket.doubleHit p ∈ ks := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact hdcover q hq
  have hr : ∀ p ∈ ds, ∃ A M w, Receipt F A M p.1 p.2 w := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨w,d⟩ := hrec q hq
    exact ⟨q.1,q.2,w,d⟩
  refine ⟨used F a b ks slots, List.filter_sublist, used_nodup ks slots hn,
    fun _ h => used_spare h hc hp he, ?_⟩
  have hh := events_le_slots ks hks ss ds (used F a b ks slots) (pool F a b)
    hcover hd (fun _ h => used_pool h)
    (fun j hj => local_geometry hc hp he hv hj ss ds (hgeom j hj) hdsn hr)
  simpa only [ds,List.length_map] using hh

end AcceptanceSlotAdapter

#print axioms AcceptanceSlotAdapter.tag_unique
#print axioms AcceptanceSlotAdapter.tag_signature
#print axioms AcceptanceSlotAdapter.tagged_spare
#print axioms AcceptanceSlotAdapter.noise_capacity
#print axioms AcceptanceSlotAdapter.double_nodup
#print axioms AcceptanceSlotAdapter.local_geometry
#print axioms AcceptanceSlotAdapter.geometric_tickets

