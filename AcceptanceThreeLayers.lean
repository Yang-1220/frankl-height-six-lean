import AcceptanceOmission

/- Three-layer covering theorem in omission coordinates.
   Std only. Closure is never required to be closed on infeasible inputs.
   The event identifiers in W need not themselves belong to the fiber. -/
namespace FranklThreeLayers
open FranklGenerators
universe u
variable {α : Type u}

def BottomInput : Region α := fun _ => False
def One (x : α) : Region α := fun y => y = x

def HeightThree (F : Region α → Prop) : Prop :=
  ∀ A B C D, F A → F B → F C → F D →
    Proper A B → Proper B C → Proper C D → False

def Detects (F : Region α → Prop) (D : List α) : Prop :=
  ∀ A B, F A → F B → Proper A B → ∃ x ∈ D, B x ∧ ¬ A x

/-- If x,y are jointly feasible and y is not forced by x in the fiber, simultaneous
    omission of x,y is indexed by a single global event identifier. -/
def Events (F : Region α → Prop) (D : List α) (W : List (Region α)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (∃ E, F E ∧ E x ∧ E y) → (∃ B, F B ∧ B x ∧ ¬ B y) →
    ∃ R ∈ W, ∀ E, F E → (Incl R E ↔ E x ∧ E y)

def cover (F : Region α → Prop) (D : List α) (W : List (Region α)) :=
  cl F BottomInput :: (D.map (fun x => cl F (One x)) ++ W.map (cl F))

variable {F : Region α → Prop} {D : List α} {W : List (Region α)}

theorem cover_mem (hc : ClosedWhenGood F) (hh : HeightThree F)
    (hd : Detects F D) (hw : Events F D W) {E : Region α} (he : F E) :
    E ∈ cover F D W := by
  let O := cl F (BottomInput (α := α))
  have ho : Incl BottomInput E := fun _ h => False.elim h
  have hO : F O := hc _ ⟨E,he,ho⟩
  have hoe : Incl O E := (cl_le_iff F he).mpr ho
  apply List.mem_cons.mpr
  by_cases eq : O = E
  · exact Or.inl eq.symm
  obtain ⟨x,hx,hex,hox⟩ := hd O E hO he ⟨hoe,eq⟩
  let V := cl F (One x)
  have hxe : Incl (One x) E := fun _ h => (show _ = x from h).symm ▸ hex
  have hv : F V := hc _ ⟨E,he,hxe⟩
  have hve : Incl V E := (cl_le_iff F he).mpr hxe
  have hvx : V x := extensive F (One x) x rfl
  have hov : Proper O V :=
    ⟨(cl_le_iff F hv).mpr (fun _ h => False.elim h),fun e => hox (e.symm ▸ hvx)⟩
  apply Or.inr
  apply List.mem_append.mpr
  by_cases eq' : V = E
  · exact Or.inl (List.mem_map.mpr ⟨x,hx,eq'⟩)
  obtain ⟨y,hy,hey,hvy⟩ := hd V E hv he ⟨hve,eq'⟩
  have hxy : x ≠ y := fun e => hvy (e ▸ hvx)
  obtain ⟨R,hr,hiff⟩ := hw x hx y hy hxy ⟨E,he,hex,hey⟩ ⟨V,hv,hvx,hvy⟩
  have hre := (hiff E he).mpr ⟨hex,hey⟩
  let J := cl F R
  have hj : F J := hc _ ⟨E,he,hre⟩
  have hje : Incl J E := (cl_le_iff F he).mpr hre
  obtain ⟨hjx,hjy⟩ := (hiff J hj).mp (extensive F R)
  have hxj : Incl (One x) J := fun _ h => (show _ = x from h).symm ▸ hjx
  have hvj : Proper V J :=
    ⟨(cl_le_iff F hj).mpr hxj,fun e => hvy (e.symm ▸ hjy)⟩
  have hje' : J = E := by
    apply Classical.byContradiction
    intro bad
    exact hh O V J E hO hv hj he hov hvj ⟨hje,bad⟩
  exact Or.inr (List.mem_map.mpr ⟨R,hr,hje'⟩)

theorem cover_bound {rows : List (Region α)}
    (hi : InterClosed F) (he : ∀ E, F E ↔ E ∈ rows)
    (hn : rows.Nodup) (hh : HeightThree F)
    (hd : Detects F D) (hw : Events F D W) :
    rows.length ≤ 1 + D.length + W.length := by
  have hc := closed_of_finite_meets F hi rows (fun E h => (he E).mp h)
  have hsub : rows ⊆ cover F D W := fun {E} h =>
    cover_mem hc hh hd hw ((he E).mpr h)
  have hlen := hn.length_le_of_subset hsub
  simp only [cover,List.length_cons,List.length_append,List.length_map] at hlen
  omega

/-- Global omission rows that omit both specified points in the original family. -/
def Fiber (F : Region α → Prop) (P Q : α) : Region α → Prop :=
  fun E => F E ∧ E P ∧ E Q

def Pair (x y : α) : Region α := fun t => t = x ∨ t = y

def PairCap (F : Region α → Prop) (D : List α) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Good F (Pair x y) →
    ¬ Depth F (cl F (Pair x y)) 4

def LeavesDeep (F : Region α → Prop) (D : List α) (P : α) : Prop :=
  ∀ x ∈ D, Good F (Pair P x) → Depth F (cl F (Pair P x)) 3

def Witnesses (F : Region α → Prop) (D : List α) (P Q : α)
    (W : List (Region α)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Good F (Pair x y) →
    ¬ cl F (Pair x y) P → ¬ cl F (Pair x y) Q → cl F (Pair x y) ∈ W

variable {P Q x y : α} {A B : Region α}

private theorem pair_in (hx : A x) (hy : A y) : Incl (Pair x y) A := by
  intro t ht
  rcases ht with rfl | rfl
  · exact hx
  · exact hy

theorem pair_iff (ha : F A) :
    Incl (cl F (Pair x y)) A ↔ A x ∧ A y := by
  rw [cl_le_iff F ha]
  exact ⟨fun h => ⟨h x (Or.inl rfl),h y (Or.inr rfl)⟩,fun h => pair_in h.1 h.2⟩

theorem fiber_inter (hi : InterClosed F) : InterClosed (Fiber F P Q) := by
  intro A B ha hb
  exact ⟨hi _ _ ha.1 hb.1,⟨ha.2.1,hb.2.1⟩,⟨ha.2.2,hb.2.2⟩⟩

theorem fiber_height (cap : Cap F 5)
    (hdeep : Good F (Pair P Q) → Depth F (cl F (Pair P Q)) 3) :
    HeightThree (Fiber F P Q) := by
  intro A B C D ha hb hc hd hab hbc hcd
  have h3 := hdeep ⟨A,ha.1,pair_in ha.2.1 ha.2.2⟩
  have hsub : Incl (cl F (Pair P Q)) A := (pair_iff ha.1).mpr ha.2
  have h4 := Depth.next h3 hb.1
    ⟨incl_trans hsub hab.1,fun e => hab.2 (incl_antisymm hab.1 (e ▸ hsub))⟩
  have h5 := Depth.next h4 hc.1 hbc
  have h6 := Depth.next h5 hd.1 hcd
  have := cap _ _ h6
  omega

/-- A nonredundant pair event has a global closure avoiding the leaf. -/
theorem avoids_leaf (hc : ClosedWhenGood F) (cap : PairCap F D)
    (hd : LeavesDeep F D P) (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y)
    (hgood : Good F (Pair x y)) (hb : F B) (hp : B P) (hbx : B x) (hby : ¬ B y) :
    ¬ cl F (Pair x y) P := by
  intro hRP
  let R := cl F (Pair x y)
  have hR := hc _ hgood
  have hRx : R x := extensive F _ x (Or.inl rfl)
  have hRy : R y := extensive F _ y (Or.inr rfl)
  have h3 := hd x hx ⟨R,hR,pair_in hRP hRx⟩
  have hi : Incl (cl F (Pair P x)) R := (pair_iff hR).mpr ⟨hRP,hRx⟩
  have he : cl F (Pair P x) = R := by
    apply Classical.byContradiction
    intro hne'
    exact cap x hx y hy hne hgood (Depth.next h3 hR ⟨hi,hne'⟩)
  have hpb : Incl (cl F (Pair P x)) B := (pair_iff hb).mpr ⟨hp,hbx⟩
  rw [he] at hpb
  exact hby (hpb y hRy)

/-- Only events realized in the chosen fiber require global witnesses. -/
theorem fiber_events (hc : ClosedWhenGood F) (cap : PairCap F D)
    (hp : LeavesDeep F D P) (hq : LeavesDeep F D Q)
    (hw : Witnesses F D P Q W) :
    Events (Fiber F P Q) D W := by
  intro x hx y hy hne hboth htest
  obtain ⟨B,hb,hbx,hby⟩ := htest
  obtain ⟨E,he,hex,hey⟩ := hboth
  have hg : Good F (Pair x y) := ⟨E,he.1,pair_in hex hey⟩
  have hP := avoids_leaf hc cap hp hx hy hne hg hb.1 hb.2.1 hbx hby
  have hQ := avoids_leaf hc cap hq hx hy hne hg hb.1 hb.2.2 hbx hby
  exact ⟨_,hw x hx y hy hne hg hP hQ,fun _ h => pair_iff h.1⟩

/-- The omission of a leaf forces omission of its center. -/
structure Leaf (F : Region α → Prop) (p P : α) : Prop where
  distinct : p ≠ P
  empty : F BottomInput
  center : F (One p)
  both : F (Pair p P)
  forces : ∀ E, F E → E P → E p

theorem Leaf.depth {p : α} (h : Leaf F p P) (hc : ClosedWhenGood F)
    (hxp : x ≠ p) (hxP : x ≠ P) (hg : Good F (Pair P x)) :
    Depth F (cl F (Pair P x)) 3 := by
  have h0 := Depth.base (F := F) h.empty
  have h1 := Depth.next h0 h.center
    ⟨fun _ h => False.elim h,fun e => (show BottomInput p from e.symm ▸
      (show One p p from rfl))⟩
  have h2 := Depth.next h1 h.both
    ⟨fun _ h => Or.inl h,fun e => h.distinct
      (show One p P from e.symm ▸ (show Pair p P P from Or.inr rfl)).symm⟩
  have hc' := hc _ hg
  have hP : cl F (Pair P x) P := extensive F _ P (Or.inl rfl)
  have hx : cl F (Pair P x) x := extensive F _ x (Or.inr rfl)
  refine Depth.next h2 hc' ⟨pair_in (h.forces _ hc' hP) hP,?_⟩
  intro he
  exact (show Pair p P x from he.symm ▸ hx).elim hxp hxP

/-- Every coordinate in the fiber is constant or agrees with a retained
    coordinate. Constants include points outside the finite ground. -/
def Recoverable (H : Region α → Prop) (D : List α) : Prop :=
  ∀ z, (∀ A B, H A → H B → (A z ↔ B z)) ∨
    ∃ x ∈ D, ∀ A, H A → (A z ↔ A x)

theorem detects_of_recoverable (hr : Recoverable F D) : Detects F D := by
  intro A B ha hb hab
  apply Classical.byContradiction
  intro none
  apply hab.2
  apply incl_antisymm hab.1
  intro z hz
  rcases hr z with cons | ⟨x,hx,eq⟩
  · exact (cons A B ha hb).mpr hz
  · apply (eq A ha).mpr
    exact Classical.byContradiction (fun h => none ⟨x,hx,(eq B hb).mp hz,h⟩)

theorem two_leaf_bound {p q : α} {rows : List (Region α)}
    (hi : InterClosed F) (hc : ClosedWhenGood F) (h7 : NoSeven F)
    (hp : Leaf F p P) (hq : Leaf F q Q) (hQP : Q ≠ P) (hQp : Q ≠ p)
    (hd : ∀ x ∈ D, x ≠ p ∧ x ≠ P ∧ x ≠ q ∧ x ≠ Q)
    (hr : Recoverable (Fiber F P Q) D)
    (cap : PairCap F D) (hw : Witnesses F D P Q W)
    (he : ∀ E, Fiber F P Q E ↔ E ∈ rows) (hn : rows.Nodup) :
    rows.length ≤ 1 + D.length + W.length := by
  have h1 : LeavesDeep F D P := fun x hx =>
    hp.depth hc (hd x hx).1 (hd x hx).2.1
  have h2 : LeavesDeep F D Q := fun x hx =>
    hq.depth hc (hd x hx).2.2.1 (hd x hx).2.2.2
  exact cover_bound (fiber_inter hi) he hn
    (fiber_height (cap_of_noSeven F h7) (hp.depth hc hQp hQP))
    (detects_of_recoverable hr) (fiber_events hc cap h1 h2 hw)

open FranklProfile FApprovalR03 Classical
noncomputable section

def avoidRows (T : List (List Word)) (P Q : Word) :=
  T.filter (fun r => decide (P ∉ r ∧ Q ∉ r))

theorem avoid_rows_iff {T : List (List Word)} {P Q : Word}
    (hp : P ∈ T.flatten) (hq : Q ∈ T.flatten) (E : Region Word) :
    Fiber (family T) P Q E ↔ E ∈ (avoidRows T P Q).map (omission T) := by
  constructor
  · rintro ⟨⟨r,hr,rfl⟩,hp',hq'⟩
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr
      ⟨hr,decide_eq_true (show P ∉ r ∧ Q ∉ r from ⟨hp'.2,hq'.2⟩)⟩,rfl⟩
  · intro he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    obtain ⟨hrt,he'⟩ := List.mem_filter.mp hr
    obtain ⟨hpr,hqr⟩ := of_decide_eq_true he'
    exact ⟨⟨r,hrt,rfl⟩,⟨hp,hpr⟩,⟨hq,hqr⟩⟩

theorem avoid_rows_nodup {T : List (List Word)} {P Q : Word}
    (ht : valid readWord T) :
    ((avoidRows T P Q).map (omission T)).Nodup := by
  apply nodup_map_on _ _ (ht.2.1.sublist List.filter_sublist)
  intro a ha b hb he
  have hat := (List.mem_filter.mp ha).1
  have hbt := (List.mem_filter.mp hb).1
  have hab : sub readWord a b :=
    (anti hbt hat).mp (by rw [he]; exact incl_refl _)
  have hba : sub readWord b a :=
    (anti hat hbt).mp (by rw [he]; exact incl_refl _)
  exact ht.2.2.2.1 a hat b hbt (fun w => ⟨hab w,hba w⟩)

theorem word_two_leaf_bound {T : List (List Word)} {p P q Q : Word}
    {D : List Word} {W : List (Region Word)}
    (ht : valid readWord T) (hP : P ∈ T.flatten) (hQ : Q ∈ T.flatten)
    (hp : Leaf (family T) p P) (hq : Leaf (family T) q Q)
    (hQP : Q ≠ P) (hQp : Q ≠ p)
    (hd : ∀ x ∈ D, x ≠ p ∧ x ≠ P ∧ x ≠ q ∧ x ≠ Q)
    (hr : Recoverable (Fiber (family T) P Q) D)
    (cap : PairCap (family T) D) (hw : Witnesses (family T) D P Q W) :
    (avoidRows T P Q).length ≤ 1 + D.length + W.length := by
  have hi := inter ht
  have hc := closed_of_finite_meets (family T) hi (T.map (omission T))
    (by rintro E ⟨r,hr',rfl⟩; exact List.mem_map.mpr ⟨r,hr',rfl⟩)
  have hh := two_leaf_bound hi hc (noSeven ht) hp hq hQP hQp hd hr cap hw
    (avoid_rows_iff hP hQ) (avoid_rows_nodup ht)
  simpa only [List.length_map] using hh

end
#print axioms cover_mem
#print axioms cover_bound
#print axioms fiber_events
#print axioms Leaf.depth
#print axioms two_leaf_bound
#print axioms word_two_leaf_bound
end FranklThreeLayers
