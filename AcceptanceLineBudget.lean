import AcceptanceLeafCount
import AcceptanceWeakGround
import AcceptanceDouble
import AcceptanceRankTransfer

/-! Actual finite local Section 4 count on omission rows, with no bounded-word
hypothesis. A spare may have no joint upper bound; usable ones must have one. -/
namespace FranklLineBudget
open FranklProfile FranklGenerators FApprovalR03 FranklThreeLayers FranklLeafCount Classical
noncomputable section

structure Site (T : Rows) (U : List Word) (A : SetW) (p q : Word) : Prop where
  validT : valid readWord T
  small : Small T
  ground : FranklWeakGround.Ground T U
  singles : ∀ x ∈ T.flatten, family T (One x)
  first : p ∈ T.flatten
  second : q ∈ T.flatten
  distinct : p ≠ q
  anchor : A = cl (family T) (labels [p,q])
  depth : Depth (family T) A 2

variable {T : Rows} {U : List Word} {A M R : SetW} {p q : Word}

def pick {α : Type} (L : List α) (P : α → Prop) := L.filter (fun a => decide (P a))
theorem mem_pick {α : Type} {L : List α} {P : α → Prop} {x : α} :
    x ∈ pick L P ↔ x ∈ L ∧ P x := by
  rw [pick,List.mem_filter,decide_eq_true_eq]

def allRows (T : Rows) := T.map (omission T)
theorem mem_all : M ∈ allRows T ↔ family T M := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    exact ⟨r,hr,he.symm⟩
  · rintro ⟨r,hr,rfl⟩
    exact List.mem_map.mpr ⟨_,hr,rfl⟩

theorem rows_nd (ht : valid readWord T) : (allRows T).Nodup := by
  apply nodup_map_on _ _ ht.2.1
  intro a ha b hb he
  have hab : sub readWord a b := (anti hb ha).mp (by rw [he]; exact incl_refl _)
  have hba : sub readWord b a := (anti ha hb).mp (by rw [he]; exact incl_refl _)
  exact ht.2.2.2.1 a ha b hb (fun w => ⟨hab w,hba w⟩)

def Long (T : Rows) (A M : SetW) : Prop :=
  ∃ L, Minimum (family T) A M L ∧ 2 ≤ L.length

def Eligible (T : Rows) (A : SetW) (p q : Word) (M : SetW) (L : List Word) : Prop :=
  Minimum (family T) A M L ∧ 2 ≤ L.length ∧
    ¬ cl (family T) (labels L) p ∧ ¬ cl (family T) (labels L) q

def CanPay (T : Rows) (A : SetW) (p q : Word) (M : SetW) :=
  ∃ L, Eligible T A p q M L

def paid (T : Rows) (A : SetW) (p q : Word) :=
  pick (allRows T) (CanPay T A p q)
def hard (T : Rows) (A : SetW) (p q : Word) :=
  pick (allRows T) (fun M => Long T A M ∧ ¬ CanPay T A p q M)

def chosen (T : Rows) (A : SetW) (p q : Word) (M : SetW) :=
  if h : CanPay T A p q M then choose h else []
def receipt (T : Rows) (A : SetW) (p q : Word) (M : SetW) :=
  cl (family T) (labels (chosen T A p q M))
def payments (T : Rows) (A : SetW) (p q : Word) :=
  (paid T A p q).map (receipt T A p q)

def Large (D : SetW) := ∃ x y, D x ∧ D y ∧ x ≠ y
def Common (T : Rows) (A R : SetW) := ∃ M, family T M ∧ Incl A M ∧ Incl R M
def spares (T : Rows) (A : SetW) (p q : Word) :=
  pick (allRows T) (fun R => Large R ∧ ¬ R p ∧ ¬ R q ∧ R ∉ payments T A p q)
def usable (T : Rows) (A : SetW) (p q : Word) :=
  pick (spares T A p q) (Common T A)

theorem selected (h : M ∈ paid T A p q) :
    family T M ∧ Eligible T A p q M (chosen T A p q M) := by
  obtain ⟨hr,he⟩ := mem_pick.mp h
  refine ⟨mem_all.mp hr,?_⟩
  unfold chosen
  rw [dite_eq_left he]
  exact choose_spec he

theorem payments_nd (ht : valid readWord T) : (payments T A p q).Nodup := by
  apply nodup_map_on _ _ ((rows_nd ht).sublist List.filter_sublist)
  intro M hm N hn he
  exact paid_injective _ (selected hm).1 (selected hn).1
    (selected hm).2.1.1 (selected hn).2.1.1 he

theorem payment_data (ht : valid readWord T) (h : R ∈ payments T A p q) :
    family T R ∧ Large R ∧ ¬ R p ∧ ¬ R q ∧ Common T A R := by
  obtain ⟨M,hm,rfl⟩ := List.mem_map.mp h
  obtain ⟨hM,hmin,hlen,hp,hq⟩ := selected hm
  let L := chosen T A p q M
  have hin : Incl (labels L) M := minimum_in_target _ hM hmin
  have hr := weak_closed ht _ ⟨M,hM,hin⟩
  have hd : L.Nodup := minimum_nodup _ (weak_closed ht) hM hmin
  have he : ∃ x y, x ∈ L ∧ y ∈ L ∧ x ≠ y := by
    suffices ∀ K : List Word, K.Nodup → 2 ≤ K.length → ∃ x y, x ∈ K ∧ y ∈ K ∧ x ≠ y from this L hd hlen
    intro K hk hn
    match K with
    | [] => simp at hn
    | [_] => simp at hn
    | x :: y :: ys => exact ⟨x,y,by simp,by simp,fun e => (List.nodup_cons.mp hk).1 (by simp [e])⟩
  obtain ⟨x,y,hx,hy,hne⟩ := he
  have ha : Incl A M := hmin.1 ▸ grow_incl _ A L
  exact ⟨hr,⟨x,y,extensive _ (labels L) x hx,extensive _ (labels L) y hy,hne⟩,
    hp,hq,⟨M,hM,ha,(cl_le_iff _ hM).mpr hin⟩⟩

def inside (U : List Word) (A : SetW) := pick U A
def outside (U : List Word) (A : SetW) := pick U (fun x => ¬ A x)

theorem split_length (U : List Word) (A : SetW) :
    (inside U A).length + (outside U A).length = U.length := by
  unfold inside outside pick
  induction U with
  | nil => rfl
  | cons x U ih =>
    simp at ih ⊢
    by_cases h : A x <;> simp [h] <;> omega

def coverList (T : Rows) (U : List Word) (A : SetW) (p q : Word) :=
  A :: ((outside U A).map (step (family T) A) ++ paid T A p q ++ hard T A p q)

theorem cover_mem (s : Site T U A p q) (hM : family T M) (hi : Incl A M) :
    M ∈ coverList T U A p q := by
  obtain ⟨L,hmin,_,_,_,hout,_⟩ := cost_three s.validT s.depth hM hi
  apply List.mem_cons.mpr
  cases L with
  | nil => exact Or.inl hmin.1.symm
  | cons x xs =>
    apply Or.inr
    rw [List.mem_append,List.mem_append]
    cases xs with
    | nil =>
      have hx := minimum_in_target _ hM hmin x (by simp)
      have hu : x ∈ T.flatten := by
        obtain ⟨_,_,rfl⟩ := hM
        exact hx.1
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨x,mem_pick.mpr
        ⟨(s.ground.2 x).mpr hu,hout x (by simp)⟩,hmin.1⟩))
    | cons y ys =>
      by_cases h : CanPay T A p q M
      · exact Or.inl (Or.inr (mem_pick.mpr ⟨mem_all.mpr hM,h⟩))
      · exact Or.inr (mem_pick.mpr ⟨mem_all.mpr hM,⟨_,hmin,by simp⟩,h⟩)

theorem upper (s : Site T U A p q) :
    (avoidRows T p q).length ≤ 1 + (outside U A).length +
      (paid T A p q).length + (hard T A p q).length := by
  have hs : (avoidRows T p q).map (omission T) ⊆ coverList T U A p q := by
    intro M hm
    obtain ⟨hM,hp,hq⟩ := (avoid_rows_iff s.first s.second M).mpr hm
    apply cover_mem s hM
    rw [s.anchor]
    apply (cl_le_iff _ hM).mpr
    intro z hz
    simp [labels] at hz
    exact hz.elim (fun e => e.symm ▸ hp) (fun e => e.symm ▸ hq)
  have h := (avoid_rows_nodup s.validT).length_le_of_subset hs
  simp only [coverList,List.length_cons,List.length_append,List.length_map] at h
  omega

def marks (U : List Word) (p q : Word) := (U.erase p).erase q
def canonical (U : List Word) (p q : Word) : List SetW :=
  BottomInput :: (marks U p q).map One

theorem canon_length (s : Site T U A p q) :
    (canonical U p q).length + 1 = U.length := by
  have hp := (s.ground.2 p).mpr s.first
  have hq := (List.mem_erase_of_ne (Ne.symm s.distinct)).mpr ((s.ground.2 q).mpr s.second)
  have hl := List.length_pos_of_mem hq
  rw [canonical,List.length_cons,List.length_map,marks,List.length_erase_of_mem hq,
      List.length_erase_of_mem hp]
  rw [List.length_erase_of_mem hp] at hl
  omega

theorem canon_nd (s : Site T U A p q) : (canonical U p q).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨x,_,he⟩ := List.mem_map.mp h
    exact (show BottomInput x from he ▸ (show One x x from rfl))
  · apply nodup_map_on _ _ ((s.ground.1.erase p).erase q)
    intro x _ y _ h
    exact (show One y x from h ▸ (show One x x from rfl))

theorem canon_data (s : Site T U A p q) (h : R ∈ canonical U p q) :
    family T R ∧ ¬ R p ∧ ¬ R q ∧ ¬ Large R := by
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨empty_omission s.validT, id, id, fun ⟨_,_,hx,_⟩ => hx⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have he : x ∈ U.erase p := List.mem_of_mem_erase hx
  have ht := (s.ground.2 x).mp (List.mem_of_mem_erase he)
  refine ⟨s.singles x ht, ?_, ?_, ?_⟩
  · intro h
    exact s.ground.1.not_mem_erase (show p ∈ U.erase p from (show p = x from h).symm ▸ he)
  · intro h
    exact (s.ground.1.erase p).not_mem_erase (show q ∈ marks U p q from (show q = x from h).symm ▸ hx)
  · rintro ⟨y,z,hy,hz,hne⟩
    exact hne ((show y = x from hy).trans (show z = x from hz).symm)

theorem spare_data (h : R ∈ spares T A p q) :
    family T R ∧ Large R ∧ ¬ R p ∧ ¬ R q ∧ R ∉ payments T A p q :=
  ⟨mem_all.mp (mem_pick.mp h).1,(mem_pick.mp h).2⟩

def lowerList (T : Rows) (U : List Word) (A : SetW) (p q : Word) :=
  canonical U p q ++ (payments T A p q ++ spares T A p q)

theorem lower_nd (s : Site T U A p q) : (lowerList T U A p q).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨canon_nd s, List.nodup_append.mpr ⟨payments_nd s.validT,
    (rows_nd s.validT).sublist List.filter_sublist,?_⟩,?_⟩
  · intro R hr S hs e
    subst S
    exact (spare_data hs).2.2.2.2 hr
  · intro R hr S hs e
    subst S
    apply (canon_data s hr).2.2.2
    rcases List.mem_append.mp hs with h | h
    · exact (payment_data s.validT h).2.1
    · exact (spare_data h).2.1

theorem lower (s : Site T U A p q) :
    U.length + (paid T A p q).length + (spares T A p q).length ≤
      (Present T p q).length + 1 := by
  have hs : lowerList T U A p q ⊆ (Present T p q).map (omission T) := by
    intro R hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨hR,hp,hq,_⟩ := canon_data s h
      exact present_omission s.first s.second hR hp hq
    rcases List.mem_append.mp h with h | h
    · obtain ⟨hR,_,hp,hq,_⟩ := payment_data s.validT h
      exact present_omission s.first s.second hR hp hq
    · obtain ⟨hR,_,hp,hq,_⟩ := spare_data h
      exact present_omission s.first s.second hR hp hq
  have h := (lower_nd s).length_le_of_subset hs
  simp only [lowerList,payments,List.length_append,List.length_map] at h
  have := canon_length s
  omega

theorem size_two (s : Site T U A p q) : 2 ≤ (inside U A).length := by
  have hp : A p := s.anchor.symm ▸ extensive (family T) (labels [p,q]) p (by simp [labels])
  have hq : A q := s.anchor.symm ▸ extensive (family T) (labels [p,q]) q (by simp [labels])
  have hs : [p,q] ⊆ inside U A := by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact mem_pick.mpr ⟨(s.ground.2 _).mpr s.first,hp⟩
    · exact mem_pick.mpr ⟨(s.ground.2 _).mpr s.second,hq⟩
  exact (show [p,q].Nodup by simp [s.distinct]).length_le_of_subset hs

theorem local_budget (s : Site T U A p q) :
    (spares T A p q).length + ((inside U A).length - 2) ≤ (hard T A p q).length := by
  have h1 := lower s
  have h2 := upper s
  have h3 := balance s.small p q
  have h4 := split_length U A
  have h5 := size_two s
  omega

theorem usable_le (T : Rows) (A : SetW) (p q : Word) :
    (usable T A p q).length ≤ (spares T A p q).length := List.length_filter_le _ _

theorem strict_reserve (s : Site T U A p q) (hr : family T R) (hl : Large R)
    (hp : ¬ R p) (hq : ¬ R q) (hn : ¬ Common T A R) :
    (usable T A p q).length < (spares T A p q).length := by
  have hu : R ∉ payments T A p q := fun h => hn (payment_data s.validT h).2.2.2.2
  have hs : R ∈ spares T A p q := mem_pick.mpr ⟨mem_all.mpr hr,hl,hp,hq,hu⟩
  exact List.length_filter_lt_length_iff_exists.mpr ⟨R,hs,fun h => hn (of_decide_eq_true h)⟩

theorem maximal_reserve (s : Site T U A p q) (hr : family T R) (hl : Large R)
    (hp : ¬ R p) (hq : ¬ R q)
    (hmax : ∀ M, family T M → Incl R M → R = M) :
    (usable T A p q).length < (spares T A p q).length := by
  apply strict_reserve s hr hl hp hq
  rintro ⟨M,hM,ha,hi⟩
  have hap : A p := s.anchor.symm ▸ extensive (family T) (labels [p,q]) p (by simp [labels])
  exact hp ((hmax M hM hi).symm ▸ ha p hap)

theorem pair_paid {x y : Word} (s : Site T U A p q) (un : FranklDouble.UniformPairs (family T))
    (hM : family T M) (hm : Minimum (family T) A M [x,y]) : CanPay T A p q M := by
  have hc := weak_closed s.validT
  have hxy : x ≠ y := by simpa using minimum_nodup _ hc hM hm
  have hd := un x y hxy ⟨M,hM,minimum_in_target _ hM hm⟩
  have hn : ∀ z, A z → ¬ span2 (family T) x y z := by
    intro z hz hh
    have h3 := hit_depth _ hc (empty_omission s.validT) (depth_closed _ s.depth) hM hm hz hh
    exact (by decide : ¬ 3 ≤ 2) (hd.2 3 h3)
  have hp : A p := s.anchor.symm ▸ extensive (family T) (labels [p,q]) p (by simp [labels])
  have hq : A q := s.anchor.symm ▸ extensive (family T) (labels [p,q]) q (by simp [labels])
  exact ⟨[x,y],hm,by simp,hn p hp,hn q hq⟩

theorem hard_triple (s : Site T U A p q) (un : FranklDouble.UniformPairs (family T))
    (h : M ∈ hard T A p q) :
    family T M ∧ (∃ x y z, Minimum (family T) A M [x,y,z]) ∧
      ∀ K, Minimum (family T) A M K →
        K.length = 3 ∧ (cl (family T) (labels K) p ∨ cl (family T) (labels K) q) := by
  obtain ⟨hr,⟨L,hmin,hlen⟩,hn⟩ := mem_pick.mp h
  have hM := mem_all.mp hr
  have h3 := at_most_three _ (weak_closed s.validT) (cap_of_noSeven _ (noSeven s.validT))
    s.depth (by decide) hM hmin
  have tri : ∃ x y z, Minimum (family T) A M [x,y,z] := by
    match L with
    | [] => simp at hlen
    | [_] => simp at hlen
    | [x,y] => exact False.elim (hn (pair_paid s un hM hmin))
    | [x,y,z] => exact ⟨x,y,z,hmin⟩
    | _ :: _ :: _ :: _ :: _ => simp at h3
  refine ⟨hM,tri,?_⟩
  obtain ⟨x,y,z,hm⟩ := tri
  intro K hk
  have he : K.length = 3 := Nat.le_antisymm (hk.2 _ hm.1) (hm.2 _ hk.1)
  refine ⟨he,?_⟩
  apply Classical.byContradiction
  intro hno
  exact hn ⟨K,hk,by omega,fun h => hno (Or.inl h),fun h => hno (Or.inr h)⟩

theorem usable_of_unpaid (hr : family T R) (hl : Large R) (hp : ¬ R p) (hq : ¬ R q)
    (hj : Common T A R)
    (hu : ∀ N K, family T N → Minimum (family T) A N K → 2 ≤ K.length →
      cl (family T) (labels K) ≠ R) :
    R ∈ usable T A p q := by
  refine mem_pick.mpr ⟨mem_pick.mpr ⟨mem_all.mpr hr,hl,hp,hq,?_⟩,hj⟩
  intro he
  obtain ⟨N,hn,heq⟩ := List.mem_map.mp he
  obtain ⟨hN,hm,hlen,_⟩ := selected hn
  exact hu N _ hN hm hlen heq

theorem hard_nd (ht : valid readWord T) : (hard T A p q).Nodup :=
  (rows_nd ht).sublist List.filter_sublist

theorem usable_nd (ht : valid readWord T) : (usable T A p q).Nodup :=
  ((rows_nd ht).sublist (show (spares T A p q).Sublist (allRows T)
    from List.filter_sublist)).sublist List.filter_sublist

#print axioms selected
#print axioms payments_nd
#print axioms payment_data
#print axioms upper
#print axioms canon_length
#print axioms lower_nd
#print axioms lower
#print axioms local_budget
#print axioms usable_le
#print axioms strict_reserve
#print axioms maximal_reserve
#print axioms pair_paid
#print axioms hard_triple
#print axioms usable_of_unpaid
#print axioms hard_nd
#print axioms usable_nd
end
end FranklLineBudget
