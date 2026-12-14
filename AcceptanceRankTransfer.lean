import AcceptanceGenerators

/-! Local rank-three transfer geometry. Only the indicated cap on two-point
    closures and the canonical rank bound enter at the application site. -/
namespace FranklGenerators
universe u
variable {α : Type u}
variable (F : Region α → Prop)

def span2 (a b : α) := cl F (labels [a,b])

theorem span2_left (a b : α) : span2 F a b a :=
  extensive F (labels [a,b]) a (by simp [labels])

theorem span2_right (a b : α) : span2 F a b b :=
  extensive F (labels [a,b]) b (by simp [labels])

theorem span2_le {a b : α} {B : Region α} (hB : F B) (ha : B a) (hb : B b) :
    Incl (span2 F a b) B := by
  apply (cl_le_iff F hB).mpr
  intro x hx
  simp only [labels, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

theorem span2_closed (hc : ClosedWhenGood F) {a b : α} {B : Region α}
    (hB : F B) (ha : B a) (hb : B b) : F (span2 F a b) :=
  hc _ ⟨B, hB, (cl_le_iff F hB).mp (span2_le F hB ha hb)⟩

theorem comparison_target (hc : ClosedWhenGood F) {A M : Region α}
    {L K : List α} (hA : F A) (hM : F M) (hm : grow F A L = M)
    (hk : Incl (labels K) M)
    (himp : ∀ B, F B → Incl A B → Incl (labels K) B → Incl (labels L) B) :
    grow F A K = M := by
  have ha : Incl A M := hm ▸ grow_incl F A L
  have hle : Incl (grow F A K) M := (grow_le_iff F hM A K).mpr
    (fun x h => h.elim (ha x) (hk x))
  have hB := grow_closed F hc hA hM K hle
  have hu := (grow_le_iff F hB A K).mp (incl_refl _)
  have h1 : Incl A (grow F A K) := grow_incl F A K
  have h2 : Incl (labels K) (grow F A K) := fun x hx => hu x (Or.inr hx)
  apply incl_antisymm hle
  rw [← hm]
  exact (grow_le_iff F hB A L).mpr
    (fun x hx => hx.elim (h1 x) (himp _ hB h1 h2 x))

theorem shorter_via_closure (hc : ClosedWhenGood F) {A M : Region α}
    {L K : List α} (hA : F A) (hM : F M) (hm : Minimum F A M L)
    (he : cl F (labels K) = cl F (labels L)) : L.length ≤ K.length := by
  have hL : Incl (labels L) M := minimum_in_target F hM hm
  have ht := (cl_le_iff F hM).mpr hL
  rw [← he] at ht
  apply hm.2
  apply comparison_target F hc hA hM hm.1 ((cl_le_iff F hM).mp ht)
  intro B hB _ hK
  apply (cl_le_iff F hB).mp
  rw [← he]
  exact (cl_le_iff F hB).mpr hK

theorem pair_noncanonical (hc : ClosedWhenGood F) {A M : Region α}
    {x y : α} (hA : F A) (hM : F M) (hm : Minimum F A M [x,y])
    (K : List α) (hk : K.length ≤ 1) : cl F (labels K) ≠ span2 F x y := by
  intro he
  have h := shorter_via_closure F hc hA hM hm he
  change 2 ≤ K.length at h
  omega

theorem pair_excludes_point (hc : ClosedWhenGood F) {A M : Region α}
    {x y : α} (hA : F A) (hM : F M) (hm : Minimum F A M [x,y])
    {u v : α} (he : span2 F u v = span2 F x y) : ¬ A u := by
  intro hu
  have hR : Incl (span2 F x y) M :=
    (cl_le_iff F hM).mpr (minimum_in_target F hM hm)
  have hv : M v := hR v (he ▸ span2_right F u v)
  have hshort : grow F A [v] = M := by
    apply comparison_target F hc hA hM hm.1
    · intro z hz
      simp only [labels, List.mem_singleton] at hz
      exact hz.symm ▸ hv
    · intro B hB hab hvb
      apply (cl_le_iff F hB).mp
      change Incl (span2 F x y) B
      rw [← he]
      exact span2_le F hB (hab u hu) (hvb v (by simp [labels]))
  have hbad := hm.2 [v] hshort
  exact Nat.not_succ_le_self 1 hbad

theorem span2_swap (a b : α) : span2 F a b = span2 F b a := by
  have he : labels [a,b] = labels [b,a] := by
    funext x
    exact propext (by simp [labels, or_comm])
  unfold span2
  rw [he]

theorem pair_incoming_disjoint (hc : ClosedWhenGood F) {A M : Region α}
    {x y : α} (hA : F A) (hM : F M) (hm : Minimum F A M [x,y])
    {u v : α} (he : span2 F u v = span2 F x y) : ¬ A u ∧ ¬ A v :=
  ⟨pair_excludes_point F hc hA hM hm he,
   pair_excludes_point F hc hA hM hm ((span2_swap F v u).trans he)⟩

def zeroRegion (α : Type u) : Region α := fun _ => False

theorem hit_depth (hc : ClosedWhenGood F) (hz : F (zeroRegion α))
    {A M : Region α} {x y a : α} (hA : F A) (hM : F M)
    (hm : Minimum F A M [x,y]) (ha : A a) (hhit : span2 F x y a) :
    Depth F (span2 F x y) 3 := by
  let U := cl F (labels [a])
  let V := span2 F a x
  let R := span2 F x y
  have hU : F U := by
    apply hc
    refine ⟨A, hA, ?_⟩
    intro z h
    simp only [labels, List.mem_singleton] at h
    exact h.symm ▸ ha
  have hu (B : Region α) (hb : F B) (ha' : B a) : Incl U B := by
    apply (cl_le_iff F hb).mpr
    intro z h
    simp only [labels, List.mem_singleton] at h
    exact h.symm ▸ ha'
  have hau : U a := extensive F (labels [a]) a (by simp [labels])
  have hR : F R := hc _ ⟨M, hM, minimum_in_target F hM hm⟩
  have hx : R x := span2_left F x y
  have hV : F V := span2_closed F hc hR hhit hx
  have h₁ : Proper (zeroRegion α) U := by
    refine ⟨fun _ h => False.elim h, ?_⟩
    intro he
    exact (show zeroRegion α a from he.symm ▸ hau)
  have h₂ : Proper U V := by
    refine ⟨hu V hV (span2_left F a x), ?_⟩
    intro he
    have hux : U x := he.symm ▸ span2_right F a x
    exact minimum_outside F hc hA hM hm x (by simp) (hu A hA ha x hux)
  have h₃ : Proper V R :=
    ⟨span2_le F hR hhit hx, fun he => pair_excludes_point F hc hA hM hm he ha⟩
  exact Depth.next (Depth.next (Depth.next (Depth.base hz) hU h₁) hV h₂) hR h₃

theorem hit_exactly_one (hc : ClosedWhenGood F)
    {A M : Region α} {x y a b : α} (hA : F A) (hM : F M)
    (hm : Minimum F A M [x,y]) (hgen : span2 F a b = A)
    (hd : Depth F A 3) (hcap : ¬ Depth F (span2 F x y) 4)
    (hhit : span2 F x y a) : ¬ span2 F x y b := by
  intro hb
  have hR : F (span2 F x y) := hc _ ⟨M, hM, minimum_in_target F hM hm⟩
  have hsub : Incl A (span2 F x y) := hgen ▸ span2_le F hR hhit hb
  have hne : A ≠ span2 F x y := by
    intro h
    have ha : A a := hgen ▸ span2_left F a b
    exact pair_excludes_point F hc hA hM hm (hgen.trans h) ha
  exact hcap (Depth.next hd hR ⟨hsub, hne⟩)

theorem reverse_target (hc : ClosedWhenGood F) {A M : Region α}
    {a b x y : α} (hM : F M) (hm : Minimum F A M [x,y])
    (hgen : span2 F a b = A) (hhit : span2 F x y a) :
    grow F (span2 F x y) [b] = M := by
  have hr : Incl (span2 F x y) M :=
    (cl_le_iff F hM).mpr (minimum_in_target F hM hm)
  have hb : M b :=
    (show Incl A M from hm.1 ▸ grow_incl F A [x,y]) b (hgen ▸ span2_right F a b)
  have hle : Incl (grow F (span2 F x y) [b]) M := by
    apply (grow_le_iff F hM _ _).mpr
    intro z hz
    rcases hz with h | h
    · exact hr z h
    · simp at h
      exact h.symm ▸ hb
  apply incl_antisymm hle
  have hR : F (span2 F x y) := hc _ ⟨M, hM, minimum_in_target F hM hm⟩
  have hd := grow_closed F hc hR hM [b] hle
  have hi := (grow_le_iff F hd (span2 F x y) [b]).mp (incl_refl _)
  have ha : Incl A (grow F (span2 F x y) [b]) := by
    rw [← hgen]
    exact span2_le F hd (hi a (Or.inl hhit)) (hi b (Or.inr (by simp)))
  rw [← hm.1]
  apply (grow_le_iff F hd A [x,y]).mpr
  intro z hz
  rcases hz with h | h
  · exact ha z h
  · exact hi z (Or.inl (extensive F (labels [x,y]) z h))

theorem reverse_not_paid (hc : ClosedWhenGood F) {A M : Region α}
    {a b x y : α} (hM : F M) (hm : Minimum F A M [x,y])
    (hgen : span2 F a b = A) (hhit : span2 F x y a)
    {N : Region α} {K : List α} (hN : F N)
    (hk : Minimum F (span2 F x y) N K) (hlen : 2 ≤ K.length) :
    cl F (labels K) ≠ A := by
  intro he
  have hR : F (span2 F x y) := hc _ ⟨M, hM, minimum_in_target F hM hm⟩
  have hb : N b := by
    have hu := (cl_le_iff F hN).mpr
      (show Incl (labels K) N from minimum_in_target F hN hk)
    rw [he] at hu
    exact hu b (hgen ▸ span2_right F a b)
  have hshort : grow F (span2 F x y) [b] = N := by
    apply comparison_target F hc hR hN hk.1
    · intro z hz
      simp [labels] at hz
      exact hz.symm ▸ hb
    · intro B hB hr hb'
      apply (cl_le_iff F hB).mp
      rw [he, ← hgen]
      exact span2_le F hB (hr a hhit) (hb' b (by simp [labels]))
  have hbad := hk.2 [b] hshort
  change K.length ≤ 1 at hbad
  omega

theorem all_two_labels_paid (hc : ClosedWhenGood F) (hz : F (zeroRegion α))
    {A M : Region α} {x y : α} (hA : F A) (hM : F M)
    (hm : Minimum F A M [x,y]) (htwo : ¬ Depth F (span2 F x y) 3) :
    ∀ a, A a → ¬ span2 F x y a :=
  fun _ ha hh => htwo (hit_depth F hc hz hA hM hm ha hh)

theorem fresh_point {A B : Region α} (h : Proper A B) : ∃ x, B x ∧ ¬ A x := by
  apply Classical.byContradiction
  intro hn
  apply h.2
  apply incl_antisymm h.1
  intro x hx
  apply Classical.byContradiction
  exact fun ha => hn ⟨x, hx, ha⟩

theorem depth_three_distinct {A : Region α} (hd : Depth F A 3) :
    ∃ x y z, A x ∧ A y ∧ A z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  cases hd with
  | next h₂ _ h23 =>
    cases h₂ with
    | next h₁ _ h12 =>
      cases h₁ with
      | next _ _ h01 =>
        obtain ⟨x, hx, _⟩ := fresh_point h01
        obtain ⟨y, hy, hny⟩ := fresh_point h12
        obtain ⟨z, hz, hnz⟩ := fresh_point h23
        have hx' := h12.1 x hx
        exact ⟨x, y, z, h23.1 x hx', h23.1 y hy, hz,
          fun e => hny (e ▸ hx), fun e => hnz (e ▸ hx'), fun e => hnz (e ▸ hy)⟩

theorem rank_three_noncanonical {A : Region α} (hd : Depth F A 3)
    (K : List α) (p q : α) (hsmall : ∀ t, cl F (labels K) t → t = p ∨ t = q) :
    cl F (labels K) ≠ A := by
  intro he
  rw [he] at hsmall
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := depth_three_distinct F hd
  rcases hsmall x hx with rfl | rfl <;>
    rcases hsmall y hy with h1 | h1 <;>
    rcases hsmall z hz with h2 | h2 <;> grind

#print axioms all_two_labels_paid
#print axioms rank_three_noncanonical
#print axioms pair_noncanonical
#print axioms pair_incoming_disjoint
#print axioms hit_depth
#print axioms hit_exactly_one
#print axioms reverse_target
#print axioms reverse_not_paid

end FranklGenerators
