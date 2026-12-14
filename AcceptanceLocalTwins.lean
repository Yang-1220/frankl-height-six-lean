import AcceptancePredecessor
import AcceptanceWeakGround

/- The two-target branch on actual minimum active-column counterexamples.
   All structural premises of many_branch are now derived. -/
namespace FranklLeafCount
open FranklGenerators FranklProfile FApprovalR03 FranklThreeLayers Classical
noncomputable section
variable {T : Rows} {U : List Word} {p q P Q : Word}

theorem local_twins (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) (hc : DeleteCollision T)
    (ep : Edge T p P) : LocalTwins T p P := by
  intro z y ez hzp E hE hEP
  refine ⟨?_, ez.2.2.2 E hE⟩
  intro hEz
  apply Classical.byContradiction
  intro hEy
  have hn := noThree_of_separated ht sm hs
  have hu := predecessor_unique ht sm hs hc
  have hp := leaf_of_edge ht sm hn hu ep
  have htP := hn _ _ ep
  have hty := hn _ _ ez
  have hPy : P ≠ y := by
    intro he
    subst y
    exact hzp (hu z p P ez ep)
  have hzP : z ≠ P := fun e => ez.not_terminal (e.symm ▸ htP)
  have hg := pair_good ht sm ep.2.1 ez.2.1
  let R := cl (family T) (Pair P y)
  have hR : family T R := weak_closed ht _ hg
  have hRP : R P := extensive _ _ _ (Or.inl rfl)
  have hRy : R y := extensive _ _ _ (Or.inr rfl)
  have hRz := ez.2.2.2 _ hR hRy
  have hRp := ep.2.2.2 _ hR hRP
  have hEp := ep.2.2.2 _ hE hEP
  let K : SetW := fun t => E t ∧ R t
  have hK : family T K := inter ht _ _ hE hR
  have h0 := Depth.base (F := family T) hp.empty
  have h1 := Depth.next h0 hp.center
    ⟨fun _ h => False.elim h,fun e => (show BottomInput p from e.symm ▸
      (show One p p from rfl))⟩
  have h2 := Depth.next h1 hp.both
    ⟨fun _ h => Or.inl h,fun e => hp.distinct
      (show One p P from e.symm ▸ (show Pair p P P from Or.inr rfl)).symm⟩
  have hpk : Proper (Pair p P) K := by
    constructor
    · intro i hi
      rcases hi with rfl | rfl
      · exact ⟨hEp,hRp⟩
      · exact ⟨hEP,hRP⟩
    · intro e
      exact (show Pair p P z from e.symm ▸
        (show K z from ⟨hEz,hRz⟩)).elim hzp hzP
  have hkr : Proper K R :=
    ⟨fun _ h => h.2,fun e => hEy (show K y from e.symm ▸ hRy).1⟩
  have h4 := Depth.next (Depth.next h2 hK hpk) hR hkr
  exact sep_terminal_cap ht sm hs P y ep.2.1 ez.2.1 htP hty hPy hg h4

theorem minimal_no_three (hm : FranklWeakGround.Minimal T U) : NoThree T :=
  noThree_of_separated hm.1.1 hm.1.2 (FranklWeakGround.separated hm)

theorem minimal_unique (hm : FranklWeakGround.Minimal T U) : UniquePredecessor T :=
  predecessor_unique hm.1.1 hm.1.2 (FranklWeakGround.separated hm)
    (FranklWeakGround.minimal_collision_away hm)

theorem minimal_twins (hm : FranklWeakGround.Minimal T U) (ep : Edge T p P) :
    LocalTwins T p P :=
  local_twins hm.1.1 hm.1.2 (FranklWeakGround.separated hm)
    (FranklWeakGround.minimal_collision_away hm) ep

/-- Distinct targets are impossible, including when they share a center. -/
theorem minimal_no_two_targets (hm : FranklWeakGround.Minimal T U)
    (ep : Edge T p P) (eq : Edge T q Q) (hne : P ≠ Q) : False :=
  many_of_collision hm.1.1 hm.1.2 (FranklWeakGround.separated hm)
    (FranklWeakGround.minimal_collision_away hm)
    (fun _ _ e => minimal_twins hm e) ep eq hne

/-- Thus there is at most one proper forcing arrow in total. -/
theorem minimal_at_most_one (hm : FranklWeakGround.Minimal T U)
    (ep : Edge T p P) (eq : Edge T q Q) : p = q ∧ P = Q := by
  have he : P = Q := Classical.byContradiction (minimal_no_two_targets hm ep eq)
  subst Q
  exact ⟨minimal_unique hm p q P ep eq,rfl⟩

end
#print axioms local_twins
#print axioms minimal_no_three
#print axioms minimal_unique
#print axioms minimal_twins
#print axioms minimal_no_two_targets
#print axioms minimal_at_most_one
#check minimal_at_most_one
end FranklLeafCount
