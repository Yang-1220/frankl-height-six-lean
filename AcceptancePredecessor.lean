import AcceptanceNoThree

/- A direct uniqueness proof: a deletion collision creates an intervening
   omission set; adjoining one other terminal then contradicts depth four. -/
namespace FranklLeafCount
open FranklGenerators FranklProfile FApprovalR03 FranklThreeLayers Classical
noncomputable section
variable {T : Rows} {s p q P Q : Word}

def DeleteCollision (T : Rows) : Prop :=
  ∀ s ∈ T.flatten, ∃ r ∈ T, ∃ b ∈ T, s ∉ r ∧ s ∈ b ∧
    ∀ z, z ≠ s → (z ∈ r ↔ z ∈ b)

/-- A terminal singleton closure has at most two steps from the bottom. -/
theorem terminal_no_depth_three (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) (hsg : s ∈ T.flatten) (hst : Terminal T s) :
    ¬ Depth (family T) (Canon T s) 3 := by
  intro h3
  obtain ⟨t,htg,htt,hts⟩ := other_terminal ht sm hs hsg
  have hg := pair_good ht sm hsg htg
  have hcl := weak_closed ht _ hg
  have hi : Proper (Canon T s) (cl (family T) (Pair s t)) := by
    refine ⟨(cl_le_iff _ hcl).mpr (fun z hz => extensive _ _ z (Or.inl hz)),?_⟩
    intro e
    have hct : cl (family T) (Pair s t) t := extensive _ _ _ (Or.inr rfl)
    exact htt.avoid hsg (Ne.symm hts) (e.symm ▸ hct)
  exact sep_terminal_cap ht sm hs s t hsg htg hst htt (Ne.symm hts) hg (Depth.next h3 hcl hi)

theorem outgoing_canon (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) (ep : Edge T p s) : Canon T p = One p := by
  apply incl_antisymm
  · intro x hx
    change x = p
    apply Classical.byContradiction
    intro hne
    have e := edge_of_canon ht sm ep.1 hne hx
    exact ep.not_terminal (noThree_of_separated ht sm hs _ _ e)
  · exact extensive _ _

/-- This is the only collision consequence used by the rank argument. -/
theorem collision_intermediate (hc : DeleteCollision T)
    (ep : Edge T p s) (eq : Edge T q s) :
    ∃ B, family T B ∧ B p ∧ B q ∧ ¬ B s := by
  obtain ⟨r,hr,b,hb,hsr,hsb,hrest⟩ := hc s ep.2.1
  refine ⟨omission T b,⟨b,hb,rfl⟩,⟨ep.1,?_⟩,⟨eq.1,?_⟩,fun h => h.2 hsb⟩
  · intro hbp
    exact hsr (ep.row hr ((hrest p ep.2.2.1).mpr hbp))
  · intro hbq
    exact hsr (eq.row hr ((hrest q eq.2.2.1).mpr hbq))

theorem predecessor_unique (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) (hc : DeleteCollision T) : UniquePredecessor T := by
  intro a b t ea eb
  apply Classical.byContradiction
  intro hne
  obtain ⟨B,hB,hba,hbb,hnt⟩ := collision_intermediate hc ea eb
  have hC := canon_closed ht sm ea.2.1
  have hca := ea.2.2.2 _ hC (canon_self T t)
  have hcb := eb.2.2.2 _ hC (canon_self T t)
  let K : SetW := fun z => B z ∧ Canon T t z
  have hK : family T K := inter ht _ _ hB hC
  have ha : family T (One a) := by
    rw [← outgoing_canon ht sm hs ea]
    exact canon_closed ht sm ea.1
  have h0 := Depth.base (F := family T) (empty_omission ht)
  have h1 := Depth.next h0 ha
    ⟨fun _ h => False.elim h,fun e => (show BottomInput a from e.symm ▸
      (show One a a from rfl))⟩
  have hAK : Proper (One a) K := by
    refine ⟨fun z hz => (show z = a from hz).symm ▸ (show K a from ⟨hba,hca⟩),?_⟩
    intro e
    exact hne (show One a b from e.symm ▸ (show K b from ⟨hbb,hcb⟩)).symm
  have hKC : Proper K (Canon T t) := by
    refine ⟨fun _ h => h.2,?_⟩
    intro e
    exact hnt (show K t from e.symm ▸ canon_self T t).1
  have h3 := Depth.next (Depth.next h1 hK hAK) hC hKC
  exact terminal_no_depth_three ht sm hs ea.2.1
    (noThree_of_separated ht sm hs _ _ ea) h3

theorem many_of_collision (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) (hc : DeleteCollision T)
    (tw : ∀ z t, Edge T z t → LocalTwins T z t)
    (ep : Edge T p P) (eq : Edge T q Q) (hne : P ≠ Q) : False :=
  many_of_separated ht sm hs (predecessor_unique ht sm hs hc) tw ep eq hne

end
#print axioms terminal_no_depth_three
#print axioms outgoing_canon
#print axioms collision_intermediate
#print axioms predecessor_unique
#print axioms many_of_collision
end FranklLeafCount
