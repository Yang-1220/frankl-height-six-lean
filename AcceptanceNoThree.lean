import AcceptanceTerminalCap

/- The forcing-chain obstruction needs separated active columns, not
   a previously established star decomposition or predecessor uniqueness. -/
namespace FranklLeafCount
open FranklGenerators FranklProfile FApprovalR03 FranklThreeLayers Classical
noncomputable section
variable {T : Rows} {x y p q P Q : Word} {G : List Word}

def ColumnSeparated (T : Rows) : Prop :=
  ∀ x ∈ T.flatten, ∀ y ∈ T.flatten, (∀ r ∈ T, x ∈ r ↔ y ∈ r) → x = y

theorem Edge.row (e : Edge T x y) {r : List Word} (hr : r ∈ T) (hx : x ∈ r) :
    y ∈ r := by
  apply Classical.byContradiction
  intro hn
  exact (e.2.2.2 (omission T r) ⟨r,hr,rfl⟩ ⟨e.2.1,hn⟩).2 hx

theorem sep_canon_injective (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) (hx : x ∈ T.flatten) (hy : y ∈ T.flatten)
    (he : Canon T x = Canon T y) : x = y := by
  apply Classical.byContradiction
  intro hne
  have exy := edge_of_canon ht sm hy hne (he ▸ canon_self T x)
  have eyx := edge_of_canon ht sm hx (Ne.symm hne) (he.symm ▸ canon_self T y)
  exact hne (hs x hx y hy (fun _ hr => ⟨exy.row hr,eyx.row hr⟩))

theorem canon_grows (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) (e : Edge T x y) : Proper (Canon T x) (Canon T y) := by
  have hy := canon_closed ht sm e.2.1
  have hx := e.2.2.2 _ hy (canon_self T y)
  refine ⟨(cl_le_iff _ hy).mpr ?_,fun he => e.2.2.1 (sep_canon_injective ht sm hs e.1 e.2.1 he)⟩
  exact fun z hz => (show z = x from hz).symm ▸ hx

theorem sep_terminal_lower (ht : valid readWord T) (sm : Small T) (hs : ColumnSeparated T)
    (hg : GroundList T G) (hx : x ∈ T.flatten) (hy : y ∈ T.flatten)
    (tx : Terminal T x) (ty : Terminal T y) :
    G.length ≤ (Present T x y).length + 1 := by
  have hinj := nodup_map_on G (Canon T) hg.1
    (fun a ha b hb => sep_canon_injective ht sm hs ((hg.2 a).mp ha) ((hg.2 b).mp hb))
  have hcan : (BottomInput :: G.map (Canon T)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,hinj⟩
    intro h
    obtain ⟨z,_,he⟩ := List.mem_map.mp h
    exact (show BottomInput z from he ▸ canon_self T z)
  have hsub : BottomInput :: G.map (Canon T) ⊆
      Canon T x :: Canon T y :: (Present T x y).map (omission T) := by
    intro E hE
    rcases List.mem_cons.mp hE with rfl | he
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (present_omission hx hy (empty_omission ht) (fun h => h) (fun h => h)))))
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    have hgz := (hg.2 z).mp hz
    apply List.mem_cons.mpr
    by_cases hzx : z = x
    · exact Or.inl (congrArg (Canon T) hzx)
    apply Or.inr
    apply List.mem_cons.mpr
    by_cases hzy : z = y
    · exact Or.inl (congrArg (Canon T) hzy)
    exact Or.inr (present_omission hx hy (canon_closed ht sm hgz)
      (tx.avoid hgz hzx) (ty.avoid hgz hzy))
  have h := hcan.length_le_of_subset hsub
  simp only [List.length_cons,List.length_map] at h
  omega


theorem sep_terminal_cap (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) : TerminalCap T := by
  intro a b ha hb ta tb _ _ h4
  obtain ⟨L,hl⟩ := ground_list T
  have h₁ := sep_terminal_lower ht sm hs hl ha hb ta tb
  have h₂ := balance sm a b
  have h₃ := depth_four_upper ht hl ha hb h4
  omega

theorem terminal_above (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) (hx : x ∈ T.flatten) :
    ∃ s ∈ T.flatten, Terminal T s ∧ Incl (Canon T x) (Canon T s) := by
  have cap := cap_of_noSeven _ (noSeven ht)
  suffices aux : ∀ n k : Nat, ∀ a ∈ T.flatten, Depth (family T) (Canon T a) k →
      5 < k + n → ∃ s ∈ T.flatten, Terminal T s ∧ Incl (Canon T a) (Canon T s)
    from aux 6 0 x hx (Depth.base (canon_closed ht sm hx)) (by decide)
  intro n
  induction n with
  | zero =>
    intro k a _ hd hlt
    have := cap _ _ hd
    omega
  | succ n ih =>
    intro k a ha hd hlt
    by_cases h : Terminal T a
    · exact ⟨a,ha,h,incl_refl _⟩
    obtain ⟨b,hab⟩ := nonterminal_edge ha h
    have hp := canon_grows ht sm hs hab
    have hb := hab.2.1
    obtain ⟨s,hsg,hst,hbs⟩ :=
      ih (k+1) b hb (Depth.next hd (canon_closed ht sm hb) hp) (by omega)
    exact ⟨s,hsg,hst,incl_trans hp.1 hbs⟩

theorem other_terminal (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) (hx : x ∈ T.flatten) :
    ∃ y ∈ T.flatten, Terminal T y ∧ y ≠ x := by
  obtain ⟨r,hr,he⟩ := canon_closed ht sm hx
  obtain ⟨z,hz⟩ := ht.2.2.1 r hr
  have hzg := List.mem_flatten.mpr ⟨r,hr,hz⟩
  obtain ⟨y,hy,ty,hi⟩ := terminal_above ht sm hs hzg
  refine ⟨y,hy,ty,?_⟩
  intro eq
  have hh := hi z (canon_self T z)
  rw [eq,he] at hh
  exact hh.2 hz

theorem pair_good (ht : valid readWord T) (sm : Small T)
    (hx : x ∈ T.flatten) (hy : y ∈ T.flatten) :
    Good (family T) (Pair x y) := by
  have h := present_omission hx hy (empty_omission ht) (fun h => h) (fun h => h)
  have hpos := List.length_pos_of_mem h
  rw [List.length_map] at hpos
  have hpos' := Nat.lt_of_lt_of_le hpos (balance sm x y)
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hpos')
  obtain ⟨hrt,hboth⟩ := List.mem_filter.mp hr
  obtain ⟨hnx,hny⟩ := of_decide_eq_true hboth
  refine ⟨omission T r,⟨r,hrt,rfl⟩,?_⟩
  intro z hz
  rcases hz with rfl | rfl
  · exact ⟨hx,hnx⟩
  · exact ⟨hy,hny⟩

theorem noThree_of_separated (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) : NoThree T := by
  intro a b hab
  apply Classical.byContradiction
  intro hn
  obtain ⟨c,hbc⟩ := nonterminal_edge hab.2.1 hn
  obtain ⟨s,hsg,hst,hcs⟩ := terminal_above ht sm hs hbc.2.1
  obtain ⟨t,htg,htt,hts⟩ := other_terminal ht sm hs hsg
  have hgood := pair_good ht sm hsg htg
  have hcl := weak_closed ht _ hgood
  have h0 := Depth.base (F := family T) (empty_omission ht)
  have h1 := Depth.next h0 (canon_closed ht sm hab.1)
    ⟨fun _ h => False.elim h,fun e => (show BottomInput a from e.symm ▸ canon_self T a)⟩
  have h2 := Depth.next h1 (canon_closed ht sm hab.2.1) (canon_grows ht sm hs hab)
  have hbc' := canon_grows ht sm hs hbc
  have hbs : Proper (Canon T b) (Canon T s) :=
    ⟨incl_trans hbc'.1 hcs,fun e => hbc'.2
      (incl_antisymm hbc'.1 (e.symm ▸ hcs))⟩
  have h3 := Depth.next h2 (canon_closed ht sm hsg) hbs
  have hsp : Proper (Canon T s) (cl (family T) (Pair s t)) := by
    refine ⟨(cl_le_iff _ hcl).mpr (fun z hz => extensive _ _ z (Or.inl hz)),?_⟩
    intro e
    have hct : cl (family T) (Pair s t) t := extensive _ _ _ (Or.inr rfl)
    exact htt.avoid hsg (Ne.symm hts) (e.symm ▸ hct)
  exact sep_terminal_cap ht sm hs s t hsg htg hst htt (Ne.symm hts) hgood
    (Depth.next h3 hcl hsp)

/-- Only the separation and two other structural theorems are parameters.
    In particular, neither NoThree nor TerminalCap is assumed. -/
theorem many_of_separated (ht : valid readWord T) (sm : Small T)
    (hs : ColumnSeparated T) (hu : UniquePredecessor T)
    (tw : ∀ z t, Edge T z t → LocalTwins T z t)
    (ep : Edge T p P) (eq : Edge T q Q) (hne : P ≠ Q) : False :=
  many_branch ht sm (noThree_of_separated ht sm hs) hu tw
    (sep_terminal_cap ht sm hs) ep eq hne

end
#print axioms sep_canon_injective
#print axioms sep_terminal_lower
#print axioms sep_terminal_cap
#print axioms terminal_above
#print axioms other_terminal
#print axioms pair_good
#print axioms noThree_of_separated
#print axioms many_of_separated
end FranklLeafCount
