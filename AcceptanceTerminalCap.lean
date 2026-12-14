import AcceptanceLeafCount

/- Terminal rank cap for lists of finite profile rows.
   Prove the stronger counting bounds without invoking the cap itself.
   The four-step upper estimate needs no separation assumptions. -/
namespace FranklLeafCount
open FranklGenerators FranklProfile FApprovalR03 FranklThreeLayers Classical
noncomputable section

variable {T : Rows} {x y : Word} {G : List Word} {C : SetW}

def GroundList (T : Rows) (G : List Word) : Prop :=
  G.Nodup ∧ ∀ z, z ∈ G ↔ z ∈ T.flatten

theorem ground_list (T : Rows) : ∃ G, GroundList T G := by
  suffices ∀ L : List Word, ∃ G : List Word, G.Nodup ∧ ∀ z, z ∈ G ↔ z ∈ L from this T.flatten
  intro L
  induction L with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a L ih =>
    obtain ⟨K,hk,he⟩ := ih
    by_cases h : a ∈ K
    · refine ⟨K,hk,?_⟩
      intro z
      rw [List.mem_cons,← he]
      exact ⟨Or.inr,fun hx => hx.elim (fun e => e.symm ▸ h) id⟩
    · exact ⟨a::K,List.nodup_cons.mpr ⟨h,hk⟩,fun z => by rw [List.mem_cons,List.mem_cons,he]⟩

theorem canon_injective (ht : valid readWord T) (sm : Small T)
    (hs : NoThree T) (hx : x ∈ T.flatten) (hy : y ∈ T.flatten)
    (he : Canon T x = Canon T y) : x = y := by
  apply Classical.byContradiction
  intro hne
  have exy := edge_of_canon ht sm hy hne (he ▸ canon_self T x)
  have eyx := edge_of_canon ht sm hx (Ne.symm hne) (he.symm ▸ canon_self T y)
  exact eyx.not_terminal (hs x y exy)

/-- The image of the ground under the one-label closure map plus the empty
    omission embeds in the both-present rows with just two additional slots. -/
theorem terminal_lower (ht : valid readWord T) (sm : Small T) (hs : NoThree T)
    (hg : GroundList T G) (hx : x ∈ T.flatten) (hy : y ∈ T.flatten)
    (tx : Terminal T x) (ty : Terminal T y) :
    G.length ≤ (Present T x y).length + 1 := by
  have hinj := nodup_map_on G (Canon T) hg.1
    (fun a ha b hb => canon_injective ht sm hs ((hg.2 a).mp ha) ((hg.2 b).mp hb))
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

private theorem bigger_point {A B : SetW} (h : Proper A B) : ∃ z, B z ∧ ¬ A z := by
  apply Classical.byContradiction
  intro bad
  exact h.2 (incl_antisymm h.1
    (fun z hz => Classical.byContradiction (fun hn => bad ⟨z,hz,hn⟩)))

theorem depth_points {n : Nat} (h : Depth (family T) C n) :
    ∃ L : List Word, L.Nodup ∧ L.length = n ∧ ∀ z ∈ L, C z := by
  induction h with
  | base _ => exact ⟨[],by simp,rfl,by simp⟩
  | next _ _ hp ih =>
    obtain ⟨L,hn,hl,hc⟩ := ih
    obtain ⟨z,hz,hnot⟩ := bigger_point hp
    refine ⟨z::L,List.nodup_cons.mpr ⟨fun h => hnot (hc z h),hn⟩,
      by simp [hl],?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hz
    · exact hp.1 i (hc i hi)

def Outside (G : List Word) (C : SetW) := G.filter (fun z => decide (¬ C z))

theorem outside_bound (hg : GroundList T G) {n : Nat} (h : Depth (family T) C n) :
    n + (Outside G C).length ≤ G.length := by
  obtain ⟨L,hn,hl,hc⟩ := depth_points h
  have hO : (Outside G C).Nodup := hg.1.sublist List.filter_sublist
  have hno : (L ++ Outside G C).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hn,hO,?_⟩
    intro a ha b hb hab
    have hnb := of_decide_eq_true (List.mem_filter.mp hb).2
    exact hnb (hab ▸ hc a ha)
  have hsub : L ++ Outside G C ⊆ G := by
    intro z hz
    rcases List.mem_append.mp hz with hL | hO'
    · have hcz := hc z hL
      obtain ⟨r,_,he⟩ := depth_closed _ h
      rw [he] at hcz
      exact (hg.2 z).mpr hcz.1
    · exact (List.mem_filter.mp hO').1
  have hk := hno.length_le_of_subset hsub
  rw [List.length_append,hl] at hk
  exact hk

/-- Above depth four, every proper extension is determined by any one
    of its new points. In particular different extensions have disjoint
    sets of new points. -/
theorem extension_from_point (ht : valid readWord T)
    (h4 : Depth (family T) C 4) {E : SetW} (he : family T E)
    (hce : Incl C E) {z : Word} (hez : E z) (hnz : ¬ C z) :
    step (family T) C z = E := by
  have hsub : Incl (add C z) E := fun t h => h.elim (hce t) (fun e => e.symm ▸ hez)
  have hc := weak_closed ht _ ⟨E,he,hsub⟩
  have hi : Incl (step (family T) C z) E := (cl_le_iff _ he).mpr hsub
  have hp : Proper C (step (family T) C z) := by
    refine ⟨step_incl _ _ _,?_⟩
    intro eq
    exact hnz (eq.symm ▸
      (show step (family T) C z z from extensive _ _ _ (Or.inr rfl)))
  have h5 := Depth.next h4 hc hp
  apply Classical.byContradiction
  intro bad
  have h6 := Depth.next h5 he ⟨hi,bad⟩
  have := cap_of_noSeven _ (noSeven ht) _ _ h6
  omega

theorem depth_four_upper (ht : valid readWord T) (hg : GroundList T G)
    (hx : x ∈ T.flatten) (hy : y ∈ T.flatten)
    (h4 : Depth (family T) (cl (family T) (Pair x y)) 4) :
    (avoidRows T x y).length + 3 ≤ G.length := by
  let B := cl (family T) (Pair x y)
  let H := (avoidRows T x y).map (omission T)
  have hsub : H ⊆ B :: (Outside G B).map (step (family T) B) := by
    intro E he
    obtain ⟨hf,hex,hey⟩ := (avoid_rows_iff hx hy E).mpr he
    have hbe : Incl B E := (pair_iff hf).mpr ⟨hex,hey⟩
    apply List.mem_cons.mpr
    by_cases heq : B = E
    · exact Or.inl heq.symm
    obtain ⟨z,hez,hnz⟩ := bigger_point ⟨hbe,heq⟩
    have hgz : z ∈ G := by
      obtain ⟨r,_,he'⟩ := hf
      rw [he'] at hez
      exact (hg.2 z).mpr hez.1
    have hzo : z ∈ Outside G B := List.mem_filter.mpr ⟨hgz,decide_eq_true hnz⟩
    exact Or.inr (List.mem_map.mpr
      ⟨z,hzo,extension_from_point ht h4 hf hbe hez hnz⟩)
  have hno : H.Nodup := avoid_rows_nodup ht
  have h := hno.length_le_of_subset hsub
  have hk : 4 + (Outside G B).length ≤ G.length := outside_bound hg h4
  simp only [H,List.length_cons,List.length_map] at h
  omega

theorem terminal_cap (ht : valid readWord T) (sm : Small T) (hs : NoThree T) :
    TerminalCap T := by
  intro x y hx hy tx ty _ _ h4
  obtain ⟨G,hg⟩ := ground_list T
  have h₁ := terminal_lower ht sm hs hg hx hy tx ty
  have h₂ := balance sm x y
  have h₃ := depth_four_upper ht hg hx hy h4
  omega

/-- The multiple-target branch now needs only the three forcing-graph inputs. -/
theorem many_of_stars (ht : valid readWord T) (sm : Small T)
    (hs : NoThree T) (hu : UniquePredecessor T)
    (tw : ∀ z t, Edge T z t → LocalTwins T z t)
    {p P q Q : Word} (ep : Edge T p P) (eq : Edge T q Q) (hne : P ≠ Q) : False :=
  many_branch ht sm hs hu tw (terminal_cap ht sm hs) ep eq hne

end
#print axioms canon_injective
#print axioms terminal_lower
#print axioms depth_points
#print axioms outside_bound
#print axioms extension_from_point
#print axioms depth_four_upper
#print axioms terminal_cap
#print axioms many_of_stars
end FranklLeafCount
