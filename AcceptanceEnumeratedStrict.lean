import AcceptanceUniformGateway
import AcceptanceEnumerate
import FranklRankTwoCore

namespace FranklEnumerate
open FranklLineBudget
open FranklProfile FranklGenerators FApprovalR03 FranklThreeLayers FranklLeafCount Classical
open FranklRankThreeCore
noncomputable section
variable {T : Rows} {U : List Word} {A M R : SetW} {p q : Word}

theorem minimal_singles (hm : FranklWeakGround.Minimal T U) :
    ∀ x ∈ T.flatten, family T (One x) := by
  intro x hx
  have he := (FranklRankAssemblyGround.minimal_uniform hm).1
  have hc := canon_closed hm.1.1 hm.1.2 hx
  have e : Canon T x = One x := by
    apply incl_antisymm _ (extensive _ _)
    intro y hy
    exact Classical.byContradiction (fun hn =>
      he _ _ (edge_of_canon hm.1.1 hm.1.2 hx hn hy))
  exact e ▸ hc

theorem site_of_pair (hm : FranklWeakGround.Minimal T U)
    (hp : p ∈ T.flatten) (hq : q ∈ T.flatten) (hne : p ≠ q) :
    Site T U (cl (family T) (labels [p,q])) p q := by
  have hg := FranklRankAssemblyGround.all_good hm.1.1 hm.1.2 hp hq
  rw [← FranklRankAssemblyGround.pair_labels] at hg
  have hd := (FranklRankAssemblyGround.minimal_uniform hm).2 p q hne hg
  exact ⟨hm.1.1,hm.1.2,hm.2.1,minimal_singles hm,hp,hq,hne,rfl,hd.1⟩

/-- A singleton row would inject all rows missing its point into rows containing
    the point, with the singleton itself still unused. -/
theorem two_in_row (ht : valid readWord T) (sm : Small T) {a : List Word}
    (ha : a ∈ T) : ∃ x y, x ∈ a ∧ y ∈ a ∧ x ≠ y := by
  obtain ⟨x,hx⟩ := ht.2.2.1 a ha
  apply Classical.byContradiction
  intro hn
  have eq : ∀ y ∈ a, x = y := by
    intro y hy
    exact Classical.byContradiction (fun h => hn ⟨x,y,hx,hy,h⟩)
  let P := fun b : List Word => readWord x b
  let L := pick T (fun b => ¬ P b)
  let B := pick T P
  have hle : 2 * B.length ≤ T.length := by
    have h := sm x
    rw [occ,List.countP_eq_length_filter] at h
    exact h
  have split : B.length + L.length = T.length := by
    suffices ∀ S : Rows, (pick S P).length + (pick S (fun b => ¬ P b)).length = S.length from this T
    intro S
    unfold pick
    induction S with
    | nil => rfl
    | cons b S ih =>
      simp at ih ⊢
      by_cases h : P b <;> simp [h] <;> omega
  let g := fun b : List Word => if h : b ∈ T then choose (ht.2.2.2.2.1 a ha b h) else []
  have gh : ∀ b ∈ L, g b ∈ T ∧ unionRow readWord a b (g b) := by
    intro b hb
    have ht' := (mem_pick.mp hb).1
    unfold g
    rw [dite_eq_left ht']
    exact choose_spec (ht.2.2.2.2.1 a ha b ht')
  have restore : ∀ b ∈ L, ∀ y, y ∈ b ↔ y ∈ g b ∧ y ≠ x := by
    intro b hb y
    have h := (gh b hb).2 y
    constructor
    · intro hy
      exact ⟨h.mpr (Or.inr hy), fun e => (mem_pick.mp hb).2 (show x ∈ b from e ▸ hy)⟩
    · rintro ⟨hy,he⟩
      exact (h.mp hy).elim (fun ha' => False.elim (he (eq y ha').symm)) id
  have nd : (a :: L.map g).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro he
      obtain ⟨b,hb,he⟩ := List.mem_map.mp he
      obtain ⟨y,hy⟩ := ht.2.2.1 b (mem_pick.mp hb).1
      obtain ⟨hy',hne⟩ := (restore b hb y).mp hy
      rw [he] at hy'
      exact hne (eq y hy').symm
    · apply nodup_map_on _ _ (ht.2.1.sublist List.filter_sublist)
      intro b hb c hc e
      apply ht.2.2.2.1 b (mem_pick.mp hb).1 c (mem_pick.mp hc).1
      intro y
      change y ∈ b ↔ y ∈ c
      rw [restore b hb y, restore c hc y,e]
  have sub : (a :: L.map g) ⊆ B := by
    intro c hc
    rcases List.mem_cons.mp hc with e | hc
    · subst c
      exact mem_pick.mpr ⟨ha,hx⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact mem_pick.mpr ⟨(gh b hb).1,((gh b hb).2 x).mpr (Or.inl hx)⟩
  have h := nd.length_le_of_subset sub
  rw [List.length_cons,List.length_map] at h
  omega

theorem max_above (ht : valid readWord T) (hd : Depth (family T) A 2) :
    ∃ R, family T R ∧ Incl A R ∧ ∀ M, family T M → Incl R M → R = M := by
  have cap := cap_of_noSeven _ (noSeven ht)
  suffices ∀ k n : Nat, ∀ D, Depth (family T) D n → n+k = 5 →
      ∃ R, family T R ∧ Incl D R ∧ ∀ M, family T M → Incl R M → R = M from
    this 3 2 A hd rfl
  intro k
  induction k with
  | zero =>
    intro n D h hn
    refine ⟨D,depth_closed _ h,incl_refl _,?_⟩
    intro M hm hi
    apply Classical.byContradiction
    intro he
    have := cap _ _ (Depth.next h hm ⟨hi,he⟩)
    omega
  | succ k ih =>
    intro n D h hn
    by_cases existsUp : ∃ M, family T M ∧ Proper D M
    · obtain ⟨M,hm,hDM⟩ := existsUp
      obtain ⟨R,hr,hi,hmax⟩ := ih _ _ (Depth.next h hm hDM) (by omega)
      exact ⟨R,hr,incl_trans hDM.1 hi,hmax⟩
    · exact ⟨D,depth_closed _ h,incl_refl _,fun M hm hi =>
        Classical.byContradiction (fun he => existsUp ⟨M,hm,hi,he⟩)⟩

def spareN (T : Rows) (A : SetW) :=
  (spares T A (left T A) (right T A)).length
def usableN (T : Rows) (A : SetW) :=
  (usable T A (left T A) (right T A)).length
def hardN (T : Rows) (A : SetW) :=
  (hard T A (left T A) (right T A)).length
def excess (U : List Word) (A : SetW) := (inside U A).length - 2

theorem extra_point (hm : FranklWeakGround.Minimal T U) (ha : family T A)
    {x y z : Word} (hx : A x) (hy : A y) (hz : A z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 0 < excess U A := by
  have hi : ∀ w, A w → w ∈ inside U A := by
    intro w hw
    apply mem_pick.mpr
    refine ⟨(hm.2.1.2 w).mpr ?_,hw⟩
    obtain ⟨r,_,rfl⟩ := ha
    exact hw.1
  have hs : [x,y,z] ⊆ inside U A := by
    intro w hw
    apply hi
    simp at hw
    exact hw.elim (fun e => e.symm ▸ hx)
      (fun h => h.elim (fun e => e.symm ▸ hy) (fun e => e.symm ▸ hz))
  have le := (show [x,y,z].Nodup by simp [hxy,hxz,hyz]).length_le_of_subset hs
  change 3 ≤ _ at le
  unfold excess
  omega

/-- The maximal omission does not need depth three. It only has to contain
    two points: this excludes it from the empty/singleton part of the budget.
    Every usable receipt would have a common upper bound. -/
theorem strict_global (hm : FranklWeakGround.Minimal T U) :
    (∃ A ∈ lineList T, 0 < excess U A) ∨
    (∃ A ∈ lineList T, usableN T A < spareN T A) := by
  have ht := hm.1.1
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ ht.1
  obtain ⟨u,v,hu,hv,hne⟩ := two_in_row ht hm.1.2 hb
  have s := site_of_pair hm (List.mem_flatten.mpr ⟨b,hb,hu⟩)
    (List.mem_flatten.mpr ⟨b,hb,hv⟩) hne
  obtain ⟨R,hr,hi,hmax⟩ := max_above ht s.depth
  have large : Large R := ⟨u,v,hi u (span2_left _ _ _),hi v (span2_right _ _ _),hne⟩
  obtain ⟨r,hrr,er⟩ := hr
  obtain ⟨x,y,hx,hy,hxy⟩ := two_in_row ht hm.1.2 hrr
  have hxr : ¬ R x := by rw [er]; exact fun h => h.2 hx
  have hyr : ¬ R y := by rw [er]; exact fun h => h.2 hy
  have hxg : x ∈ T.flatten := List.mem_flatten.mpr ⟨r,hrr,hx⟩
  have hyg : y ∈ T.flatten := List.mem_flatten.mpr ⟨r,hrr,hy⟩
  let D := cl (family T) (labels [x,y])
  have hd : family T D := depth_closed _ (site_of_pair hm hxg hyg hxy).depth
  obtain ⟨eg,un⟩ := FranklRankAssemblyGround.minimal_uniform hm
  have good := FranklRankAssemblyGround.all_good ht hm.1.2 hxg hyg
  rw [← FranklRankAssemblyGround.pair_labels] at good
  have hl : D ∈ lineList T := mem_lines.mpr (un x y hxy good)
  have sd := FranklEnumerate.site hm eg un (mem_lines.mp hl)
  have dhit : ∀ z, D z → R z → 0 < excess U D := by
    intro z hz hrz
    exact extra_point hm hd (span2_left _ x y) (span2_right _ x y) hz hxy
      (fun e => hxr (e.symm ▸ hrz)) (fun e => hyr (e.symm ▸ hrz))
  have hp : D (left T D) :=
    (congrArg (fun C : SetW => C (left T D)) sd.anchor).mpr (span2_left _ _ _)
  have hq : D (right T D) :=
    (congrArg (fun C : SetW => C (right T D)) sd.anchor).mpr (span2_right _ _ _)
  by_cases h1 : R (left T D)
  · exact Or.inl ⟨D,hl,dhit _ hp h1⟩
  by_cases h2 : R (right T D)
  · exact Or.inl ⟨D,hl,dhit _ hq h2⟩
  exact Or.inr ⟨D,hl,maximal_reserve sd ⟨r,hrr,er⟩ large h1 h2 hmax⟩

theorem no_minimal_of_events (hm : FranklWeakGround.Minimal T U)
    (h : (events T).length ≤ (slots T).length) : False := by
  obtain ⟨eg,un⟩ := FranklRankAssemblyGround.minimal_uniform hm
  unfold events slots at h
  rw [keyed_length,keyed_length] at h
  exact FranklRankTwoCore.no_rankTwo_balance (lineList T) (spareN T) (usableN T)
    (excess U) (hardN T) (fun _ ha =>
      local_budget (FranklEnumerate.site hm eg un (mem_lines.mp ha)))
    (fun _ _ => usable_le _ _ _ _) h (strict_global hm)

#print axioms two_in_row
#print axioms max_above
#print axioms extra_point
#print axioms strict_global
#print axioms no_minimal_of_events
end
end FranklEnumerate
