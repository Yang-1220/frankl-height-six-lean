import AcceptanceThreeLayers
import AcceptanceProfileBalance

/- Actual lower rows and the terminal compression contradiction.
   In addition to the retained terminals, ONE selected center supplies
   enough extra slack. No list of all other centers is needed. -/
namespace FranklLeafCount
open FranklProfile FranklGenerators FApprovalR03 FranklThreeLayers
open FranklProfileBalance Classical
noncomputable section
abbrev Rows := List (List Word)
abbrev SetW := Region Word
variable {T : Rows} {p P q Q x y : Word} {D : List Word} {W : List SetW}

def Terminal (T : Rows) (x : Word) : Prop :=
  ∀ y ∈ T.flatten, y ≠ x → ∃ r ∈ T, x ∈ r ∧ y ∉ r

def Edge (T : Rows) (p P : Word) : Prop :=
  p ∈ T.flatten ∧ P ∈ T.flatten ∧ p ≠ P ∧
    ∀ E, family T E → E P → E p

def NoThree (T : Rows) : Prop :=
  ∀ p P, Edge T p P → Terminal T P

def LocalTwins (T : Rows) (p P : Word) : Prop :=
  ∀ z y, Edge T z y → z ≠ p → ∀ E, family T E → E P → (E z ↔ E y)

def Small (T : Rows) : Prop := ∀ z, 2 * occ readWord T z ≤ T.length

def Canon (T : Rows) (x : Word) := cl (family T) (One x)

def Present (T : Rows) (P Q : Word) :=
  T.filter (fun r => decide (readWord P r) && decide (readWord Q r))

def Retained (T : Rows) (P Q x : Word) : Prop :=
  x ∈ T.flatten ∧ Terminal T x ∧ x ≠ P ∧ x ≠ Q

def Extra (T : Rows) (D : List Word) (P Q : Word) (E : SetW) : Prop :=
  family T E ∧ ¬ E P ∧ ¬ E Q ∧
  ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ E = cl (family T) (Pair x y)

private theorem select {α : Type} (L : List α) (f : α → Prop) :
    ∃ K : List α, K.Nodup ∧ ∀ x, x ∈ K ↔ x ∈ L ∧ f x := by
  induction L with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a L ih =>
    obtain ⟨K,hk,he⟩ := ih
    by_cases h : f a ∧ a ∉ K
    · refine ⟨a::K,List.nodup_cons.mpr ⟨h.2,hk⟩,?_⟩
      intro x
      rw [List.mem_cons,he,List.mem_cons]
      constructor
      · rintro (rfl | ⟨hx,hfx⟩)
        · exact ⟨Or.inl rfl,h.1⟩
        · exact ⟨Or.inr hx,hfx⟩
      · rintro ⟨h1,h2⟩
        exact h1.elim Or.inl (fun hx => Or.inr ⟨hx,h2⟩)
    · refine ⟨K,hk,?_⟩
      intro x
      constructor
      · intro hx
        have hx' := (he x).mp hx
        exact ⟨List.mem_cons.mpr (Or.inr hx'.1),hx'.2⟩
      · rintro ⟨hx,hf⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Classical.byContradiction (fun hn => h ⟨hf,hn⟩)
        · exact (he x).mpr ⟨hx,hf⟩

theorem retained_list (T : Rows) (P Q : Word) :
    ∃ D : List Word, D.Nodup ∧ ∀ x, x ∈ D ↔ Retained T P Q x := by
  exact select T.flatten (fun x => Terminal T x ∧ x ≠ P ∧ x ≠ Q)

theorem extra_list (T : Rows) (D : List Word) (P Q : Word) :
    ∃ W : List SetW, W.Nodup ∧ ∀ E, E ∈ W ↔ Extra T D P Q E := by
  obtain ⟨K,hk,he⟩ := select (T.map (omission T)) (Extra T D P Q)
  refine ⟨K,hk,?_⟩
  intro E
  rw [he]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨r,hr,eq⟩ := h.1
  exact List.mem_map.mpr ⟨r,hr,eq.symm⟩

theorem balance (sm : Small T) (P Q : Word) :
    (Present T P Q).length ≤ (avoidRows T P Q).length := by
  have h := pair_balance_rows T P Q (sm P) (sm Q)
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter] at h
  have he : T.filter (fun r => !decide (readWord P r) && !decide (readWord Q r)) =
      avoidRows T P Q := by
    apply List.filter_congr
    intro r _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    rfl
  rw [he] at h
  exact h

theorem present_omission (hP : P ∈ T.flatten) (hQ : Q ∈ T.flatten)
    {E : SetW} (he : family T E) (hep : ¬ E P) (heq : ¬ E Q) :
    E ∈ (Present T P Q).map (omission T) := by
  obtain ⟨r,hr,rfl⟩ := he
  have hp : P ∈ r := Classical.byContradiction (fun hn => hep ⟨hP,hn⟩)
  have hq : Q ∈ r := Classical.byContradiction (fun hn => heq ⟨hQ,hn⟩)
  exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [readWord,hp,hq]⟩,rfl⟩

theorem weak_closed (ht : valid readWord T) : ClosedWhenGood (family T) :=
  closed_of_finite_meets (family T) (inter ht) (T.map (omission T))
    (by rintro E ⟨r,hr,rfl⟩; exact List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem canon_closed (ht : valid readWord T) (sm : Small T) (hx : x ∈ T.flatten) :
    family T (Canon T x) := by
  apply weak_closed ht
  have h : ∃ r ∈ T, x ∉ r := by
    apply Classical.byContradiction
    intro hn
    have hall : occ readWord T x = T.length := by
      apply List.countP_eq_length.mpr
      intro r hr
      exact decide_eq_true (Classical.byContradiction (fun h => hn ⟨r,hr,h⟩))
    have hs := sm x
    have hpos := List.length_pos_iff.mpr ht.1
    omega
  obtain ⟨r,hr,hn⟩ := h
  exact ⟨omission T r,⟨r,hr,rfl⟩,fun y hy =>
    (show y = x from hy).symm ▸ (show omission T r x from ⟨hx,hn⟩)⟩

theorem canon_self (T : Rows) (x : Word) : Canon T x x := extensive _ _ _ rfl

theorem Terminal.avoid (ht : Terminal T x) (hy : y ∈ T.flatten) (hne : y ≠ x) :
    ¬ Canon T y x := by
  obtain ⟨r,hr,hx,hny⟩ := ht y hy hne
  intro hc
  have hs : Incl (One y) (omission T r) :=
    fun z hz => (show z = y from hz).symm ▸ (show omission T r y from ⟨hy,hny⟩)
  exact (hc (omission T r) ⟨r,hr,rfl⟩ hs).2 hx

theorem Terminal.not_extra (hD : ∀ t, t ∈ D ↔ Retained T P Q t)
    (hz : x ∈ T.flatten) (hw : ∀ E, E ∈ W ↔ Extra T D P Q E) :
    Canon T x ∉ W := by
  intro h
  obtain ⟨_,_,_,a,ha,b,hb,hne,he⟩ := (hw _).mp h
  have ca : Canon T x a := by rw [he]; exact extensive _ _ _ (Or.inl rfl)
  have cb : Canon T x b := by rw [he]; exact extensive _ _ _ (Or.inr rfl)
  by_cases hxa : x = a
  · exact ((hD _).mp hb).2.1.avoid hz (fun e => hne (hxa.symm.trans e)) cb
  · exact ((hD _).mp ha).2.1.avoid hz hxa ca

theorem lower (ht : valid readWord T) (sm : Small T)
    (hp : p ∈ T.flatten) (hP : P ∈ T.flatten) (hQ : Q ∈ T.flatten)
    (hpP : p ≠ P) (hpQ : p ≠ Q)
    (hnp : ¬ Terminal T p) (htP : Terminal T P) (htQ : Terminal T Q)
    (hemp : family T BottomInput)
    (nd : D.Nodup) (hD : ∀ t, t ∈ D ↔ Retained T P Q t)
    (nw : W.Nodup) (hw : ∀ E, E ∈ W ↔ Extra T D P Q E) :
    2 + D.length + W.length ≤ (Present T P Q).length := by
  let V := p :: D
  have hv : V.Nodup := List.nodup_cons.mpr
    ⟨fun h => hnp ((hD p).mp h).2.1,nd⟩
  have hvdata : ∀ z ∈ V, z ∈ T.flatten ∧ z ≠ P ∧ z ≠ Q := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact ⟨hp,hpP,hpQ⟩
    · have hh := (hD _).mp h
      exact ⟨hh.1,hh.2.2⟩
  have hinj : ∀ a ∈ V, ∀ b ∈ V, Canon T a = Canon T b → a = b := by
    intro a ha b hb he
    apply Classical.byContradiction
    intro hn
    have hga := (hvdata a ha).1
    have hgb := (hvdata b hb).1
    rcases List.mem_cons.mp ha with e | h
    · rcases List.mem_cons.mp hb with f | h'
      · exact hn (e.trans f.symm)
      · exact ((hD _).mp h').2.1.avoid hga hn (he.symm ▸ canon_self T b)
    · exact ((hD _).mp h).2.1.avoid hgb (Ne.symm hn) (he ▸ canon_self T a)
  have hcan := nodup_map_on V (Canon T) hv hinj
  let L := BottomInput :: (V.map (Canon T) ++ W)
  have hnod : L.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨z,_,he⟩ := List.mem_map.mp h
        exact (show BottomInput z from he ▸ canon_self T z)
      · obtain ⟨_,_,_,a,_,b,_,_,he⟩ := (hw _).mp h
        exact (show BottomInput a from he.symm ▸
          (show cl (family T) (Pair a b) a from extensive _ _ _ (Or.inl rfl)))
    · apply List.nodup_append.mpr
      refine ⟨hcan,nw,?_⟩
      intro a ha b hb he
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp ha
      exact Terminal.not_extra hD (hvdata _ hz).1 hw ((eq.trans he).symm ▸ hb)
  have hsub : L ⊆ (Present T P Q).map (omission T) := by
    intro E he
    rcases List.mem_cons.mp he with rfl | h
    · exact present_omission hP hQ hemp (fun h => h) (fun h => h)
    rcases List.mem_append.mp h with h | h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      obtain ⟨hgz,hzP,hzQ⟩ := hvdata _ hz
      exact present_omission hP hQ (canon_closed ht sm hgz) (htP.avoid hgz hzP) (htQ.avoid hgz hzQ)
    · obtain ⟨he,hp',hq',_⟩ := (hw _).mp h
      exact present_omission hP hQ he hp' hq'
  have h := hnod.length_le_of_subset hsub
  simp only [L,V,List.length_cons,List.length_append,List.length_map] at h
  omega

theorem Edge.not_terminal (h : Edge T p P) : ¬ Terminal T p := by
  intro hterm
  obtain ⟨r,hr,hpr,hPr⟩ := hterm P h.2.1 (Ne.symm h.2.2.1)
  exact (h.2.2.2 (omission T r) ⟨r,hr,rfl⟩ ⟨h.2.1,hPr⟩).2 hpr

theorem nonterminal_edge (hz : x ∈ T.flatten) (hnt : ¬ Terminal T x) :
    ∃ y, Edge T x y := by
  apply Classical.byContradiction
  intro bad
  apply hnt
  intro y hy hne
  apply Classical.byContradiction
  intro no
  apply bad
  refine ⟨y,hz,hy,Ne.symm hne,?_⟩
  rintro E ⟨r,hr,rfl⟩ hey
  exact ⟨hz,fun hxr => no ⟨r,hr,hxr,hey.2⟩⟩

theorem recover (hs : NoThree T) (htw : LocalTwins T p P)
    (ep : Edge T p P) (hD : ∀ t, t ∈ D ↔ Retained T P Q t) :
    Recoverable (Fiber (family T) P Q) D := by
  intro z
  by_cases hz : z ∈ T.flatten
  · by_cases hterm : Terminal T z
    · by_cases he : z = P
      · subst z
        exact Or.inl (fun _ _ ha hb => ⟨fun _ => hb.2.1,fun _ => ha.2.1⟩)
      by_cases he' : z = Q
      · subst z
        exact Or.inl (fun _ _ ha hb => ⟨fun _ => hb.2.2,fun _ => ha.2.2⟩)
      exact Or.inr ⟨z,(hD _).mpr ⟨hz,hterm,he,he'⟩,fun _ _ => Iff.rfl⟩
    · by_cases he : z = p
      · subst z
        exact Or.inl (fun _ _ ha hb =>
          ⟨fun _ => ep.2.2.2 _ hb.1 hb.2.1,fun _ => ep.2.2.2 _ ha.1 ha.2.1⟩)
      obtain ⟨y,ey⟩ := nonterminal_edge hz hterm
      have ht : ∀ E, Fiber (family T) P Q E → (E z ↔ E y) :=
        fun E h => htw z y ey he E h.1 h.2.1
      by_cases hy : y = P
      · subst y
        exact Or.inl (fun _ _ ha hb =>
          ⟨fun _ => (ht _ hb).mpr hb.2.1,fun _ => (ht _ ha).mpr ha.2.1⟩)
      by_cases hy' : y = Q
      · subst y
        exact Or.inl (fun _ _ ha hb =>
          ⟨fun _ => (ht _ hb).mpr hb.2.2,fun _ => (ht _ ha).mpr ha.2.2⟩)
      exact Or.inr ⟨y,(hD _).mpr ⟨ey.2.1,hs _ _ ey,hy,hy'⟩,ht⟩
  · have ha : ∀ E, family T E → ¬ E z := by
      rintro _ ⟨r,_,rfl⟩ h
      exact hz h.1
    exact Or.inl (fun _ _ h k =>
      ⟨fun a => False.elim (ha _ h.1 a),fun b => False.elim (ha _ k.1 b)⟩)

def TerminalCap (T : Rows) : Prop :=
  ∀ x y, x ∈ T.flatten → y ∈ T.flatten → Terminal T x → Terminal T y →
    x ≠ y → Good (family T) (Pair x y) →
    ¬ Depth (family T) (cl (family T) (Pair x y)) 4

/-- Two distinct leaf targets are impossible under the remaining structural
    inputs. The sources p and q need not be different. -/
theorem two_targets_false (ht : valid readWord T) (sm : Small T)
    (ep : Edge T p P) (eq : Edge T q Q) (hne : P ≠ Q)
    (hs : NoThree T) (htw : LocalTwins T p P) (cap : TerminalCap T)
    (hp : Leaf (family T) p P) (hq : Leaf (family T) q Q) : False := by
  obtain ⟨D,nd,hD⟩ := retained_list T P Q
  obtain ⟨W,nw,hw⟩ := extra_list T D P Q
  have hP := hs _ _ ep
  have hQ := hs _ _ eq
  have hpQ : p ≠ Q := fun e => ep.not_terminal (e.symm ▸ hQ)
  have hd : ∀ x ∈ D, x ≠ p ∧ x ≠ P ∧ x ≠ q ∧ x ≠ Q := by
    intro x hx
    obtain ⟨_,hterm,hxP,hxQ⟩ := (hD _).mp hx
    exact ⟨fun e => ep.not_terminal (e ▸ hterm), hxP,
      fun e => eq.not_terminal (e ▸ hterm),hxQ⟩
  have hcap : PairCap (family T) D := by
    intro x hx y hy
    obtain ⟨hxg,hxt,_⟩ := (hD _).mp hx
    obtain ⟨hyg,hyt,_⟩ := (hD _).mp hy
    exact cap x y hxg hyg hxt hyt
  have hw' : Witnesses (family T) D P Q W := by
    intro x hx y hy hxy hg h1 h2
    exact (hw _).mpr ⟨weak_closed ht _ hg,h1,h2,x,hx,y,hy,hxy,rfl⟩
  have hu := word_two_leaf_bound ht ep.2.1 eq.2.1 hp hq
    (Ne.symm hne) (Ne.symm hpQ) hd (recover hs htw ep hD) hcap hw'
  have hl := lower ht sm ep.1 ep.2.1 eq.2.1 ep.2.2.1 hpQ
    ep.not_terminal hP hQ hp.empty nd hD nw hw
  have hb := balance sm P Q
  omega

def UniquePredecessor (T : Rows) : Prop :=
  ∀ p q s, Edge T p s → Edge T q s → p = q

theorem empty_omission (ht : valid readWord T) : family T BottomInput := by
  have hne : Good (family T) BottomInput := by
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ ht.1
    exact ⟨omission T r,⟨r,hr,rfl⟩,fun _ h => False.elim h⟩
  have hc := weak_closed ht _ hne
  have eq : cl (family T) BottomInput = BottomInput := by
    apply incl_antisymm
    · intro x hx
      obtain ⟨r,hr,he⟩ := hc
      have hxg : x ∈ T.flatten := (show omission T r x from he ▸ hx).1
      obtain ⟨b,hb,hxb⟩ := List.mem_flatten.mp hxg
      exact (hx (omission T b) ⟨b,hb,rfl⟩ (fun _ h => False.elim h)).2 hxb
    · exact extensive _ _
  exact eq ▸ hc

theorem edge_of_canon (ht : valid readWord T) (sm : Small T)
    (hy : y ∈ T.flatten) (hne : x ≠ y) (hc : Canon T y x) : Edge T x y := by
  obtain ⟨r,_,he⟩ := canon_closed ht sm hy
  refine ⟨(show omission T r x from he ▸ hc).1,hy,hne,?_⟩
  intro E hE hey
  exact hc E hE (fun z hz => (show z = y from hz).symm ▸ hey)

theorem leaf_of_edge (ht : valid readWord T) (sm : Small T)
    (hs : NoThree T) (hu : UniquePredecessor T) (ep : Edge T p P) :
    Leaf (family T) p P := by
  have he : Canon T p = One p := by
    apply incl_antisymm
    · intro x hx
      change x = p
      apply Classical.byContradiction
      intro hne
      exact ep.not_terminal (hs _ _ (edge_of_canon ht sm ep.1 hne hx))
    · exact extensive _ _
  have hCp := canon_closed ht sm ep.1
  rw [he] at hCp
  have hCP := canon_closed ht sm ep.2.1
  have he' : Canon T P = Pair p P := by
    apply incl_antisymm
    · intro x hx
      by_cases hn : x = P
      · exact Or.inr hn
      exact Or.inl (hu x p P (edge_of_canon ht sm ep.2.1 hn hx) ep)
    · intro x hx
      rcases hx with rfl | rfl
      · exact ep.2.2.2 _ hCP (canon_self T P)
      · exact canon_self T _
  rw [he'] at hCP
  exact ⟨ep.2.2.1,empty_omission ht,hCp,hCP,ep.2.2.2⟩

/-- Reduced statement: only the four structural implications are inputs.
    Closed canonical witnesses, all finite support lists, the frequency
    comparison, counting and the strict contradiction are derived. -/
theorem many_branch (ht : valid readWord T) (sm : Small T)
    (hs : NoThree T) (hu : UniquePredecessor T)
    (htw : ∀ z t, Edge T z t → LocalTwins T z t) (cap : TerminalCap T)
    (ep : Edge T p P) (eq : Edge T q Q) (hne : P ≠ Q) : False :=
  two_targets_false ht sm ep eq hne hs (htw _ _ ep) cap
    (leaf_of_edge ht sm hs hu ep) (leaf_of_edge ht sm hs hu eq)

end
#print axioms empty_omission
#print axioms leaf_of_edge
#print axioms many_branch
#print axioms balance
#print axioms lower
#print axioms recover
#print axioms two_targets_false
end FranklLeafCount
