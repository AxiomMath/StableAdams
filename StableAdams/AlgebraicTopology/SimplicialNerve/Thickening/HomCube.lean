module

public import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The hom simplicial sets of the thickening are cubes

For a linear order `J` and `i ≤ j`, the nerve of the endpoint-subset poset `Path i j` is naturally
isomorphic to the cube `(Δ[1])^{(i, j)}` on the open interval `(i, j)`: a chain of endpoint subsets
`S_0 ⊆ ⋯ ⊆ S_q` is sent to the characteristic functions of its interior, `v ↦ (t ↦ [v ∈ S_t])`.
Union with a split vertex `k` corresponds to the positive face `t_k = 1`, the product of the two
smaller cubes.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening

namespace StableAdams.SectionedFibrationClassification

namespace CubeNerve

universe v

open SSet

/-! ### Cubes -/

/-- **The cube** `(Δ[1])^ι`: degreewise families of simplices of `Δ[1]`. -/
def Cube (ι : Type v) : SSet.{v} where
  obj U := ι → (Δ[1] : SSet.{v}).obj U
  map θ := ↾fun x v => (Δ[1] : SSet.{v}).map θ (x v)
  map_id U := ConcreteCategory.hom_ext _ _ fun x => funext fun v => by
    change (Δ[1] : SSet.{v}).map (𝟙 U) (x v) = x v
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => funext fun v => by
    change (Δ[1] : SSet.{v}).map (θ ≫ θ') (x v) = (Δ[1] : SSet.{v}).map θ' ((Δ[1] : SSet.{v}).map θ (x v))
    rw [Functor.map_comp]; rfl

/-- A point of the cube as a family. -/
abbrev cv {ι : Type v} {U : SimplexCategoryᵒᵖ} (x : (Cube ι).obj U) : ι → (Δ[1] : SSet.{v}).obj U := x

/-- A family as a point of the cube. -/
abbrev mkC {ι : Type v} {U : SimplexCategoryᵒᵖ} (x : ι → (Δ[1] : SSet.{v}).obj U) : (Cube ι).obj U := x

lemma cube_map_apply {ι : Type v} {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (x : (Cube ι).obj U) (w : ι) :
    cv ((Cube ι).map θ x) w = (Δ[1] : SSet.{v}).map θ (cv x w) := rfl

variable {J : Type v} [LinearOrder J]

/-- The open interval `(i, j)`: the interior vertices. -/
abbrev Int (i j : J) : Type v := {w : J // i < w ∧ w < j}

/-- `Path i j` is thin. -/
lemma path_hom_ext {i j : J} {S S' : Path i j} (f g : S ⟶ S') : f = g :=
  InducedCategory.hom_ext (Subsingleton.elim _ _)

lemma path_le {i j : J} {S S' : Path i j} (f : S ⟶ S') : S.I ⊆ S'.I := f.hom.le

/-- A path from an inclusion. -/
def pathHom {i j : J} {S S' : Path i j} (h : S.I ⊆ S'.I) : S ⟶ S' := ⟨homOfLE h⟩

/-! ### Chains of endpoint subsets as cubes -/

open scoped Classical in
/-- The characteristic function of `w` along a chain. -/
noncomputable def ind {i j : J} {q : ℕ} (F : ComposableArrows (Path i j) q) (w : J) : Fin (q + 1) →o Fin 2 where
  toFun t := if w ∈ (F.obj t).I then 1 else 0
  monotone' t t' h := by
    have hs := path_le (F.map (homOfLE h))
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hs h1) h2
    · exact Fin.zero_le _
    · exact le_rfl

/-- **The chain-to-cube map** `nerve (Path i j) → (Δ[1])^{(i, j)}`. -/
noncomputable def toCube (i j : J) : nerve (Path i j) ⟶ Cube (Int i j) where
  app U := ↾fun F => mkC fun w => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (ind F w.1))
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun F => funext fun w => by
    apply stdSimplex.objEquiv.injective
    ext t : 3
    rfl

open scoped Classical in
lemma toCube_app {i j : J} {U : SimplexCategoryᵒᵖ} (F : (nerve (Path i j)).obj U) (w : Int i j)
    (t : Fin (U.unop.len + 1)) :
    (stdSimplex.objEquiv (cv ((toCube i j).app U F) w)).toOrderHom t = if w.1 ∈ (F.obj t).I then 1 else 0 := rfl

/-- The path determined by a point of the cube. -/
def cubePath {i j : J} (hij : i ≤ j) (S : Set (Int i j)) : Path i j where
  I := {i, j} ∪ Subtype.val '' S
  left := Or.inl (Or.inl rfl)
  right := Or.inl (Or.inr rfl)
  left_le k := by
    rintro ((rfl | rfl) | ⟨w, -, rfl⟩)
    · exact le_rfl
    · exact hij
    · exact w.2.1.le
  le_right k := by
    rintro ((rfl | rfl) | ⟨w, -, rfl⟩)
    · exact hij
    · exact le_rfl
    · exact w.2.2.le

lemma mem_cubePath {i j : J} (hij : i ≤ j) (S : Set (Int i j)) (w : Int i j) :
    w.1 ∈ (cubePath hij S).I ↔ w ∈ S := by
  constructor
  · rintro ((h | h) | ⟨w', hw', e⟩)
    · exact absurd h (ne_of_gt w.2.1)
    · exact absurd h (ne_of_lt w.2.2)
    · rwa [← Subtype.ext e]
  · intro h; exact Or.inr ⟨w, h, rfl⟩

/-- **The cube-to-chain map.** -/
def ofCube {i j : J} (hij : i ≤ j) : Cube (Int i j) ⟶ nerve (Path i j) where
  app U := ↾fun x => {
    obj := fun t => cubePath hij {w | (stdSimplex.objEquiv (cv x w)).toOrderHom t = 1}
    map := fun {t t'} h => pathHom (by
      rintro k ((hk | hk) | ⟨w, hw, rfl⟩)
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr hk)
      · refine Or.inr ⟨w, ?_, rfl⟩
        have hle := (stdSimplex.objEquiv (cv x w)).toOrderHom.monotone (leOfHom h)
        change (stdSimplex.objEquiv (cv x w)).toOrderHom t = 1 at hw
        change (stdSimplex.objEquiv (cv x w)).toOrderHom t' = 1
        rw [hw] at hle
        exact le_antisymm (Fin.le_last _) hle)
    map_id := fun _ => path_hom_ext _ _
    map_comp := fun _ _ => path_hom_ext _ _ }
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun x =>
    CategoryTheory.Functor.ext (fun t => rfl) (fun _ _ _ => path_hom_ext _ _)

lemma fin2_eq_one_iff (a : Fin 2) : a ≠ 0 ↔ a = 1 := by
  constructor
  · intro h; apply Fin.ext; have := Fin.val_ne_of_ne h; have := a.isLt; simp at this ⊢; omega
  · rintro rfl; decide

/-- **`nerve (Path i j) ≅ (Δ[1])^{(i, j)}`** for `i ≤ j`. -/
noncomputable def cubeIso {i j : J} (hij : i ≤ j) : nerve (Path i j) ≅ Cube (Int i j) where
  hom := toCube i j
  inv := ofCube hij
  hom_inv_id := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun F => ?_)
    refine CategoryTheory.Functor.ext (fun t => ?_) (fun _ _ _ => path_hom_ext _ _)
    apply Path.ext
    ext k
    change k ∈ (cubePath hij {w | (stdSimplex.objEquiv (cv ((toCube i j).app U F) w)).toOrderHom t = 1}).I ↔ k ∈ (F.obj t).I
    constructor
    · rintro ((rfl | rfl) | ⟨w, hw, rfl⟩)
      · exact (F.obj t).left
      · exact (F.obj t).right
      · change (stdSimplex.objEquiv (cv ((toCube i j).app U F) w)).toOrderHom t = 1 at hw
        rw [toCube_app] at hw
        by_contra hc
        rw [ite_eq_right hc] at hw
        exact absurd hw (by decide)
    · intro hk
      rcases eq_or_lt_of_le ((F.obj t).left_le k hk) with h1 | h1
      · exact Or.inl (Or.inl h1.symm)
      rcases eq_or_lt_of_le ((F.obj t).le_right k hk) with h2 | h2
      · exact Or.inl (Or.inr h2)
      refine Or.inr ⟨⟨k, h1, h2⟩, ?_, rfl⟩
      change (stdSimplex.objEquiv (cv ((toCube i j).app U F) ⟨k, h1, h2⟩)).toOrderHom t = 1
      rw [toCube_app, ite_eq_left hk]
  inv_hom_id := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => funext fun w => ?_)
    apply stdSimplex.objEquiv.injective
    ext t : 3
    change (stdSimplex.objEquiv (cv ((toCube i j).app U ((ofCube hij).app U x)) w)).toOrderHom t =
      (stdSimplex.objEquiv (cv x w)).toOrderHom t
    rw [toCube_app]
    classical
    change (if w.1 ∈ (cubePath hij _).I then (1 : Fin 2) else 0) = _
    by_cases h : (stdSimplex.objEquiv (cv x w)).toOrderHom t = 1
    · rw [ite_eq_left ((mem_cubePath hij _ w).2 h), h]
    · rw [ite_eq_right (fun h' => h ((mem_cubePath hij _ w).1 h'))]
      exact (not_not.1 (mt (fin2_eq_one_iff _).1 h)).symm


/-! ### Composition is the positive face -/

/-- The constant vertex `ε` of `Δ[1]` in degree `U`. -/
def cst (ε : Fin 2) (U : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{v}).obj U :=
  stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ ε)

lemma cst_map (ε : Fin 2) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) : (Δ[1] : SSet.{v}).map θ (cst ε U) = cst ε V := rfl

/-- **The positive face `t_c = 1`**: `(Δ[1])^{(a, c)} × (Δ[1])^{(c, b)} → (Δ[1])^{(a, b)}`. -/
noncomputable def glue (a c b : J) : Cube (Int a c) ⊗ Cube (Int c b) ⟶ Cube (Int a b) where
  app U := ↾fun xy => mkC fun w =>
    if h : w.1 < c then cv xy.1 ⟨w.1, w.2.1, h⟩ else if h' : c < w.1 then cv xy.2 ⟨w.1, h', w.2.2⟩ else cst 1 U
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun xy => funext fun w => by
    change (if h : w.1 < c then _ else if h' : c < w.1 then _ else cst 1 V) =
      (Δ[1] : SSet.{v}).map θ (if h : w.1 < c then _ else if h' : c < w.1 then _ else cst 1 U)
    split_ifs <;> rfl

open scoped Classical in
lemma glue_val (a c b : J) {U : SimplexCategoryᵒᵖ} (x : (Cube (Int a c)).obj U) (y : (Cube (Int c b)).obj U)
    (w : Int a b) (t : Fin (U.unop.len + 1)) :
    (stdSimplex.objEquiv (cv ((glue a c b).app U ((x, y) : (Cube (Int a c) ⊗ Cube (Int c b) : SSet.{v}).obj U)) w)).toOrderHom t =
      if h : w.1 < c then (stdSimplex.objEquiv (cv x ⟨w.1, w.2.1, h⟩)).toOrderHom t
      else if h' : c < w.1 then (stdSimplex.objEquiv (cv y ⟨w.1, h', w.2.2⟩)).toOrderHom t else 1 := by
  change (stdSimplex.objEquiv (if h : w.1 < c then _ else if h' : c < w.1 then _ else cst 1 U)).toOrderHom t = _
  split_ifs <;> rfl

/-- **Composition of chains is the positive face**: under the cube identifications, union of chains
through `c` is `glue`. -/
lemma toCube_comp (a c b : SimplicialThickening J) :
    EnrichedCategory.comp (V := SSet.{v}) a c b ≫ toCube a.as b.as =
      (toCube a.as c.as ⊗ₘ toCube c.as b.as) ≫ glue a.as c.as b.as := by
  classical
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun FG => funext fun w => ?_)
  obtain ⟨F, G⟩ := FG
  let F' : ComposableArrows (Path a.as c.as) U.unop.len := F
  let G' : ComposableArrows (Path c.as b.as) U.unop.len := G
  apply stdSimplex.objEquiv.injective
  ext t : 3
  change (stdSimplex.objEquiv (cv ((toCube a.as b.as).app U (F'.prod' G' ⋙ compFunctor a c b)) w)).toOrderHom t =
    (stdSimplex.objEquiv (cv ((glue a.as c.as b.as).app U
      (((toCube a.as c.as).app U F', (toCube c.as b.as).app U G') : (Cube _ ⊗ Cube _ : SSet.{v}).obj U)) w)).toOrderHom t
  rw [glue_val]
  change (if w.1 ∈ ((F'.prod' G' ⋙ compFunctor a c b).obj t).I then (1 : Fin 2) else 0) =
    (if h : w.1 < c.as then (if w.1 ∈ (F'.obj t).I then 1 else 0)
      else if h' : c.as < w.1 then (if w.1 ∈ (G'.obj t).I then 1 else 0) else 1)
  rw [show ((F'.prod' G' ⋙ compFunctor a c b).obj t).I = (F'.obj t).I ∪ (G'.obj t).I from rfl]
  have hF : ∀ z ∈ (F'.obj t).I, z ≤ c.as := (F'.obj t).le_right
  have hG : ∀ z ∈ (G'.obj t).I, c.as ≤ z := (G'.obj t).left_le
  have hc : c.as ∈ (F'.obj t).I := (F'.obj t).right
  by_cases hw1 : w.1 < c.as
  · rw [dite_eq_left hw1]
    by_cases hm : w.1 ∈ (F'.obj t).I
    · rw [ite_eq_left (Set.mem_union_left _ hm), ite_eq_left hm]
    · rw [ite_eq_right (show w.1 ∉ (F'.obj t).I ∪ (G'.obj t).I from fun h => h.elim hm (fun h' => absurd (hG _ h') (not_le.2 hw1))), ite_eq_right hm]
  · by_cases hw2 : c.as < w.1
    · rw [dite_eq_right hw1, dite_eq_left hw2]
      by_cases hm : w.1 ∈ (G'.obj t).I
      · rw [ite_eq_left (Set.mem_union_right _ hm), ite_eq_left hm]
      · rw [ite_eq_right (show w.1 ∉ (F'.obj t).I ∪ (G'.obj t).I from fun h => h.elim (fun h' => absurd (hF _ h') (not_le.2 hw2)) hm), ite_eq_right hm]
    · have e : w.1 = c.as := le_antisymm (not_lt.1 hw2) (not_lt.1 hw1)
      rw [dite_eq_right hw1, dite_eq_right hw2, ite_eq_left (Set.mem_union_left _ (show w.1 ∈ (F'.obj t).I by rw [e]; exact hc))]

end CubeNerve

end StableAdams.SectionedFibrationClassification
