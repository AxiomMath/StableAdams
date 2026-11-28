module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.ParameterPairing
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeFunctor
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The truncation prism and the weakness of `H(C, W) → H(C × [1], W₁)`

`hammock-relative-transformation-prisms` in the instance needed for the cylinder: on
`E = C × [1]` (marked arrows `W₁`, `WFst W`) the natural transformation `p ⋙ i₀ ⟹ 1_E`
(`p` the projection, `i₀ = (-, 0)`; components `(1_c, 0 ≤ i)`, all in `W₁`) gives, for every pair
`x, y` of `C`, the actual simplicial homotopy

`truncH x y : H(E, W₁)((x,0),(y,0)) × Δ[1] ⟶ H(E, W₁)((x,0),(y,0))`

(a word `w` and a row index `l : [n] → [1]`: in row `j` every object `(a, i)` of `w` becomes
`(a, i ∧ l_j)`; the vertical arrows are the actual composites, all in `W₁`; then normalize), with

* `truncH_zero`: at `l ≡ 0` it is `H(p) ≫ H(i₀)`;
* `truncH_one`: at `l ≡ 1` it is the identity.

Since `H(i₀) ≫ H(p) = H(i₀ ⋙ p) = 1`, `H(i₀)(x, y)` and `H(p)((x,0),(y,0))` are simplicial
homotopy inverse, hence weak (`homMap_incl_weak`).
-/

open CategoryTheory Quiver Simplicial MonoidalCategory CartesianMonoidalCategory

universe v u w

namespace StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock.Column StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

/-! ### Truncation `[1] × [1] → [1]` -/

/-- `tr i l = i ∧ l`, by cases on the first argument (so `tr 0 l = 0` definitionally). -/
def tr (i l : Fin 2) : Fin 2 :=
  match i with
  | ⟨0, _⟩ => 0
  | ⟨_ + 1, _⟩ => l

lemma tr_zero (l : Fin 2) : tr 0 l = 0 := rfl

lemma tr_mono {i i' l l' : Fin 2} (hi : i ≤ i') (hl : l ≤ l') : tr i l ≤ tr i' l' := by
  revert i i' l l'; decide

lemma tr_one_right (i : Fin 2) : tr i 1 = i := by revert i; decide

lemma tr_zero_right (i : Fin 2) : tr i 0 = 0 := by revert i; decide

variable {C : Type u} [Category.{v} C]

/-- **The truncation functor** `m : (C × [1]) × [1] ⥤ C × [1]`, `((a, i), l) ↦ (a, i ∧ l)`. -/
def mTr : (C × Fin 2) × Fin 2 ⥤ C × Fin 2 where
  obj z := (z.1.1, tr z.1.2 z.2)
  map f := (f.1.1, homOfLE (tr_mono (leOfHom f.1.2) (leOfHom f.2)))
  map_id _ := rfl
  map_comp _ _ := rfl

variable {W : MorphismProperty C} [W.IsMultiplicative]

lemma mTr_rel : WFst (WFst W) ≤ (WFst W).inverseImage (mTr (C := C)) := fun _ _ _ h => h

/-- The projection `p : C × [1] ⥤ C`. -/
abbrev pr : C × Fin 2 ⥤ C := CategoryTheory.Prod.fst C (Fin 2)

lemma pr_rel : WFst W ≤ W.inverseImage (pr (C := C)) := fun _ _ _ h => h

lemma incl_one_mTr : incl 1 ⋙ mTr (C := C) = 𝟭 (C × Fin 2) :=
  CategoryTheory.Functor.ext (fun (z : C × Fin 2) => Prod.ext rfl (tr_one_right z.2)) (fun X Y f =>
    Prod.ext (by rw [prod_comp_fst, prod_comp_fst, eqToHom_fst, eqToHom_fst]; erw [eqToHom_refl, eqToHom_refl]; simp [mTr]) (Subsingleton.elim _ _))

lemma incl_zero_mTr : incl 0 ⋙ mTr (C := C) = pr ⋙ incl 0 :=
  CategoryTheory.Functor.ext (fun (z : C × Fin 2) => Prod.ext rfl (tr_zero_right z.2)) (fun X Y f =>
    Prod.ext (by rw [prod_comp_fst, prod_comp_fst, eqToHom_fst, eqToHom_fst]; erw [eqToHom_refl, eqToHom_refl]; simp [mTr]) (Subsingleton.elim _ _))

/-! ### Congruence of the normalized action in the functor -/

lemma rmap_heq {D : Type u} [Category.{v} D] {V : MorphismProperty D} [V.IsMultiplicative]
    {F F' : C ⥤ D} (h : F = F') (hF : W ≤ V.inverseImage F) (hF' : W ≤ V.inverseImage F')
    {q : ℕ} {X Y : C} (w : RWord W q X Y) : HEq (w.map F hF) (w.map F' hF') := by
  subst h; rfl

/-! ### The truncation prism -/

variable {n : ℕ}

/-- The truncated word of a word `w` at the row index `l`. -/
def trWord {x y : C} (w : HammockWord (W := WFst W) n (x, 0) (y, 0))
    (l : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) : HammockWord (W := WFst W) n (x, 0) (y, 0) :=
  (mapQ mTr mTr_rel).mapPath ((pairQ l).mapPath w)

lemma restrict_mapQ_pair {m : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {a b : VChain (WFst W) n} (w : Path a b) (l : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) :
    (restrictQ θ).mapPath ((mapQ mTr mTr_rel).mapPath ((pairQ l).mapPath w)) =
      (mapQ mTr mTr_rel).mapPath ((pairQ (θ ≫ l)).mapPath ((restrictQ θ).mapPath w)) := by
  rw [restrictQ_mapPath_mapQ, restrict_pairQ]
  rfl

lemma restrict_trWord {m : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) {x y : C}
    (w : HammockWord (W := WFst W) n (x, 0) (y, 0)) (l : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) :
    (trWord w l).restrict θ = trWord (w.restrict θ) (θ ≫ l) :=
  restrict_mapQ_pair θ w l

lemma norm_trWord_norm {x y : C} (w : HammockWord (W := WFst W) n (x, 0) (y, 0))
    (l : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) :
    norm (trWord (norm w) l) = norm (trWord w l) :=
  (norm_eq_of_reflTransGen (reflTransGen_map _ _ (reflTransGen_pair l (reflTransGen_norm w)))).symm

/-- **The truncation prism** `H(E, W₁)((x,0),(y,0)) × Δ[1] ⟶ H(E, W₁)((x,0),(y,0))`. -/
noncomputable def truncH (x y : C) :
    hom (WFst W) ((x, 0) : C × Fin 2) (y, 0) ⊗ Δ[1] ⟶ hom (WFst W) ((x, 0) : C × Fin 2) (y, 0) where
  app k := TypeCat.ofHom fun z =>
    (⟨norm (trWord z.1.1 (SSet.stdSimplex.objEquiv z.2)), norm_isReduced _⟩ :
      RWord (WFst W) k.unop.len (x, 0) (y, 0))
  naturality k k' f := by
    ext z
    apply Subtype.ext
    change norm (trWord (norm (z.1.1.restrict f.unop)) (SSet.stdSimplex.objEquiv (Δ[1].map f z.2))) =
      norm (HammockWord.restrict f.unop (norm (trWord z.1.1 (SSet.stdSimplex.objEquiv z.2))))
    refine (norm_trWord_norm _ _).trans (Eq.trans ?_ (norm_restrict_norm f.unop (trWord z.1.1 _)).symm)
    exact congrArg HammockColumnNormalization.Hammock.norm (restrict_trWord f.unop z.1.1 _).symm

lemma objEquiv_ι₀ {X : SSet.{w}} {k : SimplexCategoryᵒᵖ} (z : X.obj k) :
    SSet.stdSimplex.objEquiv ((SSet.ι₀ : X ⟶ X ⊗ Δ[1]).app k z).2 = SimplexCategory.const _ _ 0 := by
  ext j : 3
  rfl

lemma objEquiv_ι₁ {X : SSet.{w}} {k : SimplexCategoryᵒᵖ} (z : X.obj k) :
    SSet.stdSimplex.objEquiv ((SSet.ι₁ : X ⟶ X ⊗ Δ[1]).app k z).2 = SimplexCategory.const _ _ 1 := by
  ext j : 3
  rfl

lemma incl_mTr_rel (i : Fin 2) : WFst W ≤ (WFst W).inverseImage (incl i ⋙ mTr (C := C)) :=
  fun _ _ _ h => h

lemma mapQ_pair_const {a b : VChain (WFst W) n} (i : Fin 2) (w : Path a b) :
    (mapQ mTr mTr_rel).mapPath ((pairQ (SimplexCategory.const _ _ i)).mapPath w) =
      (mapQ (incl i ⋙ mTr) (incl_mTr_rel i)).mapPath w := by
  induction w with
  | nil => rfl
  | cons w e ih =>
    simp only [Prefunctor.mapPath_cons]
    rw [ih]
    match e with
    | .fwd _ => rfl
    | .bwd _ _ => rfl

lemma trWord_const {x y : C} (w : HammockWord (W := WFst W) n (x, 0) (y, 0)) (i : Fin 2) :
    trWord w (SimplexCategory.const _ _ i) = Prefunctor.mapPath (mapQ (incl i ⋙ mTr) (incl_mTr_rel i))
      (a := VChain.const n (x, 0)) (b := VChain.const n (y, 0)) w :=
  mapQ_pair_const i w

/-- **The `0` end**: `H(p) ≫ H(i₀)`. -/
theorem truncH_zero (x y : C) :
    SSet.ι₀ ≫ truncH (W := W) x y = homMap pr pr_rel ((x, 0) : C × Fin 2) (y, 0) ≫
      homMap (incl 0) (incl_rel 0) x y := by
  ext k z
  change (⟨norm (trWord z.1 (SSet.stdSimplex.objEquiv ((SSet.ι₀ : _ ⟶ _ ⊗ Δ[1]).app k z).2)),
    norm_isReduced _⟩ : RWord (WFst W) k.unop.len (x, 0) (y, 0)) = (z.map pr pr_rel).map (incl 0) (incl_rel 0)
  rw [objEquiv_ι₀, trWord_const]
  refine Eq.trans ?_ (RWord.map_map pr pr_rel (incl 0) (incl_rel 0) z)
  refine eq_of_heq (HEq.trans ?_ (rmap_heq incl_zero_mTr.{v, u} (incl_mTr_rel 0) _ z))
  rfl

/-- **The `1` end**: the identity. -/
theorem truncH_one (x y : C) : SSet.ι₁ ≫ truncH (W := W) x y = 𝟙 _ := by
  ext k z
  change (⟨norm (trWord z.1 (SSet.stdSimplex.objEquiv ((SSet.ι₁ : _ ⟶ _ ⊗ Δ[1]).app k z).2)),
    norm_isReduced _⟩ : RWord (WFst W) k.unop.len (x, 0) (y, 0)) = z
  rw [objEquiv_ι₁, trWord_const]
  refine eq_of_heq (HEq.trans ?_ ((rmap_heq incl_one_mTr.{v, u} (incl_mTr_rel 1)
    (fun _ _ _ h => h : WFst W ≤ (WFst W).inverseImage (𝟭 (C × Fin 2))) z).trans
    (heq_of_eq (RWord.map_id z))))
  rfl

/-- `i₀ ⋙ p = 1`, on hammock homs. -/
lemma homMap_incl_pr (x y : C) :
    homMap (incl 0) (incl_rel (W := W) 0) x y ≫ homMap pr pr_rel ((x, 0) : C × Fin 2) (y, 0) = 𝟙 _ := by
  ext k z
  change (z.map (incl 0) (incl_rel 0)).map pr pr_rel = z
  exact (RWord.map_map (incl 0) (incl_rel 0) pr pr_rel z).symm.trans (RWord.map_id z)

/-- **`H(i₀)(x, y) : H(C, W)(x, y) ⟶ H(C × [1], W₁)((x,0), (y,0))` is a weak equivalence**, with
simplicial homotopy inverse `H(p)`. -/
theorem homMap_incl_weak (x y : C) :
    SSetW.IsWeakEquivalence (homMap (incl 0) (incl_rel (W := W) 0) x y) ∧
      SSetW.IsWeakEquivalence (homMap pr (pr_rel (W := W)) ((x, 0) : C × Fin 2) (y, 0)) :=
  StableAdams.SectionedFibrationClassification.simplicial_homotopy_equivalence_weak _ _
    (homMap_incl_pr (W := W) x y ▸ Relation.EqvGen.refl _)
    (StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic.of_homotopy
      { h := truncH (W := W) x y
        h₀ := truncH_zero x y
        h₁ := truncH_one x y
        rel := StableAdams.SectionedFibrationClassification.bot_tensor_ext _ _ })

end StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy
