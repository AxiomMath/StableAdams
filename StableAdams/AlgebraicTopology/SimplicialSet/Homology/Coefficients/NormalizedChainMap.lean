module

public import StableAdams.Algebra.Homology.ModuleCat.ProjectiveTensor
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Coefficients of normalized chains

For a simplicial set `X` and `R`-modules `M`, `N`:

* `nCoef X h : N(X; M) ⟶ N(X; N)`, the chain map induced by a coefficient map `h : M ⟶ N`
  on Mathlib's normalized chains (`ι_nCoef_f`), compatible with composition (`nCoef_comp`), additive
  (`nCoef_add`, `nCoef_smul`) and commuting with the maps induced by simplicial maps
  (`nCoef_comp_map`);
* `tensorIso X M : N(X; R) ⊗ M ≅ N(X; M)`, the chain isomorphism `ι_x(r) ⊗ m ↦ ι_x(r • m)`,
  natural in simplicial maps (`tensorIso_naturality`) and in coefficient maps
  (`tensorIso_coef`).
-/

open CategoryTheory Limits Simplicial TensorProduct

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS

open StableAdams.ArithmeticFractureSquare.ProjectiveTensor

variable {R : Type u} [CommRing R] (X : SSet.{u})

/-! ### Coefficient change -/

section Coef

variable {M N P : ModuleCat.{u} R}

/-- Degree `n` of the coefficient change. -/
def nCoefF (h : M ⟶ N) (n : ℕ) :
    (X.normalizedChainComplex M).X n ⟶ (X.normalizedChainComplex N).X n :=
  (X.isColimitCofanNormalizedChainComplex M n).desc
    (Cofan.mk _ fun x => h ≫ X.ιNormalizedChainComplex x.1)

lemma ι_nCoefF (h : M ⟶ N) {n : ℕ} (x : X _⦋n⦌) :
    X.ιNormalizedChainComplex x ≫ nCoefF X h n = h ≫ X.ιNormalizedChainComplex x := by
  by_cases hx : x ∈ X.nonDegenerate n
  · exact (X.isColimitCofanNormalizedChainComplex M n).fac _ ⟨⟨x, hx⟩⟩
  · have hd : x ∈ X.degenerate n := by
      by_contra hc
      exact hx hc
    rw [X.ιNormalizedChainComplex_eq_zero x hd, X.ιNormalizedChainComplex_eq_zero x hd,
      zero_comp, comp_zero]

/-- **The coefficient change** `N(X; M) ⟶ N(X; N)`. -/
def nCoef (h : M ⟶ N) : X.normalizedChainComplex M ⟶ X.normalizedChainComplex N where
  f n := nCoefF X h n
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    apply SSet.normalizedChainComplex_hom_ext
    intro x _
    rw [← Category.assoc, ι_nCoefF, Category.assoc, SSet.ιNormalizedChainComplex_d,
      ← Category.assoc, SSet.ιNormalizedChainComplex_d, Preadditive.comp_sum,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ι_nCoefF]

@[reassoc (attr := simp)]
lemma ι_nCoef_f (h : M ⟶ N) {n : ℕ} (x : X _⦋n⦌) :
    X.ιNormalizedChainComplex x ≫ (nCoef X h).f n = h ≫ X.ιNormalizedChainComplex x :=
  ι_nCoefF X h x

lemma nCoef_comp (h : M ⟶ N) (h' : N ⟶ P) : nCoef X (h ≫ h') = nCoef X h ≫ nCoef X h' := by
  ext n : 1
  apply SSet.normalizedChainComplex_hom_ext
  intro x _
  simp

lemma nCoef_add (h h' : M ⟶ N) : nCoef X (h + h') = nCoef X h + nCoef X h' := by
  ext n : 1
  apply SSet.normalizedChainComplex_hom_ext
  intro x _
  simp [Preadditive.comp_add, Preadditive.add_comp]

lemma nCoef_smul (r : R) (h : M ⟶ N) : nCoef X (r • h) = r • nCoef X h := by
  ext n : 1
  apply SSet.normalizedChainComplex_hom_ext
  intro x _
  simp [Linear.comp_smul, Linear.smul_comp]

lemma nCoef_comp_map {Y : SSet.{u}} (g : X ⟶ Y) (h : M ⟶ N) :
    nCoef X h ≫ SSet.normalizedChainComplexMap g N =
      SSet.normalizedChainComplexMap g M ≫ nCoef Y h := by
  ext n : 1
  apply SSet.normalizedChainComplex_hom_ext
  intro x _
  simp

end Coef

/-! ### `N(X; R) ⊗ M ≅ N(X; M)` -/

section Tensor

variable (M : ModuleCat.{u} R)

/-- `N(X; R)`. -/
abbrev NR (R : Type u) [CommRing R] (X : SSet.{u}) : ChainComplex (ModuleCat.{u} R) ℕ :=
  X.normalizedChainComplex (ModuleCat.of R R)

/-- The coefficient map `R ⟶ M`, `r ↦ r • m`. -/
abbrev spanHom (m : M) : ModuleCat.of R R ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)

lemma spanHom_add (m m' : M) : spanHom M (m + m') = spanHom M m + spanHom M m' := by
  ext1
  refine LinearMap.ext fun s => ?_
  change s • (m + m') = s • m + s • m'
  rw [smul_add]

lemma spanHom_smul (r : R) (m : M) : spanHom M (r • m) = r • spanHom M m := by
  ext1
  refine LinearMap.ext fun s => ?_
  change s • (r • m) = r • (s • m)
  rw [smul_comm]

/-- The forward map `N_n(X; R) ⊗ M ⟶ N_n(X; M)`, `c ⊗ m ↦ (r ↦ r • m)_* c`. -/
def tensorFwd (n : ℕ) : (NR R X).X n ⊗[R] M →ₗ[R] (X.normalizedChainComplex M).X n :=
  TensorProduct.lift (LinearMap.mk₂ R (fun c m => (nCoefF X (spanHom M m) n).hom c)
    (fun c c' m => map_add _ c c') (fun r c m => map_smul _ r c)
    (fun c m m' => by
      rw [spanHom_add]
      change ((nCoef X (spanHom M m + spanHom M m')).f n).hom c = _
      rw [nCoef_add]; rfl)
    (fun r c m => by
      rw [spanHom_smul]
      change ((nCoef X (r • spanHom M m)).f n).hom c = _
      rw [nCoef_smul]; rfl))

lemma tensorFwd_tmul (n : ℕ) (c : (NR R X).X n) (m : M) :
    tensorFwd X M n (c ⊗ₜ m) = ((nCoef X (spanHom M m)).f n).hom c := rfl

/-- The backward map `N_n(X; M) ⟶ N_n(X; R) ⊗ M`, `ι_x(m) ↦ ι_x(1) ⊗ m`. -/
def tensorBwdF (n : ℕ) : (X.normalizedChainComplex M).X n ⟶ ModuleCat.of R ((NR R X).X n ⊗[R] M) :=
  (X.isColimitCofanNormalizedChainComplex M n).desc (Cofan.mk _ fun x =>
    ModuleCat.ofHom (TensorProduct.mk R ((NR R X).X n) M
      ((X.ιNormalizedChainComplex (R := ModuleCat.of R R) x.1).hom 1)))

lemma ι_tensorBwdF {n : ℕ} (x : X _⦋n⦌) (m : M) :
    (tensorBwdF X M n).hom ((X.ιNormalizedChainComplex (R := M) x).hom m) =
      (X.ιNormalizedChainComplex (R := ModuleCat.of R R) x).hom 1 ⊗ₜ m := by
  by_cases hx : x ∈ X.nonDegenerate n
  · have := (X.isColimitCofanNormalizedChainComplex M n).fac (Cofan.mk _ fun x =>
      ModuleCat.ofHom (TensorProduct.mk R ((NR R X).X n) M
        ((X.ιNormalizedChainComplex (R := ModuleCat.of R R) x.1).hom 1))) ⟨⟨x, hx⟩⟩
    exact congrArg (fun φ => φ.hom m) this
  · have hd : x ∈ X.degenerate n := by
      by_contra hc
      exact hx hc
    rw [X.ιNormalizedChainComplex_eq_zero x hd, X.ιNormalizedChainComplex_eq_zero x hd]
    simp

lemma ι_apply_eq_smul {n : ℕ} (x : X _⦋n⦌) (r : R) :
    (X.ιNormalizedChainComplex (R := ModuleCat.of R R) x).hom r =
      r • (X.ιNormalizedChainComplex (R := ModuleCat.of R R) x).hom 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

lemma tensorBwd_fwd (n : ℕ) (t : (NR R X).X n ⊗[R] M) :
    (tensorBwdF X M n).hom (tensorFwd X M n t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht]
  | tmul c m =>
    have key : (tensorBwdF X M n).hom ∘ₗ ((nCoef X (spanHom M m)).f n).hom =
        (TensorProduct.mk R ((NR R X).X n) M).flip m := by
      have : (nCoef X (spanHom M m)).f n ≫ tensorBwdF X M n =
          ModuleCat.ofHom ((TensorProduct.mk R ((NR R X).X n) M).flip m) := by
        apply SSet.normalizedChainComplex_hom_ext
        intro x _
        rw [ι_nCoef_f_assoc]
        ext1
        refine LinearMap.ext fun r => ?_
        change (tensorBwdF X M n).hom ((X.ιNormalizedChainComplex (R := M) x).hom (r • m)) =
          (X.ιNormalizedChainComplex (R := ModuleCat.of R R) x).hom r ⊗ₜ m
        rw [ι_tensorBwdF, ι_apply_eq_smul X x r, TensorProduct.smul_tmul]
      exact congrArg ModuleCat.Hom.hom this
    exact LinearMap.congr_fun key c

lemma tensorFwd_bwd (n : ℕ) (y : (X.normalizedChainComplex M).X n) :
    tensorFwd X M n ((tensorBwdF X M n).hom y) = y := by
  have : tensorBwdF X M n ≫ ModuleCat.ofHom (tensorFwd X M n) = 𝟙 _ := by
    apply SSet.normalizedChainComplex_hom_ext
    intro x _
    ext1
    refine LinearMap.ext fun m => ?_
    change tensorFwd X M n ((tensorBwdF X M n).hom
      ((X.ιNormalizedChainComplex (R := M) x).hom m)) = (X.ιNormalizedChainComplex (R := M) x).hom m
    rw [ι_tensorBwdF, tensorFwd_tmul]
    change ((X.ιNormalizedChainComplex (R := ModuleCat.of R R) x ≫
      (nCoef X (spanHom M m)).f n).hom) 1 = _
    rw [ι_nCoef_f]
    change (X.ιNormalizedChainComplex (R := M) x).hom ((1 : R) • m) = _
    rw [one_smul]
  exact congrArg (fun φ => φ.hom y) this

/-- The degreewise linear equivalence. -/
def tensorEquiv (n : ℕ) : (NR R X).X n ⊗[R] M ≃ₗ[R] (X.normalizedChainComplex M).X n :=
  LinearEquiv.ofLinearMap (tensorFwd X M n) (tensorBwdF X M n).hom
    (LinearMap.ext (tensorFwd_bwd X M n)) (LinearMap.ext (tensorBwd_fwd X M n))

lemma tensorFwd_comm (i j : ℕ) (t : (NR R X).X i ⊗[R] M) :
    ((X.normalizedChainComplex M).d i j).hom (tensorFwd X M i t) =
      tensorFwd X M j (((NR R X).d i j).hom.rTensor M t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c m =>
    rw [LinearMap.rTensor_tmul, tensorFwd_tmul, tensorFwd_tmul]
    have h2 := congrArg (fun φ => φ.hom c) ((nCoef X (spanHom M m)).comm i j)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h2

/-- **`N(X; R) ⊗ M ≅ N(X; M)`** as chain complexes. -/
def tensorIso : tensorRight (NR R X) M ≅ X.normalizedChainComplex M :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (tensorEquiv X M n).toModuleIso)
    (fun i j _ => by
      ext1
      refine LinearMap.ext fun t => ?_
      exact tensorFwd_comm X M i j t)

lemma tensorIso_hom_f_apply (n : ℕ) (c : (NR R X).X n) (m : M) :
    ((tensorIso X M).hom.f n).hom (c ⊗ₜ m) = ((nCoef X (spanHom M m)).f n).hom c := rfl

/-- Naturality of `tensorIso` in simplicial maps. -/
lemma tensorIso_naturality {Y : SSet.{u}} (g : X ⟶ Y) :
    tensorRightMap (SSet.normalizedChainComplexMap g (ModuleCat.of R R)) M ≫ (tensorIso Y M).hom =
      (tensorIso X M).hom ≫ SSet.normalizedChainComplexMap g M := by
  ext n : 1
  ext1
  refine TensorProduct.ext' fun c m => ?_
  change ((tensorIso Y M).hom.f n).hom ((((SSet.normalizedChainComplexMap g (ModuleCat.of R R)).f n).hom c) ⊗ₜ m) =
    ((SSet.normalizedChainComplexMap g M).f n).hom (((tensorIso X M).hom.f n).hom (c ⊗ₜ m))
  rw [tensorIso_hom_f_apply, tensorIso_hom_f_apply]
  have := nCoef_comp_map X g (spanHom M m)
  exact (congrArg (fun φ => (φ.f n).hom c) this).symm

/-- `1 ⊗ h` on `C ⊗ M`. -/
def tensorRightCoef (C : ChainComplex (ModuleCat.{u} R) ℕ) {M M' : ModuleCat.{u} R}
    (h : M ⟶ M') : tensorRight C M ⟶ tensorRight C M' where
  f n := ModuleCat.ofHom (h.hom.lTensor (C.X n))
  comm' i j _ := by
    ext1
    refine TensorProduct.ext' fun c m => ?_
    rfl

/-- Naturality of `tensorIso` in coefficient maps. -/
lemma tensorIso_coef {M' : ModuleCat.{u} R} (h : M ⟶ M') :
    tensorRightCoef (NR R X) h ≫ (tensorIso X M').hom = (tensorIso X M).hom ≫ nCoef X h := by
  ext n : 1
  ext1
  refine TensorProduct.ext' fun c m => ?_
  change ((tensorIso X M').hom.f n).hom (c ⊗ₜ h.hom m) =
    ((nCoef X h).f n).hom (((tensorIso X M).hom.f n).hom (c ⊗ₜ m))
  rw [tensorIso_hom_f_apply, tensorIso_hom_f_apply]
  have e : spanHom M' (h.hom m) = spanHom M m ≫ h := by
    ext1
    refine LinearMap.ext fun r => ?_
    change r • h.hom m = h.hom (r • m)
    rw [map_smul]
  rw [e, nCoef_comp]
  rfl

end Tensor

end StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
