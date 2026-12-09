module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.ArithmeticLocalization
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.UnitHomologyEquivalence
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `𝒫_p` unit is a `ℤ_(p)`-homology isomorphism on good inputs

For `K` in the domain `HasGoodFib` of the `𝒫_p` theorems and `ϑ_K = (varthetaNat p).app K`:

* **`isIso_homology_RP_vartheta`**: `H_n(ϑ_K; ℤ_(p))` is an isomorphism (`isIso_homology_thetaPU` and
  the weak unit `K ⟶ Sing |K|`);
* `flat_RP` (`ℤ_(p)` is flat over `ℤ`), **`bAbs_naturality`** (the flat comparison
  `R ⊗ H_n(−; ℤ) ≅ H_n(−; R)`, `bAbs`, is natural);
* `lTensor_bijective_congr`: bijectivity of `− ⊗ φ` transfers along an additive equivalence of the
  left factor.
-/

open CategoryTheory Limits Opposite Simplicial TensorProduct StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP
 StableAdams.ArithmeticFractureSquare.IntegralCoeff StableAdams.ArithmeticFractureSquare.SerreLocal

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (p : ℕ) [Fact p.Prime]

instance flat_RP : Module.Flat ℤ (RP.{0} p) := by
  have h0 := IsLocalization.flat (LocalizationCalculus.R (ArithmeticFracture.SP p)) (ArithmeticFracture.SP p)
  have e : (Algebra.toModule : Module ℤ (LocalizationCalculus.R (ArithmeticFracture.SP p))) =
      AddCommGroup.toIntModule _ := Subsingleton.elim _ _
  have : Module.Flat ℤ (LocalizationCalculus.R (ArithmeticFracture.SP p)) := by
    rw [← e]
    exact h0
  exact Module.Flat.of_linearEquiv (ULift.moduleEquiv (R := ℤ))

/-- **`H_n(ϑ_K; ℤ_(p))` is an isomorphism** on the domain of the `𝒫_p` theorems. -/
theorem isIso_homology_RP_vartheta (K : SSet.{0}) (hK : HasGoodFib K) (n : ℕ) :
    IsIso (SSet.homologyMap ((varthetaNat p).app K) (ModuleCat.of (RP.{0} p) (RP.{0} p)) n) := by
  obtain ⟨⟨x⟩, hsc, hH⟩ := hK
  have h1 := isIso_homology_thetaPU p K x hH n
  have hu := (quasiIsoAt_iff_isIso_homologyMap _ n).1
    ((StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence (sSetTopAdj.unit.app K)
      (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit K) (RP.{0} p)).quasiIsoAt n)
  change IsIso (SSet.homologyMap (sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (thetaPU p K)) _ n)
  rw [SSet.homologyMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hu h1

variable (R : Type) [CommRing R]

/-- **The flat comparison is natural.** -/
theorem bAbs_naturality {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    (tensR R).map (SSet.homologyMap f Zu n) ≫ bAbs R Y n = bAbs R X n ≫ SSet.homologyMap f (ModuleCat.of R R) n := by
  have : ∀ J : Type, HasColimitsOfShape (Discrete J) (ModuleCat.{0} ℤ) := fun _ => inferInstance
  unfold bAbs
  change (tensR R).map (HomologicalComplex.homologyMap (SSet.chainComplexMap f Zu) n) ≫ _ =
    _ ≫ HomologicalComplex.homologyMap (SSet.chainComplexMap f (ModuleCat.of R R)) n
  rw [bMap_naturality_assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp]
  congr 2
  exact absIso_naturality _ _ f

section Conv

/-- **Bijectivity of `− ⊗ φ` transfers along an additive equivalence of the left factor**, for any `ℤ`-module
structures (all `ℤ`-module structures agree). -/
theorem lTensor_bijective_congr {A B : Type} [AddCommGroup A] [AddCommGroup B] {hA : Module ℤ A} {hB : Module ℤ B}
    {M N : ModuleCat.{0} ℤ} (e : A ≃+ B) (φ : M →ₗ[ℤ] N)
    (h : Function.Bijective (@LinearMap.lTensor ℤ _ A M N _ _ _ hA _ _ φ)) :
    Function.Bijective (@LinearMap.lTensor ℤ _ B M N _ _ _ hB _ _ φ) := by
  obtain rfl : hA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain rfl : hB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  let e' := AddEquiv.toIntLinearEquiv (modM := AddCommGroup.toIntModule A) (modM₂ := AddCommGroup.toIntModule B) e
  have hc : ⇑(φ.lTensor B) = ⇑(TensorProduct.congr e' (LinearEquiv.refl ℤ N)) ∘ ⇑(φ.lTensor A) ∘
      ⇑(TensorProduct.congr e' (LinearEquiv.refl ℤ M)).symm := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b m => simp
    | add x y hx hy => simp only [map_add, Function.comp_apply] at hx hy ⊢; rw [hx, hy]
  rw [hc]
  exact (LinearEquiv.bijective _).comp (h.comp (LinearEquiv.bijective _))

end Conv

end StableAdams.AlgebraicPermutativeCategories.RankLocal
