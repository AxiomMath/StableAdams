module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.RingTheory.Localization.Int.PositiveSubmonoid
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Functor
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Unit
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IsoTransfer
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rational completion and rational homology equivalences

The statement:

> If `f : X → Y` is a rational homology equivalence of pointed connected spaces, the induced map
> on Bousfield–Kan `ℚ`-completions is a weak equivalence. On a simply connected CW space of
> finite type, Bousfield–Kan `ℚ`-completion agrees naturally with rational localization. Thus a
> rational homology equivalence from a connected normalizer Borel space to a simply connected
> general-linear Borel space induces the rational comparison needed by the arithmetic square,
> without assuming that the normalizer space is nilpotent.

Models (instantiated at `R = ℚ`).
* Bousfield–Kan `ℚ`-completion: the affine totalization model
  (`StableAdams.ArithmeticFractureSquare.Totalization`), `ℚ_∞ X = Tot (C^•_{A_R} X)` with `R = ULift.{u} ℚ` on
  `SSet.{u}` (`ratCompletionFunctor`, exactly as `completionFunctor p` uses `ULift (ZMod p)`);
  spaces through `TopCat.toSSet` (= `Sing`). The unit is `totLift` of the coaugmentation.
* rational homology equivalence: `SSet.homologyMap f (ModuleCat.of R R) n` an isomorphism for
  every `n` (Mathlib singular homology for spaces, which is definitionally that of `Sing`).
* rational localization: `X_ℚ = L_S X`, `S = LocalizationCalculus.Spositive`, unit
  `SphereDegree.eta` (with `S⁻¹ℤ ≃ ℚ` by `equivRat`).
* weak equivalence of simplicial sets: `StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence`.
* simply connected CW space of finite type: `X : PtSp.{u}`, `SimplyConnectedSpace`, `T2Space`,
  `Topology.CWComplex (Set.univ)`, finitely many cells in each dimension.

Proved here.
* Clause 1 (`rat_completion_map_isWeakEquivalence`): for every pointed map of simplicial sets
  with rational homology isomorphisms, all affine levels and the completion map are weak
  equivalences. No connectedness or nilpotence is used.
* `eta_isRatHomologyEquiv`: the localization unit `X → X_ℚ` is a rational homology equivalence.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKRational

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization

/-! ### The Bousfield–Kan `ℚ`-completion (affine totalization model at `R = ℚ`) -/

/-- `ℚ` in universe `u`, so that the affine monad acts on `SSet.{u}`. -/
abbrev Qu : Type u := ULift.{u} ℚ

/-- The affine resolution monad `A_ℚ` acting degreewise on `SSet.{u}`. -/
abbrev AQ : Monad SSet.{u} := simplicialMonad Qu.{u}

/-- **Bousfield–Kan `ℚ`-completion** `ℚ_∞ X = Tot (C^•_{A_ℚ} X)`. -/
def ratCompletion (X : SSet.{u}) : SSet.{u} := Tot.obj (resolution AQ.{u} X)

/-- The `ℚ`-completion as a functor. -/
def ratCompletionFunctor : SSet.{u} ⥤ SSet.{u} := resolutionFunctor AQ.{u} ⋙ Tot

lemma ratCompletionFunctor_obj (X : SSet.{u}) : ratCompletionFunctor.obj X = ratCompletion X :=
  rfl

/-- The unit `X ⟶ ℚ_∞ X`, induced by the coaugmentation of the resolution. -/
def ratCompletionUnit (X : SSet.{u}) : X ⟶ ratCompletion X :=
  totLift (augmentedResolution AQ.{u} X).hom

/-- Naturality of the unit. -/
theorem ratCompletionUnit_naturality {X Y : SSet.{u}} (φ : X ⟶ Y) :
    φ ≫ ratCompletionUnit Y = ratCompletionUnit X ≫ ratCompletionFunctor.map φ := by
  refine (comp_totLift φ _).trans (Eq.trans ?_ (totLift_comp _ (resolutionMap AQ.{u} φ)).symm)
  congr 1
  refine NatTrans.ext (funext fun n => ?_)
  change 𝟙 _ ≫ φ ≫ coaug AQ.{u} Y n = 𝟙 _ ≫ coaug AQ.{u} X n ≫ pwMap _ (n.len + 1) φ
  rw [Category.id_comp, Category.id_comp]
  exact (wordMap_natural AQ.{u} X φ (Fin.elim0 : Fin 0 → Fin (n.len + 1))
    (monotone_elim0 _)).symm

/-- The unit as a natural transformation `𝟭 ⟶ ℚ_∞`. -/
def ratCompletionUnitNatTrans : 𝟭 SSet.{u} ⟶ ratCompletionFunctor where
  app := ratCompletionUnit
  naturality _ _ φ := ratCompletionUnit_naturality φ

/-- `ULift ℚ` as a module over itself: the rational coefficients. -/
abbrev QMod : ModuleCat.{u} Qu.{u} := ModuleCat.of Qu.{u} Qu.{u}

/-- A map of simplicial sets is a **rational homology equivalence**. -/
def IsRatHomologyEquiv {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ n : ℕ, IsIso (SSet.homologyMap f QMod.{u} n)

/-! ### Clause 1: rational homology equivalences -/

/-- **Clause 1 (simplicial sets).** For a pointed rational homology equivalence `f`, every affine
level `A_ℚ^{n+1} f` is a weak equivalence of Kan complexes and `ℚ_∞ f` is a weak equivalence. -/
theorem rat_completion_map_isWeakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) (x₀ : X _⦋0⦌)
    (hH : IsRatHomologyEquiv f) :
    (∀ n : ℕ, KanComplex (pw AQ.{u} (n + 1) X) ∧ KanComplex (pw AQ.{u} (n + 1) Y) ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (pwMap AQ.{u} (n + 1) f)) ∧
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (ratCompletionFunctor.map f) :=
  ⟨BKModP.isWeakEquivalence_pwMap_succ_of_homology Qu.{u} f x₀ hH,
    BKModP.tot_resolutionMap_isWeakEquivalence_of_homology Qu.{u} f x₀ hH⟩

/-! ### Rational coefficients for the localization unit -/

/-- The ring isomorphism `ULift ℚ ≃+* ULift (S⁻¹ℤ)` for `S` the positive integers. -/
def ratRingEquiv :
    Qu.{u} ≃+* ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive) :=
  ULift.ringEquiv.trans
    ((LocalizationCalculus.equivRat.toRingEquiv.symm).trans ULift.ringEquiv.symm)

/-- `ULift (S⁻¹ℤ)` for `S` the positive integers. -/
abbrev RS : Type u := ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive)

/-- The coefficient functor: restriction of scalars along `ratRingEquiv`. -/
abbrev ratCoeffFunctor :
    ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive)) ⥤
      ModuleCat.{u} Qu.{u} :=
  ModuleCat.restrictScalars ratRingEquiv.{u}.toRingHom

/-- It sends the coefficient ring to `ULift ℚ`. -/
def ratCoeffIso :
    ratCoeffFunctor.obj (ModuleCat.of _
      (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive))) ≅ QMod.{u} :=
  LinearEquiv.toModuleIso
    (({ toFun := fun (x : RS) => ratRingEquiv.{u}.symm x
        invFun := fun x => (ratRingEquiv.{u} x : RS)
        map_add' := fun (x y : RS) => map_add ratRingEquiv.{u}.symm x y
        map_smul' := fun r (x : RS) => by
          change ratRingEquiv.{u}.symm (ratRingEquiv.{u} r * x) = r * ratRingEquiv.{u}.symm x
          rw [map_mul, RingEquiv.symm_apply_apply]
        left_inv := fun (x : RS) => ratRingEquiv.{u}.apply_symm_apply x
        right_inv := fun x => ratRingEquiv.{u}.symm_apply_apply x } :
      (ratCoeffFunctor.obj (ModuleCat.of _
        (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive))) : ModuleCat Qu.{u})
        ≃ₗ[Qu.{u}] Qu.{u}))

instance (T : Type u) : PreservesColimitsOfShape (Discrete T) ratCoeffFunctor.{u} := by
  have : ratCoeffFunctor.{u}.IsEquivalence := inferInstance
  infer_instance

/-- **The localization unit is a rational homology equivalence** (from `StrictLocalization.strict_localization_unit_properties` and `equivRat`). -/
theorem eta_isRatHomologyEquiv (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hX : NDR.IsClosedHEP.{u} ({X.base} : Set X.carrier))
    (hXc : Telescope.HasPointedCWType X.carrier X.base) :
    IsRatHomologyEquiv (TopCat.toSSet.map
      (TopCat.ofHom (eta.{u} LocalizationCalculus.Spositive X))) := by
  intro n
  obtain ⟨-, -, -, h4, -⟩ :=
    StrictLocalization.strict_localization_unit_properties.{u} LocalizationCalculus.Spositive X
      hX hXc
  exact StrictLocalization.isIso_homologyMap_coeff ratCoeffFunctor.{u} ratCoeffIso.{u} _ n (h4 n)

/-! ### Clause 2: the comparison with rational localization -/

/-- The rational localization `X_ℚ = L_S X`, `S` the positive integers, as a space. -/
abbrev XQ (X : PtSp.{u}) : TopCat.{u} := TopCat.of (LS.{u} LocalizationCalculus.Spositive X)

/-- The localization unit `X → X_ℚ` as a map of spaces. -/
abbrev etaTop (X : PtSp.{u}) : TopCat.of X.carrier ⟶ XQ X :=
  TopCat.ofHom (eta.{u} LocalizationCalculus.Spositive X)

/-- `L_S` on a pointed map, as a map of spaces. -/
abbrev lsTop {X Y : PtSp.{u}} (f : PtHom X Y) : XQ X ⟶ XQ Y :=
  TopCat.ofHom (lsMap.{u} LocalizationCalculus.Spositive f)

end StableAdams.ArithmeticFractureSquare.BKRational
