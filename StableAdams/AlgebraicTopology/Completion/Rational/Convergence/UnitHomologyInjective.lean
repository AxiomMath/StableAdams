module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.CoaugmentedContraction
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.HomologyDetection
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completion unit is split injective on homology

Let `R` be a commutative ring, `A = A_R` the affine monad on `SSet.{u}`, `Y` any simplicial set and
`Z = resolution A Y` (`Z^n = A^{n+1} Y`). The completion unit `u : Y ⟶ Tot Z` (`totLift` of the
coaugmentation; for `R = ULift ℚ` this is `ratCompletionUnit Y`) followed by the evaluation
`ev₀ : Tot Z ⟶ Z^0 = A Y` is the monad unit `η_Y : Y ⟶ A Y`. On simplicial chains `R[A Y] ⟶ R[Y]`,
`[Σ aᵢ yᵢ] ↦ Σ aᵢ [yᵢ]` (`flatMap`) is a map of simplicial modules with `R[η_Y] ≫ flatMap = 𝟙`.
Hence `H_*(η_Y; R)`, and therefore `H_*(u; R)`, is a split monomorphism in every degree, with no
hypothesis on `Y` (`homologyMap_completionUnit_isSplitMono`, `mono_homologyMap_ratCompletionUnit`).
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree

/-! ### Evaluation of a totalization at `n = 0` -/

section Ev

variable (Z : CosimplicialObject SSet.{u})

lemma totEv0_aux {r r' : SimplexCategory} (z : cyl.obj r ⟶ Z) (g : r' ⟶ r) :
    SSet.yonedaEquiv (SplitAugmentedTot.Core.sec r' ≫ SplitAugmentedTot.zn (cyl.map g ≫ z) 0) =
      (Z.obj ⦋0⦌).map g.op
        (SSet.yonedaEquiv (SplitAugmentedTot.Core.sec r ≫ SplitAugmentedTot.zn z 0)) := by
  rw [SSet.yonedaEquiv_naturality, SplitAugmentedTot.zn_cyl_map,
    SplitAugmentedTot.Core.sec_naturality_assoc]

/-- `ev₀ : Tot Z ⟶ Z^0`: an `r`-simplex `z = (z_n)` goes to `z_0 : Δ[r] ≅ Δ[r] ⊗ Δ[0] ⟶ Z^0`. -/
def totEv0 : Tot.obj Z ⟶ Z.obj ⦋0⦌ where
  app r := TypeCat.ofHom fun z =>
    SSet.yonedaEquiv (SplitAugmentedTot.Core.sec r.unop ≫
      SplitAugmentedTot.zn (z : cyl.obj r.unop ⟶ Z) 0)
  naturality r r' f := by
    ext z
    exact totEv0_aux Z (z : cyl.obj r.unop ⟶ Z) f.unop

/-- `ev₀` after a coaugmentation lift is the degree-zero coaugmentation. -/
theorem totLift_totEv0 {X : SSet.{u}} (ε : (CosimplicialObject.const SSet.{u}).obj X ⟶ Z) :
    totLift ε ≫ totEv0 Z = ε.app ⦋0⦌ := by
  ext r x
  change SSet.yonedaEquiv (SplitAugmentedTot.Core.sec r.unop ≫ fst _ _ ≫
    SSet.yonedaEquiv.symm x ≫ ε.app ⦋0⦌) = (ε.app ⦋0⦌).app r x
  rw [SplitAugmentedTot.Core.sec_fst_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

end Ev

/-! ### The chain-level retraction of `R[η_Y]` -/

section Chains

variable (R : Type u) [CommRing R]

/-- `R[A X] ⟶ R[X]`, `[Σ aᵢ xᵢ] ↦ Σ aᵢ [xᵢ]` (the linear extension of `A X ⊆ R[X]`). -/
def flatLin (X : Type u) : (Affine.A R X →₀ R) →ₗ[R] (X →₀ R) where
  toFun := Affine.flat
  map_add' := Affine.flat_add
  map_smul' c v := by
    induction v using Finsupp.induction_linear with
    | zero => simp [Affine.flat]
    | add v w hv hw => rw [smul_add, Affine.flat_add, hv, hw, Affine.flat_add, smul_add]
    | single a d => rw [Finsupp.smul_single, Affine.flat_single, Affine.flat_single, smul_smul]; rfl

lemma flatLin_apply (X : Type u) (v : Affine.A R X →₀ R) : flatLin R X v = Affine.flat v := rfl

/-- `R[A Y] ⟶ R[Y]`, `[Σ aᵢ yᵢ] ↦ Σ aᵢ [yᵢ]`, a map of simplicial `R`-modules. -/
def flatMap (Y : SSet.{u}) : F R ((simplicialMonad R).obj Y) ⟶ F R Y where
  app n := ModuleCat.ofHom (flatLin R (Y.obj n))
  naturality m n θ := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun v => ?_
    exact (Affine.mapDomain_flat (R := R) (Y.map θ) (v : Affine.A R (Y.obj m) →₀ R)).symm

/-- `R[η_Y] ≫ flatMap = 𝟙`. -/
theorem Fmap_eta_flatMap (Y : SSet.{u}) :
    Fmap R ((simplicialMonad R).η.app Y) ≫ flatMap R Y = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ?_)
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun v => ?_
  exact Affine.flat_mapDomain_unit (R := R) (v : Y.obj n →₀ R)

/-- The retraction on Mathlib's simplicial chain complexes. -/
def flatChain (Y : SSet.{u}) :
    ((simplicialMonad R).obj Y).chainComplex (ModuleCat.of R R) ⟶
      Y.chainComplex (ModuleCat.of R R) :=
  (chainIso R _).inv ≫ (alternatingFaceMapComplex (ModuleCat.{u} R)).map (flatMap R Y) ≫
    (chainIso R Y).hom

theorem chainComplexMap_eta_flatChain (Y : SSet.{u}) :
    SSet.chainComplexMap ((simplicialMonad R).η.app Y) (ModuleCat.of R R) ≫ flatChain R Y =
      𝟙 _ := by
  have h : SSet.chainComplexMap ((simplicialMonad R).η.app Y) (ModuleCat.of R R) =
      (chainIso R Y).inv ≫ (alternatingFaceMapComplex (ModuleCat.{u} R)).map
        (Fmap R ((simplicialMonad R).η.app Y)) ≫ (chainIso R ((simplicialMonad R).obj Y)).hom := by
    rw [Iso.eq_inv_comp]
    exact chainIso_comm R ((simplicialMonad R).η.app Y)
  rw [h, flatChain]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, Fmap_eta_flatMap]
  simp

/-- **`H_*(η_Y; R)` is a split monomorphism** in every degree, for every simplicial set `Y`. -/
theorem homologyMap_eta_flat (Y : SSet.{u}) (n : ℕ) :
    SSet.homologyMap ((simplicialMonad R).η.app Y) (ModuleCat.of R R) n ≫
      HomologicalComplex.homologyMap (flatChain R Y) n = 𝟙 _ := by
  rw [SSet.homologyMap, ← HomologicalComplex.homologyMap_comp, chainComplexMap_eta_flatChain,
    HomologicalComplex.homologyMap_id]

/-- The left inverse of `H_n(u; R)`, `u : Y ⟶ Tot (C^•_{A_R} Y)` the completion unit. -/
def unitHomologyRetraction (Y : SSet.{u}) (n : ℕ) :
    SSet.homology (Tot.obj (resolution (simplicialMonad R) Y)) (ModuleCat.of R R) n ⟶
      SSet.homology Y (ModuleCat.of R R) n :=
  SSet.homologyMap (totEv0 _) (ModuleCat.of R R) n ≫
    HomologicalComplex.homologyMap (flatChain R Y) n

/-- **The completion unit is split injective on `R`-homology**: for every simplicial set `Y`
and every `n`, `H_n(u; R) ≫ H_n(ev₀; R) ≫ H_n(flat) = 𝟙`, where
`u = totLift (augmentedResolution A_R Y).hom : Y ⟶ Tot (C^•_{A_R} Y)`. -/
theorem homologyMap_completionUnit_retraction (Y : SSet.{u}) (n : ℕ) :
    SSet.homologyMap (totLift (augmentedResolution (simplicialMonad R) Y).hom)
        (ModuleCat.of R R) n ≫ unitHomologyRetraction R Y n = 𝟙 _ := by
  have h : (totLift (augmentedResolution (simplicialMonad R) Y).hom : Y ⟶ _) ≫
      totEv0 (resolution (simplicialMonad R) Y) = (simplicialMonad R).η.app Y :=
    (totLift_totEv0 _ _).trans (augmentedResolution_hom_app_zero _ _)
  have h2 := SSet.homologyMap_comp _ _ _ (totLift (augmentedResolution (simplicialMonad R) Y).hom :
    Y ⟶ _) (totEv0 (resolution (simplicialMonad R) Y)) (ModuleCat.of R R) n
  rw [h] at h2
  rw [unitHomologyRetraction]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ HomologicalComplex.homologyMap (flatChain R Y) n) h2.symm).trans
      (homologyMap_eta_flat R Y n))

instance homologyMap_completionUnit_isSplitMono (Y : SSet.{u}) (n : ℕ) :
    IsSplitMono (SSet.homologyMap (totLift (augmentedResolution (simplicialMonad R) Y).hom)
      (ModuleCat.of R R) n) :=
  IsSplitMono.mk' ⟨_, homologyMap_completionUnit_retraction R Y n⟩

end Chains

/-! ### The rational completion unit -/

open StableAdams.ArithmeticFractureSquare.BKRational

instance mono_homologyMap_ratCompletionUnit (Y : SSet.{u}) (n : ℕ) :
    Mono (SSet.homologyMap (ratCompletionUnit Y) QMod.{u} n) :=
  (homologyMap_completionUnit_isSplitMono Qu.{u} Y n).mono

end StableAdams.ArithmeticFractureSquare.BKCompleteness
