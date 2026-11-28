module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.HomotopyCartesian
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.ProductHomotopyFiber
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.FiniteProduct
import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyCartesianInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transport of literal `𝒫_p` squares along simplicial weak equivalences

* `PUMap_face`: a commuting square of simplicial maps gives a commuting square of literal `PUMap`s;
* **`isOrdHC_PU_iff_of_weq`**: for two families of strict squares with a shared source (simplicial sets, any finite
  family, the empty family included) and a map between them whose four corner components are weak equivalences
  (`SSetW`), the topological square of literal `PUMap`s of the first is homotopy cartesian iff that of the second is
  (`weq_pbU_map`, `weq_piMap`, `isOrdHomotopyCartesian_iff_of_weq`).
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

universe u

variable (p : ℕ) [Fact p.Prime]

theorem PUMap_face {X Y X' Y' : SSet.{u}} (f : X ⟶ Y) (g : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : a ≫ g = f ≫ b) : (PUMap p g).hom.comp (PUMap p a).hom = (PUMap p b).hom.comp (PUMap p f).hom := by
  rw [← TopCat.hom_comp, ← TopCat.hom_comp, ← PUMap_comp, ← PUMap_comp, h]

variable {k : ℕ} {E B : SSet.{u}} {E' B' : Fin k → SSet.{u}} (q : E ⟶ B)
  (q' : ∀ r, E' r ⟶ B' r) (d : ∀ r, E ⟶ E' r) (c : ∀ r, B ⟶ B' r) (e : ∀ r, d r ≫ q' r = q ≫ c r)
  {E₂ B₂ : SSet.{u}} {E₂' B₂' : Fin k → SSet.{u}} (q₂ : E₂ ⟶ B₂)
  (q₂' : ∀ r, E₂' r ⟶ B₂' r) (d₂ : ∀ r, E₂ ⟶ E₂' r) (c₂ : ∀ r, B₂ ⟶ B₂' r) (e₂ : ∀ r, d₂ r ≫ q₂' r = q₂ ≫ c₂ r)
  (φE : E ⟶ E₂) (φB : B ⟶ B₂) (φE' : ∀ r, E' r ⟶ E₂' r) (φB' : ∀ r, B' r ⟶ B₂' r)
  (hq : φE ≫ q₂ = q ≫ φB) (hq' : ∀ r, φE' r ≫ q₂' r = q' r ≫ φB' r) (hd : ∀ r, φE ≫ d₂ r = d r ≫ φE' r)
  (hc : ∀ r, φB ≫ c₂ r = c r ≫ φB' r)

include hq hq' hd hc in
/-- **Literal `𝒫_p` squares are invariant under simplicial weak maps of square families.** -/
theorem isOrdHC_PU_iff_of_weq (wE : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence φE)
    (wB : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence φB) (wE' : ∀ r, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (φE' r))
    (wB' : ∀ r, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (φB' r)) :
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian (PUMap p q).hom
        (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => (PUMap p (q' r)).hom) (ContinuousMap.pi fun r => (PUMap p (d r)).hom)
        (ContinuousMap.pi fun r => (PUMap p (c r)).hom) (pair_square _ _ (PUMap_hsq p q q' d c e)) ↔
      StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian (PUMap p q₂).hom
        (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => (PUMap p (q₂' r)).hom) (ContinuousMap.pi fun r => (PUMap p (d₂ r)).hom)
        (ContinuousMap.pi fun r => (PUMap p (c₂ r)).hom) (pair_square _ _ (PUMap_hsq p q₂ q₂' d₂ c₂ e₂)) :=
  isOrdHomotopyCartesian_iff_of_weq _ _ (PUMap p φE).hom (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => (PUMap p (φE' r)).hom)
    (PUMap p φB).hom (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => (PUMap p (φB' r)).hom)
    (PUMap_face p q q₂ φE φB hq)
    (ContinuousMap.ext fun z => funext fun r => DFunLike.congr_fun (PUMap_face p (q' r) (q₂' r) (φE' r) (φB' r) (hq' r)) (z r))
    (ContinuousMap.ext fun z => funext fun r => DFunLike.congr_fun (PUMap_face p (d r) (d₂ r) φE (φE' r) (hd r)) z)
    (ContinuousMap.ext fun z => funext fun r => DFunLike.congr_fun (PUMap_face p (c r) (c₂ r) φB (φB' r) (hc r)) z)
    (StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc.weq_pbU_map p φE wE)
    (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.weq_piMap _ fun r => StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc.weq_pbU_map p _ (wE' r))
    (StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc.weq_pbU_map p φB wB)
    (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.weq_piMap _ fun r => StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc.weq_pbU_map p _ (wB' r))

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
