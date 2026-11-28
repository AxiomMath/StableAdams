module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.IteratedProductRealization
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
public import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyCartesianPairing
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.ProductHomotopyFiber
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.FiberMapRationalizingLeg
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyCartesianInvariance
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy cartesian squares of `𝒫_p`-images: simplicial versus topological

* `hPbSwap`, **`isOrdHomotopyCartesian_symm`**: an ordinary strict square is homotopy cartesian iff its transpose is
  (the two compact-open homotopy pullbacks are homeomorphic by reversing the path; the comparisons correspond);
* **`isHomotopyCartesian_pU_iff`**: for simplicial sets `E → B`, `E' r → B' r` and a family of strict squares with a
  shared source (maps `d r : E → E' r`, `c r : B → B' r`; any finite index, the empty family included), the
  simplicial square of `𝒫_p`-images
  `Sing 𝒫_p E --(Sing 𝒫_p d_r)_r--> ∏_r Sing 𝒫_p E' r` over `Sing 𝒫_p B --> ∏_r Sing 𝒫_p B' r`
  (iterated products `sprodU`, lifts `sprodLiftU`, maps `sprodMapU`) is homotopy cartesian (`ProperModelDerivedPullback.sSetFact`) iff the
  topological square of the literal `PUMap`s with ordinary products is (`RestrictedEndRoofComparison.IsOrdHomotopyCartesian`). Proof:
  `RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized`, transposition, and invariance under the weak comparison
  `|Sing 𝒫_p -| → 𝒫_p` (singular counit) composed with `weq_realPairU` on the product corners.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
  StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
open scoped unitInterval Topology

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

section Symm

universe u₁ u₂ u₃ u₄

variable {X : Type u₁} {B : Type u₂} {X' : Type u₃} {B' : Type u₄} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace X'] [TopologicalSpace B'] (p : C(X, B)) (q : C(X', B')) (a : C(X, X')) (f : C(B, B'))

/-- Path reversal, continuously. -/
def pathRev : C(C(I, B'), C(I, B')) := ⟨fun γ => γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
  ContinuousMap.continuous_precomp _⟩

/-- The two homotopy pullbacks of a cospan are homeomorphic. -/
def hPbSwap : StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hPb f q ≃ₜ StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hPb q f where
  toFun z := ⟨(z.1.2.1.1, ⟨(z.1.1, pathRev z.1.2.1.2), by
      show z.1.2.1.2 (unitInterval.symm 0) = f z.1.1
      rw [unitInterval.symm_zero]; exact z.2.symm⟩), by
      show q z.1.2.1.1 = z.1.2.1.2 (unitInterval.symm 1)
      rw [unitInterval.symm_one]; exact z.1.2.2.symm⟩
  invFun z := ⟨(z.1.2.1.1, ⟨(z.1.1, pathRev z.1.2.1.2), by
      show z.1.2.1.2 (unitInterval.symm 0) = q z.1.1
      rw [unitInterval.symm_zero]; exact z.2.symm⟩), by
      show f z.1.2.1.1 = z.1.2.1.2 (unitInterval.symm 1)
      rw [unitInterval.symm_one]; exact z.1.2.2.symm⟩
  left_inv z := by
    refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_)))
    ext t; show z.1.2.1.2 (unitInterval.symm (unitInterval.symm t)) = _; rw [unitInterval.symm_symm]
  right_inv z := by
    refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_)))
    ext t; show z.1.2.1.2 (unitInterval.symm (unitInterval.symm t)) = _; rw [unitInterval.symm_symm]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    · refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_) _
      exact pathRev.continuous.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    · refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_) _
      exact pathRev.continuous.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))

/-- **Transposition of ordinary homotopy cartesian squares.** -/
theorem isOrdHomotopyCartesian_symm (w : q.comp a = f.comp p) :
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian p q a f w ↔ StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian a f p q w.symm := by
  have e : (hPbSwap q f : C(StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hPb f q, StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hPb q f)).comp
      (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordComparison p q a f w) = StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordComparison a f p q w.symm := by
    ext x
    · rfl
    · rfl
    · exact congrArg (fun φ : C(X, B') => φ x) w
  unfold StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian
  rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical,
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical, ← e]
  have h1 := isCubicalWeakEquivalence_homeomorph (hPbSwap q f)
  exact ⟨fun h => h1.comp h, fun h => IsCubicalWeakEquivalence.of_comp h1 h⟩

end Symm

section PU

universe u

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (p : ℕ) [Fact p.Prime] {k : ℕ} {E B : SSet.{u}} {E' B' : Fin k → SSet.{u}} (q : E ⟶ B)
  (q' : ∀ r, E' r ⟶ B' r) (d : ∀ r, E ⟶ E' r) (c : ∀ r, B ⟶ B' r) (e : ∀ r, d r ≫ q' r = q ≫ c r)

include e in
/-- The square of `𝒫_p`-images commutes. -/
theorem pU_square_w :
    sprodLiftU (fun r => (pUFunctor p).map (d r)) ≫ sprodMapU (fun r => (pUFunctor p).map (q' r)) =
      (pUFunctor p).map q ≫ sprodLiftU (fun r => (pUFunctor p).map (c r)) := by
  rw [sprodLift_compU, comp_sprodLiftU]
  congr 1
  funext r
  rw [← Functor.map_comp, ← Functor.map_comp, e r]

include e in
theorem PUMap_hsq (r : Fin k) : (PUMap p (q' r)).hom.comp (PUMap p (d r)).hom = (PUMap p (c r)).hom.comp (PUMap p q).hom :=
  PUMap_square p q (q' r) (d r) (c r) (e r).symm

theorem cnat {T T' : TopCat.{u}} (h : T ⟶ T') (z : SSet.toTop.obj (TopCat.toSSet.obj T)) :
    (sSetTopAdj.counit.app T').hom ((SSet.toTop.map (TopCat.toSSet.map h)).hom z) = h.hom ((sSetTopAdj.counit.app T).hom z) :=
  ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality h) z

/-- The weak comparison `|Sing 𝒫_p K| → 𝒫_p K`. -/
abbrev epsPU (K : SSet.{u}) : C(SSet.toTop.obj ((pUFunctor p).obj K), PUp p K) := (sSetTopAdj.counit.app (PUp p K)).hom

/-- The weak comparison on a product corner. -/
abbrev epsPair (K : Fin k → SSet.{u}) : C(SSet.toTop.obj (sprodU fun r => (pUFunctor p).obj (K r)), ∀ r, PUp p (K r)) :=
  (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => epsPU p (K r)).comp (realPairU fun r => (pUFunctor p).obj (K r))

theorem weq_epsPU (K : SSet.{u}) : IsCubicalWeakEquivalence (epsPU p K) :=
  StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit _

theorem weq_epsPair (K : Fin k → SSet.{u}) : IsCubicalWeakEquivalence (epsPair p K) :=
  (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.weq_piMap _ fun r => weq_epsPU p (K r)).comp (weq_realPairU _)

include e in
/-- **The simplicial square of `𝒫_p`-images is homotopy cartesian iff the topological square of literal `PUMap`s is.** -/
theorem isHomotopyCartesian_pU_iff :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact (sprodMapU fun r => (pUFunctor p).map (q' r))
        (sprodLiftU fun r => (pUFunctor p).map (c r)) (sprodLiftU fun r => (pUFunctor p).map (d r))
        ((pUFunctor p).map q) (pU_square_w p q q' d c e) ↔
      StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian (PUMap p q).hom
        (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => (PUMap p (q' r)).hom) (ContinuousMap.pi fun r => (PUMap p (d r)).hom)
        (ContinuousMap.pi fun r => (PUMap p (c r)).hom) (pair_square _ _ (PUMap_hsq p q q' d c e)) := by
  refine (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized _ _ _ _ (pU_square_w p q q' d c e)).trans
    ((isOrdHomotopyCartesian_symm _ _ _ _ _).trans ?_)
  refine isOrdHomotopyCartesian_iff_of_weq _ _ (epsPU p E) (epsPair p E') (epsPU p B) (epsPair p B')
    ?_ ?_ ?_ ?_ (weq_epsPU p E) (weq_epsPair p E') (weq_epsPU p B) (weq_epsPair p B')
  · exact ContinuousMap.ext fun z => (cnat (PUMap p q) z).symm
  · refine ContinuousMap.ext fun z => funext fun r => ?_
    show (PUMap p (q' r)).hom (epsPU p (E' r) ((SSet.toTop.map (projU _ r)).hom z)) =
      epsPU p (B' r) ((SSet.toTop.map (projU _ r)).hom ((SSet.toTop.map (sprodMapU fun r => (pUFunctor p).map (q' r))).hom z))
    rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz_comp_apply, sprodMapU_projU, ← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz_comp_apply]
    exact (cnat (PUMap p (q' r)) _).symm
  · refine ContinuousMap.ext fun z => funext fun r => ?_
    show (PUMap p (d r)).hom (epsPU p E z) =
      epsPU p (E' r) ((SSet.toTop.map (projU _ r)).hom ((SSet.toTop.map (sprodLiftU fun r => (pUFunctor p).map (d r))).hom z))
    rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz_comp_apply, sprodLiftU_projU]
    exact (cnat (PUMap p (d r)) _).symm
  · refine ContinuousMap.ext fun z => funext fun r => ?_
    show (PUMap p (c r)).hom (epsPU p B z) =
      epsPU p (B' r) ((SSet.toTop.map (projU _ r)).hom ((SSet.toTop.map (sprodLiftU fun r => (pUFunctor p).map (c r))).hom z))
    rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz_comp_apply, sprodLiftU_projU]
    exact (cnat (PUMap p (c r)) _).symm

end PU

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
