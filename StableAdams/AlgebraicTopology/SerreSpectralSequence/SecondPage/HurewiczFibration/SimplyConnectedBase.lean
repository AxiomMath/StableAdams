module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.HurewiczFibration.BaseHomologyIso
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.HurewiczFibration.PathIndependence
import Mathlib.Tactic.ContinuousFunctionalCalculus
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.Functor

/-!
# Corollaries of the identification of the `E²`-page

Let `p : E → B` be a continuous map with a lifting function `L`, `A` a coefficient module,
`q : ℕ` and `b₀` a base point of the path connected space `B`.  The Serre `E²`-term is the homology
of the base with coefficients in the homology of the fibre,
`E²_{d,q} ≅ H_d(B; H_q(p⁻¹(b₀); A))` (`serreE2Iso`), as soon as the transport on the homology of the
fibres does not depend on the path.  This file packages the situations where that holds and the
resulting dimension count over a field.

## Main definitions and results

* `serreE2IsoOfSimplyConnected`: over a simply connected base, `E²_{d,q} ≅ H_d(B; H_q(F; A))`.
* `homologyCoeffIso`: an isomorphism of coefficient modules `M ≅ M'` over an arbitrary ring induces
  `H_n(Z; M) ≅ H_n(Z; M')`, natural in the simplicial set `Z` (`homologyCoeffIso_naturality`).
* `homologyHomeoIso`: a homeomorphism `X ≃ₜ Y` induces `H_q(Sing X; A) ≅ H_q(Sing Y; A)`.
* `finrank_E2_of_pathIndependentTransport`, `finrank_E2_of_simplyConnected`: over
  a field `K`, if `H_d(B; K)` and `H_q(F; K)` are finite dimensional then so is `E²_{d,q}`, of
  dimension `dim H_d(B; K) * dim H_q(F; K)`.
-/

@[expose] public section

open CategoryTheory
open StableAdams.EtaleHomotopyType.OddSphere.Fibration

noncomputable section

universe u

namespace StableAdams.EtaleHomotopyType.OddSphere.Serre

open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv
local notation "Sing" W:max => TopCat.toSSet.obj (TopCat.of W)
local notation "singMap" g:max => TopCat.toSSet.map (TopCat.ofHom g)

section Coefficients

variable {R : Type u} [Ring R]

/-- **Change of coefficients along an isomorphism.**  An isomorphism `e : M ≅ M'` of `R`-modules
induces an isomorphism of the simplicial homology groups `H_n(Z; M) ≅ H_n(Z; M')` of any simplicial
set `Z`, by functoriality of the simplicial chain complex in the coefficient module. -/
def homologyCoeffIso {M M' : ModuleCat.{u} R} (e : M ≅ M') (Z : SSet.{u}) (n : ℕ) :
    SSet.homology Z M n ≅ SSet.homology Z M' n :=
  HomologicalComplex.homologyMapIso
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).mapIso e).app Z) n

/-- The map `H_n(Z; M) ⟶ H_n(Z; M')` underlying `homologyCoeffIso` is the map induced on
homology by the morphism of chain complexes `C(Z; M) ⟶ C(Z; M')` obtained from `e.hom`. -/
theorem homologyCoeffIso_hom {M M' : ModuleCat.{u} R} (e : M ≅ M') (Z : SSet.{u}) (n : ℕ) :
    (homologyCoeffIso e Z n).hom = HomologicalComplex.homologyMap
      (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map e.hom).app Z) n :=
  rfl

/-- The change of coefficients isomorphism `homologyCoeffIso` is natural in the simplicial set. -/
theorem homologyCoeffIso_naturality {M M' : ModuleCat.{u} R} (e : M ≅ M') {Z Z' : SSet.{u}}
    (f : Z ⟶ Z') (n : ℕ) :
    SSet.homologyMap f M n ≫ (homologyCoeffIso e Z' n).hom =
      (homologyCoeffIso e Z n).hom ≫ SSet.homologyMap f M' n := by
  have h := ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map e.hom).naturality f
  rw [homologyCoeffIso_hom, homologyCoeffIso_hom]
  simp only [SSet.homologyMap, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun φ => HomologicalComplex.homologyMap φ n) h

end Coefficients

section Homeomorph

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y]

/-- A homeomorphism `X ≃ₜ Y` induces an isomorphism on the singular homology
`H_q(Sing X; A) ≅ H_q(Sing Y; A)`. -/
def homologyHomeoIso (e : X ≃ₜ Y) (q : ℕ) :
    SSet.homology (Sing X) A q ≅ SSet.homology (Sing Y) A q :=
  (SSet.homologyFunctor A q).mapIso (TopCat.toSSet.mapIso (TopCat.isoOfHomeo e))

/-- The forward map of `homologyHomeoIso` is the map induced on singular homology by the
homeomorphism. -/
theorem homologyHomeoIso_hom (e : X ≃ₜ Y) (q : ℕ) :
    (homologyHomeoIso A e q).hom = SSet.homologyMap (singMap (e : C(X, Y))) A q :=
  rfl

/-- The backward map of `homologyHomeoIso` is the map induced on singular homology by the inverse
homeomorphism. -/
theorem homologyHomeoIso_inv (e : X ≃ₜ Y) (q : ℕ) :
    (homologyHomeoIso A e q).inv = SSet.homologyMap (singMap (e.symm : C(Y, X))) A q :=
  rfl

end Homeomorph

section SimplyConnected

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {E B : Type u} [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)} (L : LiftingFunction p) (q : ℕ)

/-- **The `E²`-page over a simply connected base.**  If `B` is simply connected, the transport on
the homology of the fibres is path independent, so
`E²_{d,q} ≅ H_d(Sing B; H_q(Sing (p⁻¹(b₀)); A))`. -/
def serreE2IsoOfSimplyConnected [SimplyConnectedSpace B] (b₀ : B) (d : ℕ) :
    E2 A (fil (singMap p)) (fil_mono (singMap p)) d q ≅
      SSet.homology (Sing B) (SSet.homology (Sing (fiber p b₀)) A q) d :=
  serreE2Iso A L q b₀ (pathIndependentTransport_of_simplyConnected A L q) d

end SimplyConnected

section Finrank

variable {K : Type u} [Field K]

/-- **Dimension of the `E²`-term over a field.**  Let `K` be a field, `p : E → B` a continuous map
with a lifting function `L` over a path connected base, with path independent transport on `H_q` of
the fibres.  If `H_q(p⁻¹(b₀); K)` and `H_d(B; K)` are finite dimensional, then so is the `E²`-term
`E²_{d,q}`, and `dim E²_{d,q} = dim H_d(B; K) * dim H_q(p⁻¹(b₀); K)`. -/
theorem finrank_E2_of_pathIndependentTransport {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] {p : C(E, B)} (L : LiftingFunction p) (q : ℕ) [PathConnectedSpace B]
    (b₀ : B) (hpath : PathIndependentTransport (ModuleCat.of K K) L q) (d : ℕ)
    [Module.Finite K (SSet.homology (Sing (fiber p b₀)) (ModuleCat.of K K) q : ModuleCat.{u} K)]
    [Module.Finite K (SSet.homology (Sing B) (ModuleCat.of K K) d : ModuleCat.{u} K)] :
    Module.Finite K
        (E2 (ModuleCat.of K K) (fil (singMap p)) (fil_mono (singMap p)) d q :
          ModuleCat.{u} K) ∧
      Module.finrank K
          (E2 (ModuleCat.of K K) (fil (singMap p)) (fil_mono (singMap p)) d q :
            ModuleCat.{u} K) =
        Module.finrank K (SSet.homology (Sing B) (ModuleCat.of K K) d : ModuleCat.{u} K) *
          Module.finrank K
            (SSet.homology (Sing (fiber p b₀)) (ModuleCat.of K K) q : ModuleCat.{u} K) := by
  obtain ⟨hfin, hrank⟩ :=
    StableAdams.EtaleHomotopyType.OddSphere.CoefficientHomologyFunctor.homology_finite_and_finrank_of_finite (K := K) (Sing B) d
      (SSet.homology (Sing (fiber p b₀)) (ModuleCat.of K K) q)
  let e := (serreE2Iso (ModuleCat.of K K) L q b₀ hpath d).toLinearEquiv
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, hrank]⟩

/-- **Dimension of the `E²`-term over a simply connected base.**  If `B` is simply connected and
`H_q(p⁻¹(b₀); K)`, `H_d(B; K)` are finite dimensional over the field `K`, then `E²_{d,q}` is finite
dimensional of dimension `dim H_d(B; K) * dim H_q(p⁻¹(b₀); K)`. -/
theorem finrank_E2_of_simplyConnected {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {p : C(E, B)} (L : LiftingFunction p) (q : ℕ) [SimplyConnectedSpace B] (b₀ : B) (d : ℕ)
    [Module.Finite K (SSet.homology (Sing (fiber p b₀)) (ModuleCat.of K K) q : ModuleCat.{u} K)]
    [Module.Finite K (SSet.homology (Sing B) (ModuleCat.of K K) d : ModuleCat.{u} K)] :
    Module.Finite K
        (E2 (ModuleCat.of K K) (fil (singMap p)) (fil_mono (singMap p)) d q :
          ModuleCat.{u} K) ∧
      Module.finrank K
          (E2 (ModuleCat.of K K) (fil (singMap p)) (fil_mono (singMap p)) d q :
            ModuleCat.{u} K) =
        Module.finrank K (SSet.homology (Sing B) (ModuleCat.of K K) d : ModuleCat.{u} K) *
          Module.finrank K
            (SSet.homology (Sing (fiber p b₀)) (ModuleCat.of K K) q : ModuleCat.{u} K) :=
  finrank_E2_of_pathIndependentTransport L q b₀
    (pathIndependentTransport_of_simplyConnected (ModuleCat.of K K) L q) d

end Finrank

end StableAdams.EtaleHomotopyType.OddSphere.Serre
