module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.LoopClass
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.PathConjugation
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.HomotopyInvariance
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# κ at an arbitrary point with an arbitrary topological closing path

For a base path `γ` in `|X₁|` from the realized vertex `y` to an arbitrary point `x`, the positive
time loop at `x` with any closing path is homotopic to the conjugate `(W⁻¹ ⬝ λ_y) ⬝ W` of the
positive loop at `y` along `W = vertex ∘ γ`, with the inverse traversal first. The ordered trace of
its image under the same κ is the original derived generator, by the archived conjugation theorem.
No basepoint is replaced and no orientation is changed.
Source only; not elaborated. Provenance: fracture-adams κ r956.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial Topology
open WalkingParallelPair WalkingParallelPairHom
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SuspensionSpectrumHomEquiv StableAdams.MappingTorusLoopClass
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

section Torus

open ClosedMappingTorus

variable {X : Type*} [TopologicalSpace X] (f : C(X, X))

/-- The positive time loop at `y`, conjugated along the vertex image of `γ`, inverse first. -/
def conjLoop {y x : X} (γ : Path y x) (cy : Path (f y) y) : Path (vertex f x) (vertex f x) :=
  ((γ.map (vertex f).continuous).symm.trans (loop f y cy)).trans (γ.map (vertex f).continuous)

/-- The collapse sends the conjugated loop to the positive interval loop. -/
theorem collapse_conjLoop {y x : X} (γ : Path y x) (cy : Path (f y) y) :
    Path.Homotopic ((conjLoop f γ cy).map (collapse f).continuous) positiveLoop := by
  have hW : (γ.map (vertex f).continuous).map (collapse f).continuous =
      Path.refl (intervalQuot 0) := Path.ext (funext fun _ => rfl)
  rw [conjLoop, Path.map_trans, Path.map_trans, ← Path.map_symm, hW]
  exact ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _)).trans
    (collapse_loop f y cy)

variable [SimplyConnectedSpace X]

/-- At `x`, the conjugated loop and the positive loop with any closing path are one class. -/
theorem conjLoop_class {y x : X} (γ : Path y x) (cy : Path (f y) y) (c : Path (f x) x) :
    (FundamentalGroup.fromPath ⟦conjLoop f γ cy⟧ : FundamentalGroup (Torus f) (vertex f x)) =
      FundamentalGroup.fromPath ⟦loop f x c⟧ :=
  (collapseFundamentalGroupEquiv f x).injective (by
    have h : collapseFundamentalGroupEquiv f x (FundamentalGroup.fromPath ⟦conjLoop f γ cy⟧) =
        FundamentalGroup.fromPath ⟦positiveLoop⟧ := End.ext (Quotient.sound (collapse_conjLoop f γ cy))
    exact h.trans (collapseFundamentalGroupEquiv_loop f x c).symm)

theorem conjLoop_homotopic {y x : X} (γ : Path y x) (cy : Path (f y) y) (c : Path (f x) x) :
    Path.Homotopic (loop f x c) (conjLoop f γ cy) := by
  have h : (⟦loop f x c⟧ : Path.Homotopic.Quotient (vertex f x) (vertex f x)) =
      ⟦conjLoop f γ cy⟧ := congrArg End.asHom (conjLoop_class f γ cy c).symm
  exact Quotient.exact h

end Torus

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.SegalSphereSpectrum
open RankOneFractureZero DerivedKappa ClosedMappingTorus SegalInterval SequentialTrace

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "f₀" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "ψ" => GammaSpace.nablaMap f₀
local notation "Xp" => parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable.{1}) (𝟙 R₀) ψ
local notation "D₀" => StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj Xp
local notation "X1" => X₁ p E eP eS eE e₁ e₃
local notation "a₀" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
local notation "κ" => kappa p E eP eS eE e₁ e₃

variable (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃) ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)

local notation "zy" => RealizationPiZero.vertex (K := X1) y
local notation "Λy" => RankOneFractureMappingTorus.loop p E eP eS eE e₁ e₃ y cy
local notation "g₀" => segalDerivedClosingGenerator p E eP eS e₁ eE e₃ y cy

/-- The positive literal loop at `y` is a closed-torus loop with its realized closing path. -/
theorem literal_loop_eq_closed :
    ∃ cz : Path (a₀ zy) zy, Λy = ClosedMappingTorus.loop a₀ zy cz :=
  ⟨_, rfl⟩

variable (x : SSet.toTop.obj (X₁ p E eP eS eE e₁ e₃))
  (γ : Path (RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) y) x)

local notation "W" => γ.map (vertex a₀).continuous

/-- The trace of the conjugated positive loop under κ is the original derived generator. -/
theorem kappa_conjLoop_stableTrace (cz : Path (a₀ zy) zy)
    (hcz : Λy = ClosedMappingTorus.loop a₀ zy cz) :
    stableTrace D₀ ((conjLoop a₀ γ cz).map (κ).continuous) = g₀ := by
  have hmap : (conjLoop a₀ γ cz).map (κ).continuous =
      (((W).map (κ).continuous).symm.trans ((Λy).map (κ).continuous)).trans ((W).map (κ).continuous) := by
    rw [conjLoop, Path.map_trans, Path.map_trans, ← Path.map_symm, hcz]
  exact ((congrArg (fun γ' => stableTrace D₀ γ') hmap).trans
    (PathConjugationSquare.stableTrace_conjugation D₀ ((W).map (κ).continuous)
      ((Λy).map (κ).continuous))).trans
    (kappa_stableTrace_loop_eq_generator p E eP eS eE e₁ e₃ y cy)

section Winding

variable [hSC : SimplyConnectedSpace (SSet.toTop.obj (X₁ p E eP eS eE e₁ e₃))]
include hSC cy γ

/-- At any point `x` and for any topological closing path `c`, the trace of the positive time loop
under the same κ is the original derived generator. -/
theorem kappa_closing_stableTrace_at (c : Path (a₀ x) x) :
    stableTrace D₀ ((ClosedMappingTorus.loop a₀ x c).map (κ).continuous) = g₀ := by
  obtain ⟨cz, hcz⟩ := literal_loop_eq_closed p E eP eS eE e₁ e₃ y cy
  exact (StableTracePathHomotopy.stableTrace_homotopic D₀
    ((conjLoop_homotopic a₀ γ cz c).map κ)).trans
      (kappa_conjLoop_stableTrace p E eP eS eE e₁ e₃ y cy x γ cz hcz)

end Winding

open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.PointNerve

variable
  (v : 𝟙_ SSet.{1} ⟶ etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (hαG : AlphaWeak p _ goodFactors_DGL) (hpq : p ≠ q)
  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))
  (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))

local notation "r₀" => segalOriginalRank p E eP eS eE e₁ e₃

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
  hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT y cy γ

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
