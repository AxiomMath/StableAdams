module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.ZeroSpaceComponents
public import StableAdams.AlgebraicTopology.Hurewicz.Whitehead.SimplyConnected
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Spectrum
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import StableAdams.AlgebraicTopology.KTheory.BU.UnitaryStabilization
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyFiber.WeakEquivalenceOfAcyclic
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.FundamentalGroup
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.PathFibrationCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual unit is stable as soon as the homotopy fibres of `|∇(unitΓ)₁|` are acyclic

* `bijective_at_of_path`: bijectivity on `π_n` transports along paths (natural basepoint change);
* **`weak_of_fibre_acyclic`** (simplicial form, universe `0`): a map `g : K ⟶ L` of simplicial sets with path-connected
  realizations which is bijective on `π₁` at one point, and whose realized homotopy fibres are integrally acyclic,
  is a weak equivalence;
* **`sUnitSpec_stable_of_fibre_acyclic`**: for the literal `sUnitSpec = ∇(unitΓ)`, the only remaining hypothesis is
  the integral acyclicity of the homotopy fibres of `|∇(unitΓ)₁|`. Connectivity of both levels is
  `pathConnectedSpace_nablaLevel`, and bijectivity on `π₁` is `pi1_unit_bijective`.
-/

noncomputable section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.SerreSingularTransport

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.FibreAcyclic

open StableAdams.ConnectiveComplexKTheory.HZ.Whitehead

/-- **Bijectivity on `π_n` transports along paths.** -/
theorem bijective_at_of_path {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x₀ x : X}
    (δ : Path x₀ x) (n : ℕ)
    (h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x₀ = f x₀))) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x = f x)) := by
  have key : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x = f x) =
      basepointChange ((δ.map f.continuous).cast rfl rfl) n ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x₀ = f x₀) ∘ (basepointChange δ n).symm := by
    funext d
    simp only [Function.comp_apply]
    rw [basepointChange_map' f rfl rfl δ n, Equiv.apply_symm_apply]
  rw [key]
  exact (basepointChange _ n).bijective.comp (h.comp (basepointChange δ n).symm.bijective)

lemma hgMap_eq_sffc {N X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) {x : X} {y : Y}
    (hg : g x = y) : StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.hgMap (N := N) g hg = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg :=
  funext fun a => Quotient.inductionOn a fun _ => rfl

/-- **A map of simplicial sets with acyclic homotopy fibres and bijective `π₁` is a weak equivalence.** -/
theorem weak_of_fibre_acyclic {K L : SSet.{0}} (g : K ⟶ L) [PathConnectedSpace (SSet.toTop.obj K)]
    [PathConnectedSpace (SSet.toTop.obj L)] (k₀ : SSet.toTop.obj K) {y₀ : SSet.toTop.obj L}
    (hy : (SSet.toTop.map g).hom k₀ = y₀)
    (h1 : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) (SSet.toTop.map g).hom hy))
    (hF : ∀ x : SSet.toTop.obj K, ∀ m, 0 < m →
      Subsingleton (singH ℤ (fiberTop (endP (SSet.toTop.map g).hom) ((SSet.toTop.map g).hom x)) m)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence g := by
  subst hy
  set F := (SSet.toTop.map g).hom
  have h1all : ∀ x, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) F (rfl : F x = F x)) := fun x =>
    bijective_at_of_path F (PathConnectedSpace.somePath k₀ x) 1 h1
  have hSK := (pathConnectedSpace_iff_zerothHomotopy.1 (inferInstance : PathConnectedSpace (SSet.toTop.obj K))).2
  have hSL := (pathConnectedSpace_iff_zerothHomotopy.1 (inferInstance : PathConnectedSpace (SSet.toTop.obj L))).2
  refine ⟨⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨.mk k₀, Subsingleton.elim _ _⟩⟩, fun n x => ?_⟩
  rw [← StableAdams.ConnectiveComplexKTheory.KGeom.sffc_map_eq]
  exact bijective_homotopyGroupMap_of_fibre_acyclic F h1all hF (n + 1) x

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.FibreAcyclic

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion FibreAcyclic StableAdams.ConnectiveComplexKTheory.HZ.Whitehead

/-- **The actual unit is a stable weak equivalence if the homotopy fibres of `|∇(unitΓ)₁|` are integrally
acyclic.** -/
theorem sUnitSpec_stable_of_fibre_acyclic
    (hF : ∀ x : SSet.toTop.obj (PtSSet.toSSet.obj (kuGeom.E 1)), ∀ m, 0 < m →
      Subsingleton (singH ℤ (fiberTop (endP (rl sUnitSpec 1)) (rl sUnitSpec 1 x)) m)) :
    Spectrum.IsStableWeakEquivalence sUnitSpec := by
  have i1 : PathConnectedSpace (SSet.toTop.obj (PtSSet.toSSet.obj (kuGeom.E 1))) :=
    GammaConnectivity.pathConnectedSpace_nablaLevel KGeom 0
  have i2 : PathConnectedSpace (SSet.toTop.obj (PtSSet.toSSet.obj (sku.E 1))) :=
    GammaConnectivity.pathConnectedSpace_nablaLevel sGamma 0
  have h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) (rl sUnitSpec 1) (rl_pt sUnitSpec 1)) := by
    have h0 := pi1_unit_bijective
    change Function.Bijective (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.hgMap (rl sUnitSpec 1) (rl_pt sUnitSpec 1)) at h0
    rwa [hgMap_eq_sffc] at h0
  exact sUnitSpec_stable_iff_one.2
    (@weak_of_fibre_acyclic _ _ (PtSSet.toSSet.map (sUnitSpec.f 1)) i1 i2 (kuGeom.rb 1) _ (rl_pt sUnitSpec 1) h hF)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
