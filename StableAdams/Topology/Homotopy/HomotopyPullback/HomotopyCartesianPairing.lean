module

public import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyFiberPairing
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.HomotopyFiberCriterion
public import StableAdams.Topology.Homotopy.HomotopyGroup.Product
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLadderCospan
import StableAdams.Topology.Homotopy.HomotopyPullback.ConnectedBase
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ordinary homotopy cartesian squares from one pairing of fibre maps

For a family of strict squares with a shared source arrow `f : X → Y` and arrows `f' r : X' r → Y' r`, consider the
single strict square
`X --(a r)_r--> ∏_r X' r`, `Y --(b r)_r--> ∏_r Y' r` with vertical maps `f` and `∏_r f' r`.

* `pathFiberHofibHomeo`: the path fibre `{(x, γ) | γ 0 = f x, γ 1 = y}` is the derived fibre of the compact-open
  mapping-path model (`RestrictedEndRoofComparison.hofib`);
* `pathFiberPiHomeo`: the path fibre of a product map is the product of the path fibres;
* **`weq_ordDerivedFibreMap_iff_pair`**: the ordinary derived-fibre map of that square over `y₀` is weak iff the
  pairing `hofibPair` of the fibre maps over `y₀` is;
* **`isOrdHomotopyCartesian_of_pair`**: over a path-connected source base, weakness of the pairing at one base point
  makes the square homotopy cartesian (`RestrictedEndRoofComparison.IsOrdHomotopyCartesian`): connected-base transport
  `weq_fiberMap_of_pathConnected` along the map of Serre fibrations `ordTotalMap`, then the ordinary
  derived-fibre criterion.
-/

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

universe uι u₁ u₂ u₃ u₄

section Homeos

variable {X : Type u₁} {Y : Type u₂} [TopologicalSpace X] [TopologicalSpace Y]

/-- The path fibre is the derived fibre of the compact-open mapping-path model. -/
def pathFiberHofibHomeo (f : C(X, Y)) (y : Y) : pathFiber f y ≃ₜ StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hofib f y where
  toFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  invFun z := ⟨z.1.1, z.1.2, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable {ι : Type uι} {X' : ι → Type u₃} {Y' : ι → Type u₄} [∀ r, TopologicalSpace (X' r)]
  [∀ r, TopologicalSpace (Y' r)]

/-- The pairing of paths `∏_r C(I, Y' r) → C(I, ∏_r Y' r)` is continuous. -/
theorem continuous_pathPi : Continuous (fun c : ∀ r, C(I, Y' r) => ContinuousMap.pi c) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun r =>
    continuous_eval.comp (((continuous_apply r).comp continuous_fst).prodMk continuous_snd))

/-- The path fibre of a product map is the product of the path fibres. -/
def pathFiberPiHomeo (f' : ∀ r, C(X' r, Y' r)) (y : ∀ r, Y' r) :
    pathFiber (StableAdams.ArithmeticFractureSquare.Serre.piMap f') y ≃ₜ ∀ r, pathFiber (f' r) (y r) where
  toFun z r := ⟨(z.1.1 r, (piProj Y' r).comp z.1.2), congrFun z.2.1 r, congrFun z.2.2 r⟩
  invFun c := ⟨(fun r => (c r).1.1, ContinuousMap.pi fun r => (c r).1.2),
    funext fun r => (c r).2.1, funext fun r => (c r).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun r => Continuous.subtype_mk (Continuous.prodMk
    ((continuous_apply r).comp (continuous_fst.comp continuous_subtype_val))
    ((ContinuousMap.continuous_postcomp (piProj Y' r)).comp (continuous_snd.comp continuous_subtype_val))) _
  continuous_invFun := Continuous.subtype_mk (Continuous.prodMk
    (continuous_pi fun r => (continuous_fst.comp continuous_subtype_val).comp (continuous_apply r))
    (continuous_pathPi.comp (continuous_pi fun r =>
      (continuous_snd.comp continuous_subtype_val).comp (continuous_apply r)))) _

end Homeos

section Square

variable {ι : Type uι} {X : Type u₁} {Y : Type u₂} {X' : ι → Type u₃} {Y' : ι → Type u₄}
  [TopologicalSpace X] [TopologicalSpace Y] [∀ r, TopologicalSpace (X' r)] [∀ r, TopologicalSpace (Y' r)]
  {f : C(X, Y)} {f' : ∀ r, C(X' r, Y' r)}
  (a : ∀ r, C(X, X' r)) (b : ∀ r, C(Y, Y' r)) (hsq : ∀ r, (f' r).comp (a r) = (b r).comp f)

include hsq in
theorem pair_square : (StableAdams.ArithmeticFractureSquare.Serre.piMap f').comp (ContinuousMap.pi a) =
    (ContinuousMap.pi b).comp f :=
  ContinuousMap.ext fun x => funext fun r => DFunLike.congr_fun (hsq r) x

/-- **The derived-fibre map of the product square is the pairing of the fibre maps.** -/
theorem weq_ordDerivedFibreMap_iff_pair (y₀ : Y) :
    IsCubicalWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordDerivedFibreMap f (StableAdams.ArithmeticFractureSquare.Serre.piMap f')
        (ContinuousMap.pi a) (ContinuousMap.pi b) (pair_square a b hsq) y₀) ↔
      IsCubicalWeakEquivalence (hofibPair a b hsq (fun r => (rfl : b r y₀ = b r y₀))) := by
  have e : ((pathFiberPiHomeo f' (fun r => b r y₀)).symm.trans
        (pathFiberHofibHomeo (StableAdams.ArithmeticFractureSquare.Serre.piMap f') (ContinuousMap.pi b y₀)) :
        C(∀ r, pathFiber (f' r) (b r y₀), StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hofib (StableAdams.ArithmeticFractureSquare.Serre.piMap f')
          (ContinuousMap.pi b y₀))).comp (hofibPair a b hsq (fun r => (rfl : b r y₀ = b r y₀))) =
      (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordDerivedFibreMap f (StableAdams.ArithmeticFractureSquare.Serre.piMap f') (ContinuousMap.pi a)
        (ContinuousMap.pi b) (pair_square a b hsq) y₀).comp (pathFiberHofibHomeo f y₀ : C(pathFiber f y₀, _)) :=
    ContinuousMap.ext fun _ => rfl
  have h1 := isCubicalWeakEquivalence_homeomorph ((pathFiberPiHomeo f' (fun r => b r y₀)).symm.trans
    (pathFiberHofibHomeo (StableAdams.ArithmeticFractureSquare.Serre.piMap f') (ContinuousMap.pi b y₀)))
  have h2 := isCubicalWeakEquivalence_homeomorph (pathFiberHofibHomeo f y₀)
  constructor
  · intro h
    have h3 := h.comp h2
    rw [← e] at h3
    exact IsCubicalWeakEquivalence.of_comp h1 h3
  · intro h
    have h3 := h1.comp h
    rw [e] at h3
    exact StableAdams.ArithmeticFractureSquare.ModP.Et.isCubicalWeakEquivalence_of_comp_right h2 h3

/-- **One pairing over a path-connected base makes the product square homotopy cartesian.** -/
theorem isOrdHomotopyCartesian_of_pair [PathConnectedSpace Y] (y₀ : Y)
    (h : IsCubicalWeakEquivalence (hofibPair a b hsq (fun r => (rfl : b r y₀ = b r y₀)))) :
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian f (StableAdams.ArithmeticFractureSquare.Serre.piMap f') (ContinuousMap.pi a)
      (ContinuousMap.pi b) (pair_square a b hsq) := by
  set w := pair_square a b hsq
  set T := StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordTotalMap f (StableAdams.ArithmeticFractureSquare.Serre.piMap f') (ContinuousMap.pi a) (ContinuousMap.pi b) w
  have hT := StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hPbFst_comp_ordTotalMap f (StableAdams.ArithmeticFractureSquare.Serre.piMap f') (ContinuousMap.pi a)
    (ContinuousMap.pi b) w
  have key : ∀ y, IsCubicalWeakEquivalence (fiberMap T hT y) ↔
      IsCubicalWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordDerivedFibreMap f (StableAdams.ArithmeticFractureSquare.Serre.piMap f')
        (ContinuousMap.pi a) (ContinuousMap.pi b) w y) := fun y => by
    rw [← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hPbFibreHomeo_comp_fiberMap]
    have h1 := isCubicalWeakEquivalence_homeomorph (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hPbFibreHomeo (StableAdams.ArithmeticFractureSquare.Serre.piMap f')
      (ContinuousMap.pi b) y)
    constructor
    · intro h; exact h1.comp h
    · intro h; exact IsCubicalWeakEquivalence.of_comp h1 h
  have h0 : IsCubicalWeakEquivalence (fiberMap T hT y₀) :=
    (key y₀).2 ((weq_ordDerivedFibreMap_iff_pair a b hsq y₀).2 h)
  have hall := weq_fiberMap_of_pathConnected (isSerreFibration_endpointMap f)
    (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isSerreFibration_hPbFst _ _) T hT y₀ h0
  rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isOrdHomotopyCartesian_iff]
  intro y
  exact (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical _).2 ((key y).1 (hall y))

end Square

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
