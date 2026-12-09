module

public import StableAdams.AlgebraicTopology.Postnikov.TowerStage
public import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBarRealization
import all Mathlib.Basic.Real.Basic
import all TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.CWComplex.HomotopyType.Attachment
public import StableAdams.Topology.CWComplex.HomotopyType.Pointed
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite Postnikov towers: the degree-one stage `B π₁`

Let `W` be a pointed, path-connected, Hausdorff CW complex whose base point `w₀` is a zero-cell, let
`A` be an abelian group and `θ : π₁(W, w₀) ≃* A` (multiplicatively).  With
`Q₁ = T₂ W^{2}` and `v₁ : W → Q₁` (`StableAdams.ArithmeticFractureSquare.PostnikovSkeleton`):

* `Q₁` and the homogeneous-bar model `K A = L_o(B_• A)` are aspherical spaces of CW type;
* the prescribed isomorphism `φ : π₁ Q₁ ≃* π₁ (K A)` is the inverse of the actual map induced by
  `v₁`, followed by `θ` and the bar identification `piOneK` (`phi`);
* the Tau Ceti aspherical comparison `TauCeti.IsAspherical.exists_homotopyEquiv`
  gives a homotopy equivalence
  `e : Q₁ ≃ K A` and a path `γ : e q₀ ⇝ base` realizing `φ` after basepoint change;
* extending `γ` to a homotopy of `e` by the HEP of the zero-cell `{q₀}` gives a strictly based map
  `e'` homotopic to `e`, which induces exactly `φ` (`exists_based_e`);
* `u₁ = e' ∘ v₁ : W → K A` is the degree-one stage (`stageOne`).
-/

open Set Topology TauCeti CategoryTheory StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PostnikovSkeleton StableAdams.ArithmeticFractureSquare.NDR
  StableAdams.ArithmeticFractureSquare.HomogeneousBar
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.PostnikovTower

set_option linter.unusedSectionVars false

/-! ### Basepoint change along a free homotopy -/

section Transport

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `H : f ≃ g` and `γ` is the trace of `H` at `x`, then the map induced by `g` is the map
induced by `f` followed by basepoint change along `γ`. -/
theorem mapOfEq_eq_of_homotopy {f g : C(X, Y)} (H : f.Homotopy g) {x : X} {y : Y}
    (hg : g x = y) (γ : Path (f x) y) (hγ : ∀ t, γ t = H (t, x))
    (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq g hg a =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map f x a) := by
  subst hg
  have h : γ = H.evalAt x := Path.ext (funext hγ)
  subst h
  rw [FundamentalGroup.mapOfEq_rfl,
    ContinuousMap.Homotopy.fundamentalGroupMulEquivOfPath_evalAt_map]

end Transport

/-! ### The degree-one stage -/

section DegreeOne

variable {W : Type u} [TopologicalSpace W] [T2Space W] [Topology.CWComplex (univ : Set W)]
  [PathConnectedSpace W] {w₀ : W}
  (hw₀ : ∃ j : Topology.RelCWComplex.cell (univ : Set W) 0, Topology.RelCWComplex.map 0 j 0 = w₀)
  (A : Type u) [AddCommGroup A] (θ : π_ 1 W w₀ ≃* Multiplicative A)

/-- `Q₁ = T₂ W^{2}`. -/
abbrev Q₁ : TopCat.{u} := Q 1 w₀ (TowerStage.mem_S hw₀ 1)

/-- `v₁ : W → Q₁`. -/
abbrev v₁ : C(W, Q₁ hw₀) := v 1 w₀ (TowerStage.mem_S hw₀ 1)

theorem bijective_mapOfEq_v₁ :
    Function.Bijective (FundamentalGroup.mapOfEq (v₁ hw₀) (rfl : v₁ hw₀ w₀ = v₁ hw₀ w₀)) :=
  (HomotopyGroup.bijective_map_iff_bijective_mapOfEq _ _).1
    ((bijective_homotopyGroupMap_congr _ _).1
      (bijective_homotopyGroupMap_v 1 w₀ (TowerStage.mem_S hw₀ 1) le_rfl))

/-- The isomorphism `π₁ W ≃* π₁ Q₁` induced by `v₁`. -/
def v₁MulEquiv : FundamentalGroup W w₀ ≃* FundamentalGroup (Q₁ hw₀) (v₁ hw₀ w₀) :=
  MulEquiv.ofBijective (FundamentalGroup.mapOfEq (v₁ hw₀) rfl) (bijective_mapOfEq_v₁ hw₀)

/-- **The prescribed isomorphism** `φ : π₁ Q₁ ≃* π₁ (K A)`: the inverse of the map induced by
`v₁`, then `θ`, then the inverse of the bar identification `piOneK`. -/
def phi : FundamentalGroup (Q₁ hw₀) (v₁ hw₀ w₀) ≃* FundamentalGroup (K A) (base A) :=
  (v₁MulEquiv hw₀).symm.trans
    ((HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans θ).trans
      ((piOneK A).symm.trans HomotopyGroup.pi1MulEquivFundamentalGroup))

theorem isAspherical_Q₁ : IsAspherical (Q₁ hw₀) (v₁ hw₀ w₀) :=
  ⟨pathConnectedSpace_Q 1 w₀ (TowerStage.mem_S hw₀ 1),
    fun _ => subsingleton_homotopyGroup_Q 1 w₀ (TowerStage.mem_S hw₀ 1) _ (by omega)⟩

theorem isAspherical_K : IsAspherical (K A) (base A) :=
  ⟨inferInstance, fun _ => inferInstance⟩

theorem cwType_Q₁ : CWType (Q₁ hw₀) :=
  letI := qCW 1 w₀ (TowerStage.mem_S hw₀ 1)
  inferInstance

/-- The aspherical comparison: a homotopy equivalence `e : Q₁ ≃ K A` realizing `φ` after
basepoint change along a path `γ`. -/
theorem exists_e :
    ∃ (e : ContinuousMap.HomotopyEquiv (Q₁ hw₀) (K A)) (γ : Path (e.toFun (v₁ hw₀ w₀)) (base A)),
      ∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.map e.toFun (v₁ hw₀ w₀) a) = phi hw₀ A θ a :=
  haveI := cwType_Q₁ hw₀
  IsAspherical.exists_homotopyEquiv (isAspherical_Q₁ hw₀) (isAspherical_K A) (phi hw₀ A θ)

/-- **The strictly based comparison.** Extending the basepoint path to a homotopy by the HEP of
the zero-cell gives a based map `e' : Q₁ → K A`, homotopic to a homotopy equivalence, inducing
exactly the prescribed `φ`. -/
theorem exists_based_e :
    ∃ (e' : C(Q₁ hw₀, K A)) (he' : e' (v₁ hw₀ w₀) = base A),
      (∃ e : ContinuousMap.HomotopyEquiv (Q₁ hw₀) (K A), e.toFun.Homotopic e') ∧
      ∀ a, FundamentalGroup.mapOfEq e' he' a = phi hw₀ A θ a := by
  obtain ⟨e, γ, hγ⟩ := exists_e hw₀ A θ
  have hHEP := (TowerStage.isClosedHEP_q₀ (m := 0) hw₀).2
  let H : C(({v₁ hw₀ w₀} : Set (Q₁ hw₀)) × I, K A) := ⟨fun p => γ p.2, by fun_prop⟩
  have hH : ∀ a, H (a, 0) = e.toFun (NDR.incl ({v₁ hw₀ w₀} : Set (Q₁ hw₀)) a) := by
    rintro ⟨a, ha⟩
    rw [mem_singleton_iff] at ha
    subst ha
    exact γ.source
  obtain ⟨G, hG0, hGc⟩ := hHEP (K A) e.toFun H hH
  let e' : C(Q₁ hw₀, K A) := ⟨fun b => G (b, 1), by fun_prop⟩
  have hc : ∀ t, G (v₁ hw₀ w₀, t) = γ t := fun t =>
    hGc ⟨v₁ hw₀ w₀, mem_singleton _⟩ t
  have he' : e' (v₁ hw₀ w₀) = base A := (hc 1).trans γ.target
  let Hm : e.toFun.Homotopy e' :=
    { toFun := fun p => G (p.2, p.1)
      continuous_toFun := by fun_prop
      map_zero_left := hG0
      map_one_left := fun _ => rfl }
  refine ⟨e', he', ⟨e, ⟨Hm⟩⟩, fun a => ?_⟩
  rw [mapOfEq_eq_of_homotopy Hm he' γ (fun t => (hc t).symm), hγ]

/-- The based comparison `e'`. -/
def e' : C(Q₁ hw₀, K A) := (exists_based_e hw₀ A θ).choose

theorem e'_base : e' hw₀ A θ (v₁ hw₀ w₀) = base A := (exists_based_e hw₀ A θ).choose_spec.choose

theorem e'_homotopic :
    ∃ e : ContinuousMap.HomotopyEquiv (Q₁ hw₀) (K A), e.toFun.Homotopic (e' hw₀ A θ) :=
  (exists_based_e hw₀ A θ).choose_spec.choose_spec.1

/-- The unit `u₁ = e' ∘ v₁ : W → K A`. -/
def unitOne : C(W, K A) := (e' hw₀ A θ).comp (v₁ hw₀)

theorem unitOne_base : unitOne hw₀ A θ w₀ = base A := e'_base hw₀ A θ

theorem isClosedHEP_base_K : IsClosedHEP.{u} ({base A} : Set (K A)) :=
  CWCat.isClosedHEP_singleton_univ _

/-- **The degree-one stage** `P₁ = K A = L_o(B_• A)` with unit `u₁ = e' ∘ v₁`. -/
def stageOne : TowerStage W w₀ 1 where
  P := K A
  base := base A
  unit := unitOne hw₀ A θ
  unit_base := unitOne_base hw₀ A θ
  pathConnected := inferInstance
  wellPointed := isClosedHEP_base_K A
  cwType := PointedCWHomotopyType.hasPointedCWType_of_hasCWType (isClosedHEP_base_K A)
    (hasCWType_of_cwComplex_univ _)
  bijective i hi := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · have : Subsingleton (π_ 0 W w₀) := HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
      have : Subsingleton (π_ 0 (K A) (base A)) :=
        HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
      exact Function.bijective_of_subsingleton' _
    · obtain ⟨e, he⟩ := e'_homotopic hw₀ A θ
      have he' := bijective_homotopyGroupMap_of_homotopic e he (e'_base hw₀ A θ) 1
      exact (bijective_homotopyGroupMap_of_comp rfl rfl (e'_base hw₀ A θ) _ he').1
        ((bijective_homotopyGroupMap_congr _ _).1
          (bijective_homotopyGroupMap_v 1 w₀ (TowerStage.mem_S hw₀ 1) le_rfl))
  vanish q i hi := by
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
    exact subsingleton_homotopyGroup_of_pathConnected (subsingleton_piK A n) q

theorem stageOne_P : (stageOne hw₀ A θ).P = K A := rfl

theorem stageOne_base : (stageOne hw₀ A θ).base = base A := rfl

end DegreeOne

end StableAdams.ArithmeticFractureSquare.PostnikovTower
