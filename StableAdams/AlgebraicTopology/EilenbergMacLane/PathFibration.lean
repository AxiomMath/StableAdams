module

public import StableAdams.Topology.Homotopy.MappingPathSpace.LoopShift
public import StableAdams.AlgebraicTopology.EilenbergMacLane.MooreSpaceTruncation
import all TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBarRealization
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Eilenberg–Mac Lane path fibration

The statement:

> For `m ≥ 2`, use the actual endpoint path fibration `Ω K(A,m) → P_* K(A,m) → K(A,m)`, with paths
> starting at the basepoint. Its total space is contractible, its fiber has pointed CW type, and
> there is an actual pointed homotopy equivalence `K(A,m-1) ≃ Ω K(A,m)`, using the homogeneous bar
> when `m = 2`.

Conventions. We write `m = n + 2`. `K(A, m)` is the model `HigherEM.KA A n` pointed at
`kPt A n`; `K(A, 1)` is the homogeneous bar model `HomogeneousBar.K A` pointed at
`HomogeneousBar.base A`; so `K(A, m - 1)` is `KLower A n` (`K A` for `n = 0`, `KA A k` for
`n = k + 1`). `P_* X = pathsFrom x₀` (compact-open topology), the endpoint map is
`endpoint x₀ : γ ↦ γ 1`, and `Ω X = Loops x₀` is its actual fiber over `x₀` (which consists exactly
of the based loops). Homotopy groups are Mathlib's cubical `π_ j`, "weak
homotopy equivalence" is the Tau Ceti predicate `ContinuousMap.IsWeakHomotopyEquivalence`,
"pointed CW type" is `Telescope.HasPointedCWType` and "pointed homotopy equivalence" is
`Telescope.BasedHomotopyEquiv` (with the comparison map as forward map).

Main declarations (namespace `StableAdams.ArithmeticFractureSquare.EMPathFibration`):

* generic (imported from `Topology/Homotopy/MappingPathSpace`): `pathsFrom`, `endpoint`,
  `mappingPathHomeomorph`, `isSerreFibration_endpoint`, `contraction`,
  `contractibleSpace_pathsFrom`, `Loops`, `loopBase`, `hasPointedCWType_loops`,
  `loopBoundary`, `bijective_loopBoundary`, `loopShift`;
* `hasPointedCWType_loopK`, `pathConnectedSpace_loopK`, `subsingleton_homotopyGroup_loopK_base`,
  `loopTheta : π_{m-1}(Ω K(A,m)) ≃+ A` (the loop shift followed by `kTheta`);
* `exists_basedHomotopyEquiv_succ` (`m ≥ 3`) and `exists_basedHomotopyEquiv_zero` (`m = 2`);
* `exists_basedHomotopyEquiv_lower`: the uniform comparison `K(A, m-1) → Ω K(A, m)`.

Route. The endpoint map is the mapping-path replacement of the inclusion
of the point (`mappingPathHomeomorph`), hence a Serre fibration; the total space contracts by
`γ ↦ (t ↦ γ((1 - s) t))`, fixing the constant path. The fiber is the based loops; the loop-space
shift (connecting map of the exact sequence, bijective since the total space is contractible) gives
`π_i Ω K ≅ π_{i+1} K` for `i ≥ 1`, and `π_0 Ω K` is trivial because `π_1 K = 0`; so `Ω K(A,m)` is
connected with the single group `A` in degree `m - 1`. Its CW type is the mapping-path/CW
interface (`MappingPathCW.hasPointedCWType_pathFiber`). For `m ≥ 3` the comparison is the
higher Eilenberg–Mac Lane comparison-map theorem (`HigherEM.exists_map_inducing`,
`isWeakHomotopyEquivalence_of_inducing`, `exists_basedHomotopyEquiv_of_isWeakHomotopyEquivalence`)
for the group isomorphism `loopTheta⁻¹`. For `m = 2`, both `Ω K(A,2)` and the homogeneous bar are
aspherical of CW type; the prescribed-group aspherical comparison
`TauCeti.IsAspherical.exists_homotopyEquiv` gives a homotopy equivalence and a basepoint path,
which the HEP of the bar's zero-cell turns into a based map inducing the prescribed
identification; Whitehead (`exists_basedHomotopyEquiv_of_isWeakHomotopyEquivalence_cw`) makes it a
pointed homotopy equivalence.

The contraction is continuous in the ordinary compact-open topology (the convention of
the mapping-path models; the compact-test topology is not needed).
-/

open Set Topology TauCeti StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.PostnikovFibers StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.HigherEM
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.EMPathFibration

set_option linter.unusedSectionVars false

/-! ### The loop space of `K(A, m)` -/

section LoopK

variable (A : Type u) [AddCommGroup A] (n : ℕ)

/-- The base point of `K(A, m)` is well-pointed. -/
theorem isClosedHEP_kPt : IsClosedHEP.{u} ({kPt A n} : Set (KA A n)) :=
  CWCat.isClosedHEP_singleton_univ _

/-- **The fiber `Ω K(A, m)` has pointed CW type.** -/
theorem hasPointedCWType_loopK : HasPointedCWType (Loops (kPt A n)) (loopBase (kPt A n)) :=
  hasPointedCWType_loops (isClosedHEP_kPt A n) (PostnikovTower.hasCWType_of_cwComplex_univ _)

/-- `π_j(Ω K(A, m)) = 0` at the constant loop for `j ≠ m - 1` (`j = 0` included). -/
theorem subsingleton_homotopyGroup_loopK_base (j : ℕ) (hj : j ≠ n + 1) :
    Subsingleton (π_ j (Loops (kPt A n)) (loopBase (kPt A n))) :=
  subsingleton_homotopyGroup_loops_of _ j (subsingleton_homotopyGroup_KA A n _ (by omega))

/-- **`Ω K(A, m)` is path connected.** -/
theorem pathConnectedSpace_loopK : PathConnectedSpace (Loops (kPt A n)) :=
  pathConnectedSpace_of_subsingleton_pi0 _ (subsingleton_homotopyGroup_loopK_base A n 0 (by omega))

/-- **`π_{m-1}(Ω K(A, m)) ≃+ A`**: the loop-space shift `π_{m-1} Ω K ≅ π_m K` followed by `Θ`. -/
def loopTheta : Additive (π_ (n + 1) (Loops (kPt A n)) (loopBase (kPt A n))) ≃+ A :=
  (MulEquiv.toAdditive (loopShift (kPt A n) n)).trans (kTheta A n)

theorem loopTheta_apply (c : π_ (n + 1) (Loops (kPt A n)) (loopBase (kPt A n))) :
    loopTheta A n (Additive.ofMul c) = kTheta A n (Additive.ofMul (loopShift (kPt A n) n c)) :=
  rfl

end LoopK

/-! ### `m ≥ 3`: the higher comparison -/

section Succ

variable (A : Type u) [AddCommGroup A] (k : ℕ)

/-- **`K(A, m - 1) ≃ Ω K(A, m)` for `m = k + 3 ≥ 3`.** The based map `F : K(A, k + 2) → Ω K(A, k + 3)`
inducing `loopTheta⁻¹ ∘ Θ` on `π_{k+2}` is a weak homotopy equivalence and the forward map of a
pointed homotopy equivalence. -/
theorem exists_basedHomotopyEquiv_succ :
    ∃ (F : C(KA A k, Loops (kPt A (k + 1)))) (hF : F (kPt A k) = loopBase (kPt A (k + 1))),
      (∀ y : Additive (π_ (k + 2) (KA A k) (kPt A k)),
        loopTheta A (k + 1) (Additive.ofMul (HomotopyGroup.map F hF y.toMul)) = kTheta A k y) ∧
      F.IsWeakHomotopyEquivalence ∧
      ∃ e : BasedHomotopyEquiv (KA A k) (Loops (kPt A (k + 1))) (kPt A k)
        (loopBase (kPt A (k + 1))), e.toFun = F := by
  let a : A →+ Additive (π_ (k + 2) (Loops (kPt A (k + 1))) (loopBase (kPt A (k + 1)))) :=
    (loopTheta A (k + 1)).symm.toAddMonoidHom
  have hgt : ∀ i, k + 2 < i →
      Subsingleton (π_ i (Loops (kPt A (k + 1))) (loopBase (kPt A (k + 1)))) :=
    fun i hi => subsingleton_homotopyGroup_loopK_base A (k + 1) i (by omega)
  have hlt : ∀ i, i < k + 2 →
      Subsingleton (π_ i (Loops (kPt A (k + 1))) (loopBase (kPt A (k + 1)))) :=
    fun i hi => subsingleton_homotopyGroup_loopK_base A (k + 1) i (by omega)
  obtain ⟨F, hF, -, hFa⟩ := exists_map_inducing (m := k) hgt a
  have hw := isWeakHomotopyEquivalence_of_inducing hlt hgt a (loopTheta A (k + 1)).symm.bijective
    F hF hFa
  refine ⟨F, hF, fun y => ?_, hw,
    exists_basedHomotopyEquiv_of_isWeakHomotopyEquivalence F hF hw (hasPointedCWType_loopK A _)⟩
  rw [hFa y]
  exact (loopTheta A (k + 1)).apply_symm_apply _

end Succ

/-! ### `m = 2`: the homogeneous bar -/

section Zero

open StableAdams.ArithmeticFractureSquare.HomogeneousBar

variable (A : Type u) [AddCommGroup A]

/-- `π_1(Ω K(A, 2)) ≃* A` (multiplicatively): the loop shift followed by `Θ`. -/
def loopPsi : π_ 1 (Loops (kPt A 0)) (loopBase (kPt A 0)) ≃* Multiplicative A :=
  (loopShift (kPt A 0) 0).trans (AddEquiv.toMultiplicativeRight (kTheta A 0))

theorem toAdd_loopPsi (c : π_ 1 (Loops (kPt A 0)) (loopBase (kPt A 0))) :
    (loopPsi A c).toAdd = loopTheta A 0 (Additive.ofMul c) := rfl

/-- **The prescribed identification** `π_1(K(A, 1)) ≃* π_1(Ω K(A, 2))` of fundamental groups: the
bar identification `piOneK` followed by `loopPsi⁻¹`. -/
def zeroPhi : FundamentalGroup (K A) (base A) ≃*
    FundamentalGroup (Loops (kPt A 0)) (loopBase (kPt A 0)) :=
  HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans
    ((piOneK A).trans ((loopPsi A).symm.trans HomotopyGroup.pi1MulEquivFundamentalGroup))

theorem isAspherical_loopK_zero : IsAspherical (Loops (kPt A 0)) (loopBase (kPt A 0)) :=
  ⟨pathConnectedSpace_loopK A 0,
    fun j => subsingleton_homotopyGroup_loopK_base A 0 (j + 2) (by omega)⟩

theorem cwType_loopK (n : ℕ) : CWType (Loops (kPt A n)) := by
  obtain ⟨B, _, _, _, b₀, ⟨E⟩⟩ := hasPointedCWType_loopK A n
  let EH : ContinuousMap.HomotopyEquiv (Loops (kPt A n)) B :=
    { toFun := E.toFun, invFun := E.invFun, left_inv := ⟨E.left.toHomotopy⟩,
      right_inv := ⟨E.right.toHomotopy⟩ }
  exact EH.cwType

/-- **The based aspherical comparison** `K(A, 1) → Ω K(A, 2)`: a based map homotopic to a homotopy
equivalence and inducing exactly `zeroPhi` on fundamental groups. -/
theorem exists_based_zero :
    ∃ (F : C(K A, Loops (kPt A 0))) (hF : F (base A) = loopBase (kPt A 0)),
      (∃ e : ContinuousMap.HomotopyEquiv (K A) (Loops (kPt A 0)), e.toFun.Homotopic F) ∧
      ∀ a, FundamentalGroup.mapOfEq F hF a = zeroPhi A a := by
  have := cwType_loopK A 0
  obtain ⟨e, γ, hγ⟩ := IsAspherical.exists_homotopyEquiv (PostnikovTower.isAspherical_K A)
    (isAspherical_loopK_zero A) (zeroPhi A)
  have hHEP := (CWCat.isClosedHEP_singleton_univ (base A)).2
  let H : C(({base A} : Set (K A)) × I, Loops (kPt A 0)) := ⟨fun p => γ p.2, by fun_prop⟩
  have hH : ∀ a, H (a, 0) = e.toFun (NDR.incl ({base A} : Set (K A)) a) := by
    rintro ⟨a, ha⟩
    rw [mem_singleton_iff] at ha
    subst ha
    exact γ.source
  obtain ⟨G, hG0, hGc⟩ := hHEP (Loops (kPt A 0)) e.toFun H hH
  let e' : C(K A, Loops (kPt A 0)) := ⟨fun b => G (b, 1), by fun_prop⟩
  have hc : ∀ t, G (base A, t) = γ t := fun t => hGc ⟨base A, mem_singleton _⟩ t
  have he' : e' (base A) = loopBase (kPt A 0) := (hc 1).trans γ.target
  let Hm : e.toFun.Homotopy e' :=
    { toFun := fun p => G (p.2, p.1)
      continuous_toFun := by fun_prop
      map_zero_left := hG0
      map_one_left := fun _ => rfl }
  refine ⟨e', he', ⟨e, ⟨Hm⟩⟩, fun a => ?_⟩
  rw [PostnikovTower.mapOfEq_eq_of_homotopy Hm he' γ (fun t => (hc t).symm), hγ]

/-- **`K(A, 1) ≃ Ω K(A, 2)` through the homogeneous bar.** The based map `F : K A → Ω K(A, 2)`
with `loopTheta ∘ F_* = piOneK` on `π_1` is a weak homotopy equivalence and the forward map of a
pointed homotopy equivalence. -/
theorem exists_basedHomotopyEquiv_zero :
    ∃ (F : C(K A, Loops (kPt A 0))) (hF : F (base A) = loopBase (kPt A 0)),
      (∀ y : π_ 1 (K A) (base A),
        loopTheta A 0 (Additive.ofMul (HomotopyGroup.map F hF y)) = (piOneK A y).toAdd) ∧
      F.IsWeakHomotopyEquivalence ∧
      ∃ e : BasedHomotopyEquiv (K A) (Loops (kPt A 0)) (base A) (loopBase (kPt A 0)),
        e.toFun = F := by
  obtain ⟨F, hF, ⟨e, he⟩, hφ⟩ := exists_based_zero A
  obtain ⟨e', rfl⟩ := StableAdams.ArithmeticFractureSquare.CWHEP.exists_homotopyEquiv_of_homotopic e F he
  have hw : e'.toFun.IsWeakHomotopyEquivalence := e'.isWeakHomotopyEquivalence
  refine ⟨e'.toFun, hF, fun y => ?_, hw,
    exists_basedHomotopyEquiv_of_isWeakHomotopyEquivalence_cw e'.toFun hF hw
      (hasPointedCWType_loopK A 0)⟩
  have h1 : HomotopyGroup.pi1EquivFundamentalGroup (HomotopyGroup.map e'.toFun hF y) =
      HomotopyGroup.pi1EquivFundamentalGroup ((loopPsi A).symm (piOneK A y)) := by
    rw [HomotopyGroup.pi1EquivFundamentalGroup_map, hφ]
    change HomotopyGroup.pi1MulEquivFundamentalGroup ((loopPsi A).symm (piOneK A
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
        (HomotopyGroup.pi1EquivFundamentalGroup y)))) = _
    have h : HomotopyGroup.pi1MulEquivFundamentalGroup.symm
        (HomotopyGroup.pi1EquivFundamentalGroup y) = y :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.symm_apply_apply y
    rw [h]
    rfl
  rw [HomotopyGroup.pi1EquivFundamentalGroup.injective h1, ← toAdd_loopPsi,
    MulEquiv.apply_symm_apply]

end Zero

/-! ### The uniform comparison `K(A, m - 1) ≃ Ω K(A, m)` -/

section Lower

variable (A : Type u) [AddCommGroup A]

/-- **`K(A, m - 1)`** for `m = n + 2`: the homogeneous bar `K A` for `m = 2`, and the model
`KA A k = K(A, k + 2)` for `m = k + 3`. -/
def KLower : ℕ → TopCat.{u}
  | 0 => HomogeneousBar.K A
  | k + 1 => KA A k

/-- The base point of `K(A, m - 1)`. -/
def kLowerPt : (n : ℕ) → KLower A n
  | 0 => HomogeneousBar.base A
  | k + 1 => kPt A k

/-- The identification `Θ : π_{m-1} K(A, m - 1) ≃+ A`: `piOneK` for `m = 2` and `kTheta` for
`m ≥ 3`. -/
def kLowerTheta : (n : ℕ) → Additive (π_ (n + 1) (KLower A n) (kLowerPt A n)) ≃+ A
  | 0 => AddEquiv.toMultiplicativeRight.symm (HomogeneousBar.piOneK A)
  | k + 1 => kTheta A k

/-- **The actual pointed homotopy equivalence `K(A, m - 1) ≃ Ω K(A, m)`**, `m = n + 2 ≥ 2`: a
based map `F : K(A, m - 1) → Ω K(A, m)` compatible with the identifications of both `π_{m-1}`
with `A` (`loopTheta ∘ F_* = Θ`), which is a weak homotopy equivalence and the forward map of a
based homotopy equivalence. -/
theorem exists_basedHomotopyEquiv_lower (n : ℕ) :
    ∃ (F : C(KLower A n, Loops (kPt A n))) (hF : F (kLowerPt A n) = loopBase (kPt A n)),
      (∀ y : Additive (π_ (n + 1) (KLower A n) (kLowerPt A n)),
        loopTheta A n (Additive.ofMul (HomotopyGroup.map F hF y.toMul)) = kLowerTheta A n y) ∧
      F.IsWeakHomotopyEquivalence ∧
      ∃ e : BasedHomotopyEquiv (KLower A n) (Loops (kPt A n)) (kLowerPt A n)
        (loopBase (kPt A n)), e.toFun = F := by
  cases n with
  | zero =>
    obtain ⟨F, hF, hFa, hw, he⟩ := exists_basedHomotopyEquiv_zero A
    exact ⟨F, hF, fun y => hFa y.toMul, hw, he⟩
  | succ k => exact exists_basedHomotopyEquiv_succ A k

end Lower

end StableAdams.ArithmeticFractureSquare.EMPathFibration
