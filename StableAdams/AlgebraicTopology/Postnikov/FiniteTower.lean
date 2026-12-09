module

public import StableAdams.AlgebraicTopology.Postnikov.DegreeOneStage
import StableAdams.Topology.CWComplex.HomotopyType.AttachmentVertexModel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite Postnikov towers of a pointed CW-type space

Let `Z` be a pointed, path-connected, Hausdorff space of pointed CW type with abelian `π₁(Z, z₀)`.

* `ModelW`: a pointed Hausdorff CW model `(W, w₀)` with a based homotopy equivalence
  `φ : (Z, z₀) → (W, w₀)` (`modelEquiv`) and `w₀` a zero-cell
  (`CWCat.hasVertexCWModel_of_hasPointedCWType`);
* `stage m : TowerStage W w₀ (m + 1)`: `stage 0` is the homogeneous-bar stage
  `K(π₁ Z, 1)` (`stageOne`, with `θ` the identification `π₁ W ≅ π₁ Z` induced by `φ`), and
  `stage (m + 1) = (stage m).next`, the mapping-path stage;
* `P m`, `base m`, `unit m : Z → P m` (the units precomposed with `φ`) and `proj m : P (m+1) → P m`,
  with `P 0 = *`, `P 1 = K(π₁ Z, 1)` and, for `m ≥ 2`, `P m` the mapping-path space of
  `r_m : Q_m → P (m-1)` and `proj (m-1)` its endpoint map.

Every `P m` is path connected (`pathConnectedSpace_P`), `unit m` is bijective on `πᵢ` for `i ≤ m`
(`bijective_map_unit`), `πᵢ (P m) = 0` for `i > m` at every point (`subsingleton_homotopyGroup_P`),
`proj m ∘ unit (m + 1) = unit m` (`proj_comp_unit`), and `proj m` is bijective on `πᵢ` for `i ≤ m`
(`bijective_map_proj`).

The tower is constructed for all `m` at once; the inductive step is also defined from degree one
(giving `P 2`).
-/

open Set Topology TauCeti CategoryTheory StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PostnikovSkeleton StableAdams.ArithmeticFractureSquare.NDR
  StableAdams.ArithmeticFractureSquare.HomogeneousBar
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.PostnikovTower

set_option linter.unusedSectionVars false

/-! ### The abelian group `π₁(Z, z₀)` -/

section PiOne

variable (Z : Type u) [TopologicalSpace Z] (z₀ : Z)

/-- `π₁(Z, z₀)`, written additively; abelian by the hypothesis `hab`. -/
def PiOneAb (_hab : ∀ a b : π_ 1 Z z₀, a * b = b * a) : Type u := Additive (π_ 1 Z z₀)

variable {Z z₀}

instance instAddCommGroupPiOneAb (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a) :
    AddCommGroup (PiOneAb Z z₀ hab) :=
  @AddCommGroup.mk (PiOneAb Z z₀ hab) (inferInstanceAs (AddGroup (Additive (π_ 1 Z z₀))))
    (fun a b => hab (Additive.toMul a) (Additive.toMul b))

/-- The tautological identification `π₁(Z, z₀) ≃* Multiplicative (PiOneAb Z z₀)`. -/
def PiOneAb.toMult (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a) :
    π_ 1 Z z₀ ≃* Multiplicative (PiOneAb Z z₀ hab) where
  toFun a := Multiplicative.ofAdd (Additive.ofMul a)
  invFun b := Additive.toMul (Multiplicative.toAdd b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end PiOne

/-! ### The CW model -/

section Model

variable {Z : Type u} [TopologicalSpace Z] {z₀ : Z} (hZ : HasPointedCWType Z z₀)

include hZ in
theorem exists_model :
    ∃ (B : Type u) (_ : TopologicalSpace B) (_ : T2Space B)
      (S : Topology.CWComplex (univ : Set B)) (c : S.cell 0),
      Nonempty (BasedHomotopyEquiv Z B z₀ (S.map 0 c ![])) :=
  CWCat.hasVertexCWModel_of_hasPointedCWType hZ

/-- The CW model `W` of `Z`. -/
def ModelW : Type u := (exists_model (hZ := hZ)).choose

instance : TopologicalSpace (ModelW hZ) := (exists_model (hZ := hZ)).choose_spec.choose

instance : T2Space (ModelW hZ) := (exists_model (hZ := hZ)).choose_spec.choose_spec.choose

instance cwModelW : Topology.CWComplex (univ : Set (ModelW hZ)) :=
  (exists_model (hZ := hZ)).choose_spec.choose_spec.choose_spec.choose

/-- The zero-cell of `W` at the base point. -/
def modelCell : (cwModelW hZ).cell 0 :=
  (exists_model (hZ := hZ)).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- The base point `w₀` of `W`, a zero-cell. -/
def modelBase : ModelW hZ := (cwModelW hZ).map 0 (modelCell hZ) ![]

/-- The based homotopy equivalence `φ : (Z, z₀) → (W, w₀)`. -/
def modelEquiv : BasedHomotopyEquiv Z (ModelW hZ) z₀ (modelBase hZ) :=
  (exists_model (hZ := hZ)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some

theorem modelBase_isZeroCell :
    ∃ j : Topology.RelCWComplex.cell (univ : Set (ModelW hZ)) 0,
      Topology.RelCWComplex.map 0 j 0 = modelBase hZ :=
  ⟨modelCell hZ, congrArg _ (Subsingleton.elim _ _)⟩

/-- The underlying unbased homotopy equivalence of `φ`. -/
def modelHomotopyEquiv : ContinuousMap.HomotopyEquiv Z (ModelW hZ) where
  toFun := (modelEquiv hZ).toFun
  invFun := (modelEquiv hZ).invFun
  left_inv := ⟨(modelEquiv hZ).left.toHomotopy⟩
  right_inv := ⟨(modelEquiv hZ).right.toHomotopy⟩

instance [PathConnectedSpace Z] : PathConnectedSpace (ModelW hZ) := by
  let e := modelHomotopyEquiv hZ
  have hj : ∀ w : ModelW hZ, Joined (e.toFun (e.invFun w)) w := fun w => by
    obtain ⟨H⟩ := e.right_inv
    exact ⟨H.evalAt w⟩
  refine ⟨⟨modelBase hZ⟩, fun w w' => ?_⟩
  exact ((hj w).symm.trans ((PathConnectedSpace.joined (e.invFun w) (e.invFun w')).map
    e.toFun.continuous)).trans (hj w')

/-- `φ` is bijective on `πᵢ`. -/
theorem bijective_map_modelEquiv (i : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) (modelEquiv hZ).toFun
      (modelEquiv hZ).map_base) :=
  bijective_homotopyGroupMap_of_homotopyEquiv (modelHomotopyEquiv hZ) _ i

end Model

/-! ### The tower -/

section Tower

variable {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀) (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a)

/-- The identification `θ : π₁(W, w₀) ≃* π₁(Z, z₀)` (multiplicatively) induced by `φ⁻¹`. -/
def theta : π_ 1 (ModelW hZ) (modelBase hZ) ≃* Multiplicative (PiOneAb Z z₀ hab) :=
  (MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin 1) (modelEquiv hZ).toFun
    (modelEquiv hZ).map_base) (bijective_map_modelEquiv hZ 1)).symm.trans (PiOneAb.toMult hab)

/-- The stages over the model: `stage m` has degree `m + 1`. -/
def stage : (m : ℕ) → TowerStage (ModelW hZ) (modelBase hZ) (m + 1)
  | 0 => stageOne (modelBase_isZeroCell hZ) (PiOneAb Z z₀ hab) (theta hZ hab)
  | m + 1 => (stage m).next (modelBase_isZeroCell hZ)

/-- **The stage spaces** `P_m`: `P 0 = *`, `P (m + 1)` the stage of degree `m + 1`. -/
def P : ℕ → TopCat.{u}
  | 0 => TopCat.of PUnit.{u + 1}
  | m + 1 => (stage hZ hab m).P

/-- The base points. -/
def base : (m : ℕ) → P hZ hab m
  | 0 => PUnit.unit
  | m + 1 => (stage hZ hab m).base

/-- **The units** `u_m : Z → P_m`, the units over the model precomposed with `φ`. -/
def unit : (m : ℕ) → C(Z, P hZ hab m)
  | 0 => ContinuousMap.const Z PUnit.unit
  | m + 1 => (stage hZ hab m).unit.comp (modelEquiv hZ).toFun

/-- **The stage maps** `p_{m+1} : P_{m+1} → P_m`; for `m ≥ 1` the mapping-path endpoint map. -/
def proj : (m : ℕ) → C(P hZ hab (m + 1), P hZ hab m)
  | 0 => ContinuousMap.const _ PUnit.unit
  | m + 1 => (stage hZ hab m).proj (modelBase_isZeroCell hZ)

theorem unit_base : ∀ m, unit hZ hab m z₀ = base hZ hab m
  | 0 => rfl
  | m + 1 => by
    change (stage hZ hab m).unit ((modelEquiv hZ).toFun z₀) = _
    rw [(modelEquiv hZ).map_base]
    exact (stage hZ hab m).unit_base

theorem proj_base : ∀ m, proj hZ hab m (base hZ hab (m + 1)) = base hZ hab m
  | 0 => rfl
  | m + 1 => (stage hZ hab m).proj_nextBase (modelBase_isZeroCell hZ)

/-- **`P₀ = *`.** -/
theorem P_zero : P hZ hab 0 = TopCat.of PUnit.{u + 1} := rfl

/-- **`P₁ = B π₁ Z`, the homogeneous-bar model `K(π₁ Z, 1) = L_o(B_• π₁ Z)`.** -/
theorem P_one : P hZ hab 1 = K (PiOneAb Z z₀ hab) := rfl

theorem base_one : base hZ hab 1 = HomogeneousBar.base (PiOneAb Z z₀ hab) := rfl

/-- The map `r_{m+2} : Q_{m+2} → P_{m+1}` whose mapping-path space is `P_{m+2}`. -/
abbrev r (m : ℕ) := (stage hZ hab m).r (modelBase_isZeroCell hZ)

/-- **`P_{m+2}` is the mapping-path space `M_r` of `r : Q_{m+2} → P_{m+1}`** (literally). -/
theorem P_succ_succ (m : ℕ) : P hZ hab (m + 2) = TopCat.of (mappingPath (r hZ hab m)) := rfl

/-- **`p_{m+2} : P_{m+2} → P_{m+1}` is the endpoint map of `M_r`** (literally). -/
theorem proj_succ (m : ℕ) : proj hZ hab (m + 1) = endpointMap (r hZ hab m) := rfl

/-- **The strict triangles** `p_{m+1} ∘ u_{m+1} = u_m`. -/
theorem proj_comp_unit : ∀ m, (proj hZ hab m).comp (unit hZ hab (m + 1)) = unit hZ hab m
  | 0 => rfl
  | m + 1 => by
    change ((stage hZ hab m).proj (modelBase_isZeroCell hZ)).comp
      (((stage hZ hab m).nextUnit (modelBase_isZeroCell hZ)).comp (modelEquiv hZ).toFun) =
      (stage hZ hab m).unit.comp (modelEquiv hZ).toFun
    rw [← ContinuousMap.comp_assoc, TowerStage.proj_comp_nextUnit]

/-- **Every stage is path connected.** -/
theorem pathConnectedSpace_P : ∀ m, PathConnectedSpace (P hZ hab m)
  | 0 => inferInstanceAs (PathConnectedSpace PUnit)
  | m + 1 => (stage hZ hab m).pathConnected

/-- **The units are bijective on `πᵢ` for `i ≤ m`.** -/
theorem bijective_map_unit : ∀ (m i : ℕ), i ≤ m →
    Function.Bijective (HomotopyGroup.map (N := Fin i) (unit hZ hab m) (unit_base hZ hab m))
  | 0, i, hi => by
    obtain rfl : i = 0 := by omega
    have : Subsingleton (π_ 0 Z z₀) := HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    have := pathConnectedSpace_P hZ hab 0
    have : Subsingleton (π_ 0 (P hZ hab 0) (base hZ hab 0)) :=
      HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    exact Function.bijective_of_subsingleton' _
  | m + 1, i, hi => by
    have hc : HomotopyGroup.map (N := Fin i) (stage hZ hab m).unit (stage hZ hab m).unit_base ∘
        HomotopyGroup.map (N := Fin i) (modelEquiv hZ).toFun (modelEquiv hZ).map_base =
        HomotopyGroup.map (N := Fin i) (unit hZ hab (m + 1)) (unit_base hZ hab (m + 1)) :=
      HomotopyGroup.map_comp_map_of_comp_eq rfl _ _ _
    rw [← hc]
    exact ((stage hZ hab m).bijective i hi).comp (bijective_map_modelEquiv hZ i)

/-- **`πᵢ P_m = 0` for `i > m`**, at every point. -/
theorem subsingleton_homotopyGroup_P : ∀ (m : ℕ) (q : P hZ hab m) (i : ℕ), m < i →
    Subsingleton (π_ i (P hZ hab m) q)
  | 0, q, i, _ => by
    have : Subsingleton (P hZ hab 0) := inferInstanceAs (Subsingleton PUnit)
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))
  | m + 1, q, i, hi => (stage hZ hab m).vanish q i hi

/-- **The stage maps commute with the induced maps**: `p_* ∘ (u_{m+1})_* = (u_m)_*` on every
`πᵢ`. -/
theorem map_proj_map_unit (m i : ℕ) (a : π_ i Z z₀) :
    HomotopyGroup.map (N := Fin i) (proj hZ hab m) (proj_base hZ hab m)
      (HomotopyGroup.map (N := Fin i) (unit hZ hab (m + 1)) (unit_base hZ hab (m + 1)) a) =
      HomotopyGroup.map (N := Fin i) (unit hZ hab m) (unit_base hZ hab m) a :=
  congrFun (HomotopyGroup.map_comp_map_of_comp_eq (proj_comp_unit hZ hab m)
    (proj_base hZ hab m) (unit_base hZ hab (m + 1)) (unit_base hZ hab m)) a

/-- The identification `πᵢ Z ≃ πᵢ P_m` for `i ≤ m`, the actual induced unit map. -/
def unitEquiv (m i : ℕ) (hi : i ≤ m) : π_ i Z z₀ ≃ π_ i (P hZ hab m) (base hZ hab m) :=
  Equiv.ofBijective _ (bijective_map_unit hZ hab m i hi)

/-- **The lower-group identifications commute with the stage maps**: for `i ≤ m`,
`p_* = φ_m ∘ φ_{m+1}⁻¹` on `πᵢ P_{m+1}`, where `φ_k` is the identification induced by `u_k`. -/
theorem map_proj_eq_unitEquiv (m i : ℕ) (hi : i ≤ m)
    (b : π_ i (P hZ hab (m + 1)) (base hZ hab (m + 1))) :
    HomotopyGroup.map (N := Fin i) (proj hZ hab m) (proj_base hZ hab m) b =
      unitEquiv hZ hab m i hi ((unitEquiv hZ hab (m + 1) i (by omega)).symm b) := by
  obtain ⟨a, rfl⟩ := (unitEquiv hZ hab (m + 1) i (by omega)).surjective b
  rw [Equiv.symm_apply_apply]
  exact map_proj_map_unit hZ hab m i a

/-- In particular the stage maps are bijective on `πᵢ` for `i ≤ m`. -/
theorem bijective_map_proj (m i : ℕ) (hi : i ≤ m) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) (proj hZ hab m) (proj_base hZ hab m)) := by
  have h : HomotopyGroup.map (N := Fin i) (proj hZ hab m) (proj_base hZ hab m) =
      unitEquiv hZ hab m i hi ∘ (unitEquiv hZ hab (m + 1) i (by omega)).symm :=
    funext (map_proj_eq_unitEquiv hZ hab m i hi)
  rw [h]
  exact (unitEquiv hZ hab m i hi).bijective.comp (unitEquiv hZ hab (m + 1) i _).symm.bijective

end Tower

end StableAdams.ArithmeticFractureSquare.PostnikovTower
