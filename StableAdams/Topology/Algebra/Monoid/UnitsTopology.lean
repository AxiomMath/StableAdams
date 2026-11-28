module

public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Value-subspace and inverse-pair topologies on units

For a monoid `M` in compactly generated spaces (multiplication continuous out of the
k-ified product), `UnitsV M` is `Mˣ` with the k-ification of the value-subspace topology and
`UnitsP M` is `Mˣ` with the k-ification of Mathlib's inverse-pair topology. In the CGWH sense
`UnitsV M` is a topological monoid and `UnitsP M` a topological group; the identity
`q : UnitsP M → UnitsV M` is a continuous bijection, and it is a homeomorphism exactly when
inversion on `UnitsV M` is continuous.
-/

open TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

variable (M : Type u) [Monoid M] [TopologicalSpace M]

/-- Continuity of a binary operation out of the k-ified product (CGWH continuity). -/
def KContinuous₂ {Y : Type u} [TopologicalSpace Y] (op : Y → Y → Y) : Prop :=
  Continuous fun p : KSpace (Y × Y) => op (show Y × Y from p).1 (show Y × Y from p).2

lemma continuous_kspace_val {Y : Type u} [TopologicalSpace Y] :
    Continuous fun p : KSpace Y => (show Y from p) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit Y

/-- Units with the k-ified value-subspace topology `U_v(M)`. -/
def UnitsV : Type u := Mˣ

/-- Units with the k-ified inverse-pair topology `U_p(M)`. -/
def UnitsP : Type u := Mˣ

instance : Group (UnitsV M) := inferInstanceAs (Group Mˣ)
instance : Group (UnitsP M) := inferInstanceAs (Group Mˣ)

instance : TopologicalSpace (UnitsV M) :=
  @compactlyGenerated.{u} Mˣ (induced (Units.val : Mˣ → M) inferInstance)

instance : TopologicalSpace (UnitsP M) := @compactlyGenerated.{u} Mˣ Units.instTopologicalSpaceUnits

instance : UCompactlyGeneratedSpace.{u} (UnitsV M) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated Mˣ (induced (Units.val : Mˣ → M) inferInstance)

instance : UCompactlyGeneratedSpace.{u} (UnitsP M) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated Mˣ Units.instTopologicalSpaceUnits

/-- The value of a unit in `U_v(M)`. -/
def UnitsV.val (a : UnitsV M) : M := Units.val (show Mˣ from a)

/-- The value of a unit in `U_p(M)`. -/
def UnitsP.val (a : UnitsP M) : M := Units.val (show Mˣ from a)

/-- The inverse value of a unit in `U_p(M)`. -/
def UnitsP.invVal (a : UnitsP M) : M := Units.val (show Mˣ from a)⁻¹

/-- The value-unit inversion condition: inversion is continuous on `U_v(M)`. -/
def ValueUnitInversion : Prop := Continuous fun a : UnitsV M => a⁻¹

variable {M}

lemma continuous_val_unitsV : Continuous (UnitsV.val (M := M)) := by
  have h : @Continuous Mˣ M (induced (Units.val : Mˣ → M) inferInstance) _ Units.val :=
    continuous_induced_dom
  exact @Continuous.comp (UnitsV M) Mˣ M _ (induced (Units.val : Mˣ → M) inferInstance) _ _ _ h
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit Mˣ (induced (Units.val : Mˣ → M) inferInstance))

lemma continuous_embedProduct_unitsP :
    Continuous fun a : UnitsP M => Units.embedProduct M (show Mˣ from a) := by
  have h : Continuous (Units.embedProduct M) := continuous_induced_dom
  exact @Continuous.comp (UnitsP M) Mˣ (M × Mᵐᵒᵖ) _ Units.instTopologicalSpaceUnits _ _ _ h
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit Mˣ Units.instTopologicalSpaceUnits)

lemma continuous_val_unitsP : Continuous (UnitsP.val (M := M)) :=
  continuous_fst.comp continuous_embedProduct_unitsP

lemma continuous_inv_val_unitsP : Continuous (UnitsP.invVal (M := M)) :=
  MulOpposite.continuous_unop.comp (continuous_snd.comp continuous_embedProduct_unitsP)

/-- A map from a compactly generated space into `U_v(M)` is continuous iff its values are. -/
lemma continuous_unitsV_iff {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (g : T → UnitsV M) : Continuous g ↔ Continuous fun t => (g t).val := by
  exact (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T Mˣ _ (induced Units.val inferInstance) _ g).symm.trans
    continuous_induced_rng

/-- A map from a compactly generated space into `U_p(M)` is continuous iff its value and
inverse-value coordinates are. -/
lemma continuous_unitsP_iff {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (g : T → UnitsP M) : Continuous g ↔
      (Continuous fun t => (g t).val) ∧ Continuous fun t => (g t).invVal := by
  exact (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T Mˣ _ Units.instTopologicalSpaceUnits _ g).symm.trans
    Units.continuous_iff

/-! ### The comparison theorem -/

variable (M)

/-- `U_v(M)` is a CGWH topological monoid when `M` is. -/
theorem kContinuous_mul_unitsV (hM : KContinuous₂ (fun a b : M => a * b)) :
    KContinuous₂ (fun a b : UnitsV M => a * b) := by
  unfold KContinuous₂ at *
  rw [continuous_unitsV_iff]
  have h1 : Continuous fun p : KSpace (UnitsV M × UnitsV M) =>
      (((show UnitsV M × UnitsV M from p).1.val, (show UnitsV M × UnitsV M from p).2.val) : M × M) :=
    ((continuous_val_unitsV.comp continuous_fst).prodMk (continuous_val_unitsV.comp continuous_snd)).comp
      continuous_kspace_val
  have h2 : Continuous fun p : KSpace (UnitsV M × UnitsV M) =>
      (show KSpace (M × M) from ((show UnitsV M × UnitsV M from p).1.val,
        (show UnitsV M × UnitsV M from p).2.val)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (M × M) _).1 h1
  exact hM.comp h2

/-- `U_p(M)` has CGWH-continuous multiplication. -/
theorem kContinuous_mul_unitsP (hM : KContinuous₂ (fun a b : M => a * b)) :
    KContinuous₂ (fun a b : UnitsP M => a * b) := by
  unfold KContinuous₂ at *
  rw [continuous_unitsP_iff]
  have hk : ∀ (f g : UnitsP M → M), Continuous f → Continuous g →
      Continuous fun p : KSpace (UnitsP M × UnitsP M) =>
        f (show UnitsP M × UnitsP M from p).1 * g (show UnitsP M × UnitsP M from p).2 := by
    intro f g hf hg
    have h1 : Continuous fun p : KSpace (UnitsP M × UnitsP M) =>
        ((f (show UnitsP M × UnitsP M from p).1, g (show UnitsP M × UnitsP M from p).2) : M × M) :=
      ((hf.comp continuous_fst).prodMk (hg.comp continuous_snd)).comp continuous_kspace_val
    exact hM.comp ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (M × M) _).1 h1)
  refine ⟨hk _ _ continuous_val_unitsP continuous_val_unitsP, ?_⟩
  have := hk (fun b => b.invVal) (fun a => a.invVal) continuous_inv_val_unitsP continuous_inv_val_unitsP
  have h' : Continuous fun p : KSpace (UnitsP M × UnitsP M) =>
      (show UnitsP M × UnitsP M from p).2.invVal * (show UnitsP M × UnitsP M from p).1.invVal := by
    have hswap : Continuous fun p : KSpace (UnitsP M × UnitsP M) =>
        (show KSpace (UnitsP M × UnitsP M) from ((show UnitsP M × UnitsP M from p).2,
          (show UnitsP M × UnitsP M from p).1)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (UnitsP M × UnitsP M) _).1
        ((continuous_snd.prodMk continuous_fst).comp continuous_kspace_val)
    exact this.comp hswap
  convert h' using 2 with p
  simp [UnitsP.invVal]
  rfl

/-- Inversion on `U_p(M)` is continuous: `(a, b)⁻¹ = (b, a)`. -/
theorem continuous_inv_unitsP : Continuous fun a : UnitsP M => a⁻¹ := by
  rw [continuous_unitsP_iff]
  refine ⟨?_, ?_⟩
  · convert continuous_inv_val_unitsP (M := M) using 1
    funext a; rfl
  · convert continuous_val_unitsP (M := M) using 1
    funext a; simp [UnitsP.invVal, UnitsP.val]; rfl

/-! ### Functoriality and tensors of inverse-pair units -/

end StableAdams.SectionedFibrationClassification
