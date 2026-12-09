module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Hypotheses
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.SingletonTuples
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The equivalence subspaces `Q` and `P = ρ⁻¹ Q` (`rigid-equivalence-subspace-fibrations`, part 1)

* `ptSubF S`: the basepoint of `F(S)` is a zero-cell subcomplex (product of the basepoint
  subcomplexes); `weak_to_ptd`: under `fibType`, a pointed weak equivalence `F(S) → E(S)_b` is a pointed
  homotopy equivalence (the pointed CW-type Whitehead theorem).
* `insHomeo i : Yᵢ ≃ₜ F({0, i})`.
* `fSingF q i : Yᵢ → E_{i, b}` (corestricted singleton maps); **`QSet`**: transformations into `K` whose
  singleton maps are pointed homotopy equivalences; `QK = k(QSet)`.
* `thetaHomeo : k(∏_{j} E_{j, b}) ≃ₜ K(S)_b`.
* **`mem_PSet_iff`**: `p ∈ P ⟺ ρ p ∈ Q` (equality of subsets).
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

variable (Yf) in
/-- The basepoint subcomplex of `F(S)`. -/
def ptSubF (S : Rig n) : Topology.CWComplex.Subcomplex (univ : Set (Fobj Yf S)) :=
  prodSubcomplex (fun j : Crd S => Yf.pt j.1)

theorem coe_ptSubF (S : Rig n) : (ptSubF Yf S : Set (Fobj Yf S)) = {ptF Yf S} := by
  rw [ptSubF, StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.coe_prodSubcomplex]
  ext x
  simp only [mem_preimage, mem_univ_pi, mem_singleton_iff, Yf.hpt]
  constructor
  · intro h; funext j; exact h j
  · rintro rfl j; rfl

/-- **Weak implies pointed homotopy equivalence** for maps `F(S) → E(S)_b`. -/
theorem weak_to_ptd (H : RigidHyp Yf E) {S : Rig n} {b : Bse E} (f : C(Fobj Yf S, Fib E S b))
    (hf0 : f (ptF Yf S) = secF E S b) (hf : IsCubicalWeakEquivalence f) :
    IsPtdHE f (ptF Yf S) (secF E S b) := by
  obtain ⟨v, hv⟩ := H.fibType S b
  exact pointed_cw_type_weak_maps_are_equivalences (ptF Yf S) (ptSubF Yf S) (coe_ptSubF S) (ptF Yf S)
    (ptSubF Yf S) (coe_ptSubF S) (secF E S b) v hv f hf0 hf

/-! ### The singleton insertion -/

variable (Yf) in
/-- **`Yᵢ ≃ₜ F({0, i})`.** -/
def insHomeo (i : Fin n) : Yf.Y i ≃ₜ Fobj Yf (sing i) where
  toFun := ins Yf i
  invFun x := coord Yf x (ci i)
  left_inv y := coord_ins_ci Yf i y
  right_inv x := by
    funext j
    obtain ⟨c, hc⟩ := j
    obtain rfl : c = i := crd_sing_eq ⟨c, hc⟩
    show (if h : c = c then cast (congrArg Yf.Y h.symm) (coord Yf x (ci c)) else _) = coord Yf x ⟨c, hc⟩
    rw [dite_eq_left rfl]; rfl
  continuous_toFun := continuous_ins Yf i
  continuous_invFun := continuous_coord Yf (ci i)

theorem isPtdHE_ins (i : Fin n) :
    IsPtdHE (insHomeo Yf i : C(Yf.Y i, Fobj Yf (sing i))) (Yf.y₀ i) (ptF Yf (sing i)) :=
  ⟨ins_y₀ Yf i, ((insHomeo Yf i).symm : C(Fobj Yf (sing i), Yf.Y i)), by
    rw [← ins_y₀ Yf i]; exact (insHomeo Yf i).symm_apply_apply _,
    by rw [show (((insHomeo Yf i).symm : C(Fobj Yf (sing i), Yf.Y i)).comp (insHomeo Yf i)) =
      ContinuousMap.id _ from ContinuousMap.ext (insHomeo Yf i).symm_apply_apply]
       exact ContinuousMap.HomotopicRel.refl _,
    by rw [show ((insHomeo Yf i : C(Yf.Y i, Fobj Yf (sing i))).comp ((insHomeo Yf i).symm)) =
      ContinuousMap.id _ from ContinuousMap.ext (insHomeo Yf i).apply_symm_apply]
       exact ContinuousMap.HomotopicRel.refl _⟩

/-! ### The subspace `Q` -/

/-- The singleton maps corestricted to the fibres over the selected point. -/
def fSingF (q : NatSet Yf (Kfun E)) (i : Fin n) : C(Yf.Y i, Fib E (sing i) (bK q)) :=
  ⟨fun y => ⟨fSing q i y, (toTup q).2.1 i y⟩, (toCM (fSing q i)).continuous.subtype_mk _⟩

theorem fSingF_y₀ (q : NatSet Yf (Kfun E)) (i : Fin n) :
    fSingF q i (Yf.y₀ i) = secF E (sing i) (bK q) := Subtype.ext ((toTup q).2.2 i)

variable (Yf E) in
/-- **`Q`**: the transformations into `K` whose singleton maps are pointed homotopy equivalences. -/
def QSet : Set (NatSet Yf (Kfun E)) :=
  {q | ∀ i, IsPtdHE (fSingF q i) (Yf.y₀ i) (secF E (sing i) (bK q))}

variable (Yf E) in
/-- `Q = k(QSet)`. -/
abbrev QK : Type u := kify.{u} (QSet Yf E)

/-! ### The fibred product of fibres -/

theorem isClosed_fiber_kBase (hB : StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (Bse E)) (S : Rig n) (b : Bse E) :
    IsClosed (fiber (kBase E S) b) :=
  haveI := hB.t1Space
  isClosed_singleton.preimage (kBase E S).continuous

/-- **`k(∏_j E_{j, b}) ≃ₜ K(S)_b`.** -/
def thetaHomeo (hB : StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (Bse E)) (S : Rig n) (b : Bse E) :
    StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ j : Crd S, Fib E (sing j.1) b) ≃ₜ fiber (kBase E S) b where
  toFun e := ⟨WithGeneratedByTopology.equiv.symm ⟨(b, fun j => ((e : ∀ j : Crd S, Fib E (sing j.1) b) j).1),
    fun j => ((e : ∀ j : Crd S, Fib E (sing j.1) b) j).2⟩, rfl⟩
  invFun z := (fun j => ⟨(kt z.1).1.2 j, ((kt z.1).2 j).trans z.2⟩ : ∀ j : Crd S, Fib E (sing j.1) b)
  left_inv e := rfl
  right_inv z := by
    apply Subtype.ext
    apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := KSet E S)).injective
    exact Subtype.ext (Prod.ext z.2.symm rfl)
  continuous_toFun := by
    have : IsGeneratedBy tests.{u} (StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ j : Crd S, Fib E (sing j.1) b)) :=
      isGeneratedBy_of_uCompactlyGeneratedSpace.{u} _
    refine Continuous.subtype_mk (StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp
      (Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun j =>
        continuous_subtype_val.comp ((continuous_apply j).comp (StableAdams.GammaSpaceHomotopyTheory.continuous_ofKSpace _)))) _)) _
  continuous_invFun := by
    have : UCompactlyGeneratedSpace.{u} (fiber (kBase E S) b) :=
      StableAdams.SimplicialSpaceRealization.uCompactlyGeneratedSpace_of_isClosed_subtype (isClosed_fiber_kBase hB S b)
    refine StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace _ (continuous_pi fun j => Continuous.subtype_mk ?_ _)
    exact ((continuous_apply j).comp (continuous_snd.comp (continuous_subtype_val.comp
      WithGeneratedByTopology.continuous_equiv))).comp continuous_subtype_val

end StableAdams.ConnectiveComplexKTheory.Principalization
