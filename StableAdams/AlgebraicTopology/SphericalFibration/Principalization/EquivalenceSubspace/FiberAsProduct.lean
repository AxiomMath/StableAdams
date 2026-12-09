module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.SingletonTuplesFiber
public import StableAdams.Topology.Homotopy.MappingPathSpace.Presentations
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Q_b` is the product of the pointed-equivalence subspaces (record `rigid-equivalence-subspace-fibrations`)

`QMap b i ⊆ BMap b i`: the based maps `Yᵢ → E_{i,b}` which are pointed homotopy equivalences.
**`qbHomeo b : k(Q_b) ≃ₜ k(∏ᵢ QMap b i)`**, `q ↦ (fᵢ(q))ᵢ` (`qbHomeo_apply`), by compact-test continuity through the
tuple model of `N_K`.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
theorem fSing_ofTup (z : TupSet Yf E) (i : Fin n) (y : Yf.Y i) : fSing (ofTup z) i y = z.1.2 i y := by
  show z.1.2 i (coord Yf (ins Yf i y) (ci i)) = _
  rw [coord_ins_ci]

variable (Yf E) in
/-- The pointed homotopy equivalences `Yᵢ → E_{i,b}` among the based maps. -/
abbrev QMap (b : Bse E) (i : Fin n) : Type u :=
  {f : BMap Yf E b i // IsPtdHE (toCM f.1) (Yf.y₀ i) (secF E (sing i) b)}

/-- The tuple of `t ∈ ∏ QMap b i`. -/
def tupOfQ {b : Bse E} (t : ∀ i, QMap Yf E b i) : TupSet Yf E :=
  ⟨(b, fun i => homComp (t i).1.1 (valHom _)), fun i y => ((t i).1.1 y).2, fun i => congrArg Subtype.val (t i).1.2⟩

theorem ofTup_mem_QSet {b : Bse E} (t : ∀ i, QMap Yf E b i) : ofTup (tupOfQ t) ∈ QSet Yf E := fun i =>
  isPtdHE_fib_congr _ (sing i) (show b = bK (ofTup (tupOfQ t)) from rfl) (toCM (t i).1.1) (fSingF (ofTup (tupOfQ t)) i)
    (fun y => (fSing_ofTup (tupOfQ t) i y).symm) (t i).2

/-- `Q_b ≃ ∏ᵢ QMap b i` on points. -/
def qbEquiv (b : Bse E) : QFib Yf b ≃ ∀ i, QMap Yf E b i where
  toFun z i := ⟨⟨corestrHom (fSing (WithGeneratedByTopology.equiv z.1).1 i)
      (fun y => ((toTup (WithGeneratedByTopology.equiv z.1).1).2.1 i y).trans z.2),
    Subtype.ext (((toTup (WithGeneratedByTopology.equiv z.1).1).2.2 i).trans (congrArg (sec E (sing i)) z.2))⟩,
    isPtdHE_fib_congr _ (sing i) z.2 (fSingF (WithGeneratedByTopology.equiv z.1).1 i) _ (fun _ => rfl)
      ((WithGeneratedByTopology.equiv z.1).2 i)⟩
  invFun t := ⟨WithGeneratedByTopology.equiv.symm ⟨ofTup (tupOfQ t), ofTup_mem_QSet t⟩, rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply WithGeneratedByTopology.equiv.injective
    apply Subtype.ext
    refine (congrArg ofTup (?_ : _ = toTup (WithGeneratedByTopology.equiv z.1).1)).trans (ofTup_toTup _)
    exact Subtype.ext (Prod.ext z.2.symm rfl)
  right_inv t := funext fun i => Subtype.ext (Subtype.ext (ContinuousMapGeneratedBy.ext (funext fun y =>
    Subtype.ext (fSing_ofTup (tupOfQ t) i y))))

theorem testIff_qbEquiv (b : Bse E) : StableAdams.ArithmeticFractureSquare.PathModels.TestIff.{u} (qbEquiv (Yf := Yf) b) := by
  intro K φ
  constructor
  · intro hφ
    have h1 : Continuous fun k => ((WithGeneratedByTopology.equiv (φ k).1 : QSet Yf E).1 : NatSet Yf (Kfun E)) :=
      continuous_subtype_val.comp (WithGeneratedByTopology.continuous_equiv.comp (continuous_subtype_val.comp hφ))
    have h3 : Continuous fun k => (WithGeneratedByTopology.equiv.symm
        (WithGeneratedByTopology.equiv (φ k).1 : QSet Yf E).1 : NE Yf (Kfun E)) :=
      (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) _).2 h1
    have h4 : Continuous fun k => (toTup (WithGeneratedByTopology.equiv (φ k).1 : QSet Yf E).1 : TupSet Yf E) :=
      WithGeneratedByTopology.continuous_equiv.comp (nkHomeo.continuous.comp h3)
    refine continuous_pi fun i => Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_hom_subtype_iff _).2 ((continuous_apply i).comp (continuous_snd.comp
      (continuous_subtype_val.comp h4)))
  · intro hφ
    let q : tests K → NatSet Yf (Kfun E) := fun k => (WithGeneratedByTopology.equiv (φ k).1 : QSet Yf E).1
    have h2 : ∀ i, Continuous fun k => fSing (q k) i := fun i =>
      (continuous_hom_subtype_iff _).1 (continuous_subtype_val.comp (continuous_subtype_val.comp
        ((continuous_apply i).comp hφ)))
    have hb : Continuous fun k => bK (q k) := continuous_const.congr fun k => (φ k).2.symm
    have h4 : Continuous fun k => (toTup (q k) : TupSet Yf E) :=
      Continuous.subtype_mk (hb.prodMk (continuous_pi h2)) _
    have h5 : Continuous fun k => (WithGeneratedByTopology.equiv.symm (q k) : NE Yf (Kfun E)) := by
      have := nkHomeo.symm.continuous.comp ((IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u})
        (fun k => (toTup (q k) : TupSet Yf E))).2 h4)
      refine this.congr fun k => ?_
      change WithGeneratedByTopology.equiv.symm (ofTup (toTup (q k))) = _
      rw [ofTup_toTup]
    have h6 : Continuous q := (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) q).1 h5
    have h7 : Continuous fun k => (WithGeneratedByTopology.equiv.symm ⟨q k, (WithGeneratedByTopology.equiv
        (φ k).1 : QSet Yf E).2⟩ : QK Yf E) :=
      (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) _).2 (h6.subtype_mk _)
    exact Continuous.subtype_mk h7 fun k => (φ k).2

/-- **`k(Q_b) ≃ₜ k(∏ᵢ QMap b i)`**: `Q_b` is the product of the subspaces of pointed homotopy equivalences
`Yᵢ → E_{i,b}`, in the `k`-topology. -/
def qbHomeo (b : Bse E) : kify.{u} (QFib Yf b) ≃ₜ kify.{u} (∀ i, QMap Yf E b i) :=
  StableAdams.ArithmeticFractureSquare.PathModels.kifyHomeomorphOfTestIff (qbEquiv (Yf := Yf) b) (testIff_qbEquiv b)

theorem qbHomeo_apply (b : Bse E) (q : kify.{u} (QFib Yf b)) (i : Fin n) (y : Yf.Y i) :
    ((WithGeneratedByTopology.equiv (qbHomeo b q) i).1.1 y).1 =
      fSing (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv q).1).1 i y := rfl

end StableAdams.ConnectiveComplexKTheory.Principalization
