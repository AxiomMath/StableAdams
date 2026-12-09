module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.ComparisonCoordinate
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.RankArrowPoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.RowsPointedMaps
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.Naturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized May label at a fibre with at least two points

For the realized May model of a graded permutative category with block presentation:

* `ccPt_mk`: on coend generators the comparison point is the degree-`s` comparison coordinate;
* `ccA y A`: the comparison coordinate of a realized object at a big subset `A`, in rank `lr I (sl A)`;
* **`kiPt_hdQ_big`**: for every pointed `d` and every target slot `v` with `|d⁻¹{v}| ≥ 2`, the `v`-th singleton
  label of the realized label map `|H_d|(y, g)` is the conjugate `c_A(y)⁻¹ (⊗_{u ∈ A} g_u) c_A(y · g)` (`Φd_label`
  through `gc_Hd_big`, `hdQ_mk`, `actQ_mk`), with the source and target comparison coordinates of the
  realized objects, degree independent.
-/

open CategoryTheory AlgebraicGeometry Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories
  StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay
  CartesianMonoidalCategory MonObj

open scoped Simplicial MonoidalCategory

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {P : StableAdams.AlgebraicPermutativeCategories.GradedPermCat (Over SpecC)} {n m : ℕ} (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)
  (B : StableAdams.AlgebraicPermutativeCategories.BlockPres P) (hG : StableAdams.AlgebraicPermutativeCategories.GroupConds P)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

theorem ccPt_mk (s : SimplexCategory) (o : Pt (P.OIS I (Opposite.op s) Finset.univ).hom) (t : StableAdams.SimplicialSpaceRealization.Δ s) :
    ccPt I B hG (WithGeneratedByTopology.equiv.symm
      (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t)) =
      (ptE _).symm (ptE (P.OIS I (Opposite.op s) Finset.univ) o ≫ P.cc I (Opposite.op s) Finset.univ) := by
  unfold ccPt
  erw [oIFiber_mk B hG (I := I) s o t]
  change (finProdPtHomeo _).symm ((compHomeo hG I).symm (compHomeo hG I (oiPtHomeo I (Opposite.op s) o).1)) = _
  rw [Homeomorph.symm_apply_apply]
  exact finProd_symm_cc I (Opposite.op s) o

/-- The comparison coordinate of a realized object at a big subset, in rank `lr I (sl A)`. -/
def ccA (y : OIQ P I) (A : CompSub m) : Pt (P.G (lr I (sl A.1))).hom :=
  (ptE _).symm (ptE _ (ccPt I B hG y) ≫ finπ _ ((compEnum m).symm A) ≫
    eqToHom (congrArg (fun A : CompSub m => P.G (muI I A.1)) ((compEnum m).apply_symm_apply A)) ≫
    eqToHom (congrArg P.G (lr_sl I A.1).symm))

theorem cOf_ccA (s : SimplexCategory) (o : Pt (P.OIS I (Opposite.op s) Finset.univ).hom) (t : StableAdams.SimplicialSpaceRealization.Δ s)
    (A : CompSub m) :
    cOf (ptE _ o) A ≫ eqToHom (congrArg P.G (lr_sl I A.1).symm) =
      ptE _ (ccA I B hG (WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t)) A) := by
  rw [ccA, Equiv.apply_symm_apply, ccPt_mk, Equiv.apply_symm_apply]
  simp only [cOf, OIEquiv, Equiv.coe_fn_symm_mk, Category.assoc]

set_option maxHeartbeats 4000000 in
/-- **The realized label of `|H_d|` at a fibre with at least two points.** -/
theorem kiPt_hdQ_big (hV : ∀ (f : {t : Fin (m + 1) // t ≠ 0} → ℕ) (T : HigherSubsets m),
      ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1))) (y : OIQ P I) (g : Pt (P.KI I).hom) (v : Fin n) (hA : 2 ≤ (d.pre {v}).card) :
    (kiPt (imgGrading I d) (hdQ B I d y g)).1 v =
      (ptE _).symm (((ptE _ (ccA I B hG y ⟨d.pre {v}, hA⟩))⁻¹ *
          rkG (fun u => ptE _ ((kiPt I g).1 u)) (sl (d.pre {v})) *
          ptE _ (ccA I B hG (actQ B hG y (kiPt I g)) ⟨d.pre {v}, hA⟩)) ≫
        eqToHom (congrArg P.G (lr_sl I (d.pre {v})))) := by
  induction y using TopReal.qk_induction with
  | h s o t =>
  rw [actQ_mk B hG hV s o g t]
  refine (congrArg (fun z => (kiPt (imgGrading I d) z).1 v) (hdQ_mk B I d s o t g)).trans ?_
  simp only
  rw [kiPt_fst, Equiv.apply_symm_apply]
  congr 1
  refine (gc_Hd_big d (ptE _ o) (ptE _ g) v hA).trans ?_
  have e1 := cOf_ccA I B hG s o t ⟨d.pre {v}, hA⟩
  have e2 := cOf_ccA I B hG s (actOI (Opposite.op s) o g) t ⟨d.pre {v}, hA⟩
  rw [show (ptE (P.OI I (Opposite.op s))) (actOI (Opposite.op s) o g) =
    lift (ptE (P.OI I (Opposite.op s)) o) (ptE (P.KI I) g) ≫ P.actMap I (Opposite.op s) Finset.univ from
    Equiv.apply_symm_apply _ _] at e2
  have e3 : (fun u => ptE _ ((kiPt I g).1 u)) = fun u => ptE _ g ≫ P.gc I u := funext fun u => by
    rw [kiPt_fst, Equiv.apply_symm_apply]
  rw [← e1, ← e2, e3]

end StableAdams.SectionedFibrationClassification.FracQ
