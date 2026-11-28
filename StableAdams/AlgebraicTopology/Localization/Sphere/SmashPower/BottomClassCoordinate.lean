module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.BasedEndomorphism
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Telescope

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev a := rpt (singularLocalTwoSphere p) (m+1)
private abbrev G := Additive (HomotopyGroup (Fin (2*m+2)) _ (a p m))

def originalMayPositivePiCoord : G p m ≃+ PLocal.R p := by
  let e := (originalMayPositiveDegreeSphereEquiv p m).symm
  let h : ContinuousMap.HomotopyEquiv _ _ :=
    ⟨e.toFun, e.invFun, ⟨e.left.toHomotopy⟩, ⟨e.right.toHomotopy⟩⟩
  let E := MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (2*m+2)) e.toFun e.map_base)
    (StrictLocalizationHomotopy.bijective_map_of_bijective_sffc01 e.toFun e.map_base
      ((Serre.isCubicalWeakEquivalence_of_homotopyEquiv h).2.2 (2*m+2) _))
  exact E.toAdditive.trans (coord p (2*m))

theorem originalMayPositivePiCoord_map (f : PtMapSet (a p m) (a p m)) (x : G p m) :
    originalMayPositivePiCoord p m (piEnd f x) = originalMayPositivePiCoord p m x *
      originalMayPositivePtEndDegreeEquiv p m (PtEnd.mk f) := by
  let e := originalMayPositiveDegreeSphereEquiv p m
  let g : PtMapSet (yBase.{1} p (2*m)) (yBase p (2*m)) :=
    ⟨e.invFun.comp (f.1.comp e.toFun), by simp [e.map_base, f.2, e.inv_map_base]⟩
  let y := Additive.ofMul (HomotopyGroup.map e.invFun e.inv_map_base x.toMul)
  have H := c_piEnd (addMonoidHom_apply_eq_mul (ringEquiv p)) (coord_ell_uClass.{1} p (2*m)) g y
  change coord p (2*m) _ = coord p (2*m) y * degree p (2*m) (PtEnd.mk g)
  refine Eq.trans ?_ H
  apply congrArg (coord p (2*m))
  change HomotopyGroup.map e.invFun e.inv_map_base (HomotopyGroup.map f.1 f.2 x.toMul) =
    HomotopyGroup.map (e.invFun.comp (f.1.comp e.toFun)) _ (HomotopyGroup.map e.invFun e.inv_map_base x.toMul)
  rw [← HomotopyGroup.map_comp_apply (hf := by simp [e.map_base, f.2]) (hg := e.inv_map_base),
    ← HomotopyGroup.map_comp_apply (hf := e.map_base) (hg := f.2)]
  congr 2
  rw [HomotopyGroup.map_comp_apply]
  have hb : (e.toFun.comp e.invFun) (a p m) = a p m := by simp [e.inv_map_base, e.map_base]
  have h := HomotopyGroup.map_eq_of_homotopicRel (N := Fin (2*m+2)) hb (Set.mem_singleton _) (show
    (e.toFun.comp e.invFun).HomotopicRel _ _ from ⟨e.right⟩)
  exact (HomotopyGroup.map_id_apply x.toMul).symm.trans (congrFun h x.toMul).symm

end StableAdams.SectionedFibrationClassification.CBar
