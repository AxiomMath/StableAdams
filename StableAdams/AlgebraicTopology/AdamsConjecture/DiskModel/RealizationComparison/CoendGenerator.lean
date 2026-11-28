module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.PointEvaluation.DiscretePoints
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Arrow
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized May objects of coend generators are pointwise realizations

For a coend generator `[s, o, t]` of `|O_I|` (`o` an analytic point of `O_I` in simplex `s`):

* `ptX o`, `ptC o`: its singleton and comparison coordinates as points of the discrete graded data `ptGData (op s)`, in the slots (`rI_slot`, `muI_slot`);
* **`Mpt o`**: the May object of `ptGData (op s)` with these coordinates (`gradedMayObjEquiv`);
* `castHomeo_mkR`: the realization class commutes with grade casts;
* **`oIToMay_mk_eq`**: `oIToMay [s, o, t]` is the pointwise realization `ptRealGF s t` of `Mpt o`
  (`oIFiber_mk`, `gradedObHomeomorph`, `ptReal_mayCoords`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite
  Topology StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {P : GradedPermCat (Over SpecC)} [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (B : BlockPres P) (hG : GroupConds P)
  {n : ℕ} (I : Fin n → ℕ) (s : SimplexCategory)

/-- The singleton coordinates of a generator, in the slots of `rI_slot`. -/
def ptX (o : Pt (P.OIS I (op s) Finset.univ).hom) :
    ∀ t : {t : Fin (n + 1) // t ≠ 0}, (ptGData (P := P) (op s)).X (gradeOf I t) :=
  fun t => cast (congrArg (fun r => P.XP r (op s)) (rI_slot I t)) ((oiPtHomeo I (op s) o).2 ((blockSlot n).symm t))

/-- The comparison coordinates of a generator, in the slots of `muI_slot`. -/
def ptC (o : Pt (P.OIS I (op s) Finset.univ).hom) :
    ∀ T : HigherSubsets n, ((ptGData (P := P) (op s)).G (gradeSum (extGrade (gradeOf I)) T.1))ˣ :=
  fun T => toUnits (show P.GP (gradeSum (extGrade (gradeOf I)) T.1) from
    cast (congrArg P.GP (muI_slot I T)) ((oiPtHomeo I (op s) o).1 ((compHigher n).symm T)))

/-- **The point-level May object of a generator.** -/
def Mpt (o : Pt (P.OIS I (op s) Finset.univ).hom) :
    MayObj (ptGData (P := P) (op s)).toGradedTPC.toPermCat (Fin (n + 1)) 0 :=
  ((ptGData (P := P) (op s)).toGradedTPC.gradedMayObjEquiv n).symm ⟨gradeOf I, ptX I s o, ptC I s o⟩

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem castHomeo_mkR {a b : ℕ} (h : a = b) (x : P.XP a (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    castHomeo B.Xr h (B.mkR s x t) = B.mkR s (cast (congrArg (fun r => P.XP r (op s)) h) x) t := by
  subst h; rfl

variable (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
  ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

/-- **The realized May object of a generator is the pointwise realization of its point-level May object.** -/
theorem oIToMay_mk_eq (o : Pt (P.OIS I (op s) Finset.univ).hom) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    (show MayObj (B.RR hG).toPermCat (Fin (n + 1)) 0 from B.oIToMay hG I hV
        (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t))) =
      ((ptRealGF B hG s t).F.mayMap (Fin (n + 1)) 0).obMap (Mpt I s o) := by
  apply ((B.RR hG).gradedMayObjEquiv n).injective
  rw [ptReal_mayCoords]
  have e1 : (B.RR hG).gradedMayObjEquiv n (B.oIToMay hG I hV
      (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t))) =
      ⟨gradeOf I, B.oIFiber hG I
        (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t))⟩ :=
    Homeomorph.apply_symm_apply ((B.RR hG).gradedObHomeomorph n hV) _
  have e2 : (ptGData (P := P) (op s)).toGradedTPC.gradedMayObjEquiv n (Mpt I s o) =
      ⟨gradeOf I, ptX I s o, ptC I s o⟩ := Equiv.apply_symm_apply _ _
  rw [e1, e2, oIFiber_mk]
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun u => ?_) (funext fun T => ?_)))
  · exact castHomeo_mkR B s (rI_slot I u) _ t
  · exact Units.ext rfl

end StableAdams.ArithmeticFractureSquare.Coherent
