module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.NerveStrings
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.InternalFunctor
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Homotopy.Cofibration.PointClosedHEP
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic label-group bridge and the sphere unit HEP

For a block presentation over `Spec ℂ` with group conditions:

* `slotHomeo`, **`labHomeo : KC ≃ₜ G_J`** (= `MJ B hG I`). It is built from the actual label
  coordinates: slot reindexing, `compHomeo` (`unitsVHomeo` on every comparison factor) and
  `kprodHomeo`. `labHomeo_apply` shows it is literally `labC`. Also `labHomeo_one`, `labHomeo_mul`.
* `kiPt_mul`, `kiPt_one`: `kiPt : Pt(K_I) ≃ₜ KC` is a group isomorphism. Hence
  **`ptLabHomeo : Pt(K_I) ≃ₜ G_J`**, `ptLabHomeo_mul/_one`, `ptLabMulEquiv`.
* Analytic points: `ptE_prefixProd` computes the points of a prefix product, and `ptE_actOI`
  identifies the analytic action on points with the scheme state `stateOf` at `T = Spec ℂ`.
* Unit HEP: `pointHEP_KC`, **`isClosedHEP_one_MJ`** (`PointHEP.of_homeomorph`,
  `PointHEP.isClosedHEP`, `EuclidPiece.pi/prod`). This applies whenever every analytic group is a
  Euclidean piece. `euclid_EN` and `euclid_DGL` cover the `(E, N)` and `(D, GL)` models:
  `euclidPiece_N`/`euclidPiece_gl` (the inputs of `sphere_analytic_group_units_cofibrant`) in
  positive rank, and the terminal group in rank zero.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.ConnectiveComplexKTheory.Graded MonObj

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

/-- Singleton labels in the slots. -/
def slotHomeo : (∀ t : Fin n, P.GP (I t)) ≃ₜ ∀ t : {t : Fin (n + 1) // t ≠ 0}, P.GP (gradeOf I t) :=
  (Homeomorph.piCongrLeft (Y := fun t : Fin n => P.GP (I t)) (slotEquiv n).symm).symm

theorem cg_KC : UCompactlyGeneratedSpace.{0} (KH (P := P) I × ∀ t : Fin n, P.GP (I t)) := by
  haveI := StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_of_locallyCompact.{0} (KH (P := P) I × ∀ t : Fin n, P.GP (I t))
  infer_instance

/-- **The analytic label group bridge** `KC = Pt(K_I)-coordinates ≃ₜ G_J = MJ` (`compHomeo`,
`kprodHomeo`, `unitsVHomeo`, slot reindexing). -/
def labHomeo : KC P I ≃ₜ MJ B hG I :=
  haveI := cg_KC (P := P) I
  ((Homeomorph.prodComm _ _).trans (kspaceHomeomorph _).symm).trans
    (kprodHomeo _ _ (slotHomeo I) (compHomeo hG I))

/-- It is the label map `labC`. -/
theorem labHomeo_apply (k : KC P I) : labHomeo B hG I k = labC hG k := rfl

theorem labHomeo_one : labHomeo B hG I 1 = 1 := by
  rw [labHomeo_apply, labC_one]; rfl

theorem labHomeo_mul (k k' : KC P I) : labHomeo B hG I (k * k') = labHomeo B hG I k * labHomeo B hG I k' := by
  rw [labHomeo_apply, labHomeo_apply, labHomeo_apply, labC_mul]; rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
/-- `kiPt` is a group isomorphism `Pt(K_I) ≅ (∏ₜ G_{i_t}(ℂ)) × H_I(ℂ)`. -/
theorem kiPt_mul (g h : Pt (P.KI I).hom) : kiPt I (g * h) = kiPt I g * kiPt I h := by
  refine Prod.ext (funext fun t => ?_) (funext fun k => ?_)
  · change (kiPt I (g * h)).1 t = (kiPt I g).1 t * (kiPt I h).1 t
    rw [kiPt_fst, kiPt_fst, kiPt_fst]
    apply (ptE _).injective
    rw [Equiv.apply_symm_apply, ptHomEquiv_mul, ptHomEquiv_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [gc, ← Category.assoc, MonObj.mul_comp, mul_finπ]
  · change (kiPt I (g * h)).2 k = (kiPt I g).2 k * (kiPt I h).2 k
    rw [kiPt_snd, kiPt_snd, kiPt_snd]
    apply (ptE _).injective
    rw [Equiv.apply_symm_apply, ptHomEquiv_mul, ptHomEquiv_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [hc, ← Category.assoc, MonObj.mul_comp, mul_finπ]

/-- **The full analytic label bridge** `Pt(K_I) ≃ₜ G_J`, a homeomorphism and a group isomorphism
(`kiPt` then `labHomeo`). -/
def ptLabHomeo : Pt (P.KI I).hom ≃ₜ MJ B hG I := (kiPt I).trans (labHomeo B hG I)

theorem ptLabHomeo_apply (g : Pt (P.KI I).hom) : ptLabHomeo B hG I g = labC hG (kiPt I g) := rfl

theorem ptLabHomeo_mul (g h : Pt (P.KI I).hom) :
    ptLabHomeo B hG I (g * h) = ptLabHomeo B hG I g * ptLabHomeo B hG I h := by
  rw [ptLabHomeo, Homeomorph.trans_apply, kiPt_mul, labHomeo_mul]; rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem kiPt_one : kiPt I (1 : Pt (P.KI I).hom) = 1 := by
  have h := kiPt_mul I (1 : Pt (P.KI I).hom) 1
  rw [_root_.mul_one] at h
  exact left_eq_mul.1 h

theorem ptLabHomeo_one : ptLabHomeo B hG I 1 = 1 := by
  rw [ptLabHomeo, Homeomorph.trans_apply, kiPt_one, labHomeo_one]

/-- `Pt(K_I) ≃* G_J`. -/
def ptLabMulEquiv : Pt (P.KI I).hom ≃* MJ B hG I where
  toEquiv := (ptLabHomeo B hG I).toEquiv
  map_mul' := ptLabHomeo_mul B hG I

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem ptE_prefixProd {G : Over SpecC} [CategoryTheory.GrpObj G] {r : ℕ} (g : Fin r → Pt G.hom) (m : Fin (r + 1)) :
    ptE G (prefixProd g m) = prefixProd (fun k => ptE G (g k)) m := by
  induction m using Fin.induction with
  | zero => rw [prefixProd_zero, prefixProd_zero, ptHomEquiv_one]
  | succ k ih => rw [prefixProd_succ, prefixProd_succ, ptHomEquiv_mul, ih]

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
/-- The analytic action on points is the scheme state `stateOf` at `T = Spec ℂ`. -/
theorem ptE_actOI {s : SimplexCategoryᵒᵖ} (o : Pt (P.OIS I s Finset.univ).hom) (g : Pt (P.KI I).hom) :
    ptE _ (actOI s o g) = stateOf P s I (ptE _ o) (ptE _ g) := Equiv.apply_symm_apply _ _

variable (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

theorem euclidPiece_subsingleton {X : Type} [TopologicalSpace X] [Subsingleton X] (x : X) : EuclidPiece X x := by
  haveI : Unique X := uniqueOfSubsingleton x
  exact EuclidPiece.of_isOpenEmbedding (Homeomorph.homeomorphOfUnique X (Fin 0 → ℝ)).isOpenEmbedding x

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)] in
/-- If every analytic group is a Euclidean piece, the unit of `KC` is a closed cofibration. -/
theorem pointHEP_KC (h : ∀ i (g : P.GP i), EuclidPiece (P.GP i) g) : PointHEP.{0} (KC P I) 1 :=
  (EuclidPiece.prod (EuclidPiece.pi fun _ => h _ _) (EuclidPiece.pi fun _ => h _ _)).pointHEP

/-- **The unit of `G_J` is a closed HEP inclusion**, transported along the actual label bridge. -/
theorem isClosedHEP_one_MJ (h : ∀ i (g : P.GP i), EuclidPiece (P.GP i) g) :
    StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{0} ({1} : Set (MJ B hG I)) := by
  refine PointHEP.isClosedHEP (PointHEP.of_homeomorph (labHomeo B hG I).symm ?_)
  have e : (labHomeo B hG I).symm 1 = 1 := by rw [Homeomorph.symm_apply_eq, labHomeo_one]
  rw [e]
  exact pointHEP_KC I h

theorem euclid_EN (i : ℕ) (g : PEN.GP i) : EuclidPiece (PEN.GP i) g := by
  cases i with
  | zero => haveI := BlockPres.subsingleton_GP_zero (P := PEN); exact euclidPiece_subsingleton g
  | succ m => exact euclidPiece_N (m + 1) g

theorem euclid_DGL (i : ℕ) (g : PDGL.GP i) : EuclidPiece (PDGL.GP i) g := by
  cases i with
  | zero => haveI := BlockPres.subsingleton_GP_zero (P := PDGL); exact euclidPiece_subsingleton g
  | succ m => exact euclidPiece_gl (m + 1) g

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
