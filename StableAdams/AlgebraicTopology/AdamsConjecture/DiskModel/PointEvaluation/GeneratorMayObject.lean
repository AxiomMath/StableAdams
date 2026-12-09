module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.CoendGenerator
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.PointEvaluation.PointCategory
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.IteratedComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.Naturality
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparisonReindex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The point-level May object of a generator is the point evaluation of its fixed-grading May object

For a coend generator `o` (an analytic point of `O_I` in simplex `s`), the point-level May object `Mpt o`
(defined by the graded coordinates `(gradeOf I, ptX o, ptC o)`) is the point evaluation `ptEv` of
the May object `fixedObEquiv⁻¹ o` (`fixedObEquiv`, transported by `toMayObj`):

* `itVal_pushObjS`, `gammaApp_pushObjS`: strict permutative functors commute with iterated comparisons;
* `fixedOb_γ`: the comparisons of `fixedObEquiv⁻¹ o` are the inverses of the comparison arrows `cArr o A`
  (`γ_toOb`, `extE`); its singletons are given by `fixedOb_sing`;
* `ptEv_invM_label`: the point evaluation of the inverse of a rank arrow has the inverse label;
* **`Mpt_eq_ptEv`**: `Mpt o = ptEv.pushObj (toMayObj (fixedObEquiv⁻¹ (ptE o)))`, by
  `gradedObCoord_ext` and `sigma_hcoord`, `gammaApp_toMayObj`, and the coordinate projections
  `oiPtHomeo_fst`, `oiPtHomeo_snd` against `OIEquiv`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.AlgebraMay Opposite StableAdams.AlgebraicPermutativeCategories.StrictPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

section Push

variable {P Q : StableAdams.SectionedFibrationClassification.PermCat.{0}} (F : StableAdams.SectionedFibrationClassification.StrictPermFunctor P Q) {A : Type} [DecidableEq A]
  {a₀ : A}

/-- Strict permutative functors commute with iterated comparisons. -/
theorem itVal_pushObjS (a : MayObj P A a₀) :
    ∀ (l : List {s : A // s ≠ a₀}) (h : l.Nodup), itVal (F.pushObj a) l h = F.morMap (itVal a l h)
  | [], h => by
    rw [itVal_nil, itVal_nil, F.morMap_ident]
    rfl
  | s :: l, h => by
    rw [itVal_cons, itVal_cons, F.morMap_comp]
    exact ArrowCat.comp_congr Q.toArrowCat rfl
      (by rw [F.morMap_tensor, F.morMap_ident, itVal_pushObjS a l]; rfl) _

theorem gammaApp_pushObjS [LinearOrder A] (a : MayObj P A a₀) (S : RigidSubset A a₀) :
    ((gammaApp (F.pushObj a) S : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      F.morMap ((gammaApp a S : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  rw [gammaApp_val, gammaApp_val, itVal_pushObjS]

end Push

section Fixed

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {n : ℕ}
  {I : Fin n → ℕ}

/-- The comparisons of the fixed-grading May object of `o` are the inverse comparison arrows. -/
theorem fixedOb_γ (o : T ⟶ P.OI I s) (A : BigSub n) :
    ((fixedObEquiv P s T I).symm o).1.γ A.1 = (P.PC s T).invM (cArr o A).1 := by
  rw [fixedObEquiv_symm_val, MayCoord.γ_toOb]
  show (P.PC s T).invM (extE _ _ A.1) = _
  rw [extE, dite_eq_left_of_eq_true (eq_true A.2)]

end Fixed

variable {P : GradedPermCat (Over SpecC)} (s : SimplexCategoryᵒᵖ)

theorem heq_one_eq {G : ℕ → Type} [∀ i, One (G i)] {i j : ℕ} (h : i = j) {x : G i}
    (hx : HEq x (1 : G j)) : x = 1 := by
  subst h; exact eq_of_heq hx

/-- **The point evaluation of the inverse of a rank arrow has the inverse label.** -/
theorem ptEv_invM_label (f : (P.PC s (𝟙_ (Over SpecC))).Mor) (hf : (P.PC s (𝟙_ (Over SpecC))).IsIsoMor f)
    {r : ℕ} (z : 𝟙_ (Over SpecC) ⟶ P.Ms s r) (hfz : f = rkM r z) :
    (⟨(ptEvMor s ((P.PC s (𝟙_ (Over SpecC))).invM f)).1,
        GradedTopData.mg (ptEvMor s ((P.PC s (𝟙_ (Over SpecC))).invM f))⟩ : Σ i, P.GP i) =
      ⟨r, ((ptE _).symm (z ≫ snd _ _))⁻¹⟩ := by
  have e1 : (P.PC s (𝟙_ (Over SpecC))).tgt ((P.PC s (𝟙_ (Over SpecC))).invM f) =
      (P.PC s (𝟙_ (Over SpecC))).src f := tgt_invM hf
  have e2 := invM_cmp hf
  rw [cmp_eq e1] at e2
  have e3 := ((ptEv P s).morMap_comp _ _ e1).symm.trans
    ((congrArg (ptEv P s).morMap e2).trans ((ptEv P s).morMap_ident _))
  obtain ⟨i, x, g, hm⟩ := GradedTopData.exists_mkM (ptEvMor s ((P.PC s (𝟙_ (Over SpecC))).invM f))
  have hfm : ptEvMor s f = (ptGData P s).mkM r ((ptE _).symm (z ≫ fst _ _)) ((ptE _).symm (z ≫ snd _ _)) := by
    rw [hfz]; exact ptEvMor_rkM s z
  have hc : (ptGData P s).tgt (ptEvMor s ((P.PC s (𝟙_ (Over SpecC))).invM f)) =
      (ptGData P s).src (ptEvMor s f) := by
    have := (ptEv P s).tgt_morMap ((P.PC s (𝟙_ (Over SpecC))).invM f)
    have h2 := (ptEv P s).src_morMap f
    exact this.trans ((congrArg (ptEvOb s) e1).trans h2.symm)
  have hir : i = r := by
    rw [hm, hfm] at hc
    exact congrArg Sigma.fst hc
  subst hir
  have e4 := (comp_of_eq s hm hfm _).symm.trans e3
  have e5 := congrArg (fun m : (ptGData P s).Mor => (⟨m.1, GradedTopData.mg m⟩ : Σ i, P.GP i)) e4
  obtain ⟨hr, hh⟩ := Sigma.mk.inj_iff.1 e5
  have hg : (show P.GP i from g) * (ptE _).symm (z ≫ snd _ _) = 1 := heq_one_eq (G := P.GP) hr hh
  rw [hm]
  show (⟨i, g⟩ : Σ i, P.GP i) = _
  rw [eq_inv_of_mul_eq_one_left hg]

section Coord

variable {P : GradedPermCat (Over SpecC)} {n : ℕ} (I : Fin n → ℕ) (s : SimplexCategory)

theorem sigma_castX {a b : ℕ} (h : a = b) (x : P.XP a (op s)) :
    (⟨b, cast (congrArg (fun r => P.XP r (op s)) h) x⟩ : Σ i, P.XP i (op s)) = ⟨a, x⟩ := by
  subst h; rfl

theorem sigma_castG_inv {a b : ℕ} (h : a = b) (x : P.GP a) :
    (⟨b, (cast (congrArg P.GP h) x)⁻¹⟩ : Σ i, P.GP i) = ⟨a, x⁻¹⟩ := by
  subst h; rfl

theorem sigma_eqToHomG_inv {a b : ℕ} (h : a = b) (e : P.G a = P.G b) (u : 𝟙_ (Over SpecC) ⟶ P.G a) :
    (⟨b, ((ptE _).symm (u ≫ eqToHom e))⁻¹⟩ : Σ i, P.GP i) = ⟨a, ((ptE _).symm u)⁻¹⟩ := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

theorem xc_castX_congr (o' : 𝟙_ (Over SpecC) ⟶ P.OIS I (op s) Finset.univ)
    {j j' : Fin (Finset.univ : Finset (Fin n)).card} (hj : j = j') {u : Fin n}
    (e : sEnum Finset.univ j = u) (e' : sEnum Finset.univ j' = u) :
    o' ≫ P.xc I (op s) Finset.univ j ≫ P.castX I (op s) e = o' ≫ P.xc I (op s) Finset.univ j' ≫ P.castX I (op s) e' := by
  subst hj; rfl

theorem sigma_xc_castX (o' : 𝟙_ (Over SpecC) ⟶ P.OIS I (op s) Finset.univ)
    (j : Fin (Finset.univ : Finset (Fin n)).card) {u : Fin n} (e : sEnum Finset.univ j = u) :
    (⟨I u, (ptE _).symm (o' ≫ P.xc I (op s) Finset.univ j ≫ P.castX I (op s) e)⟩ : Σ i, P.XP i (op s)) =
      ⟨I (sEnum Finset.univ j), (ptE _).symm (o' ≫ P.xc I (op s) Finset.univ j)⟩ := by
  subst e
  rw [show P.castX I (op s) (rfl : sEnum Finset.univ j = sEnum Finset.univ j) = 𝟙 _ from eqToHom_refl _ _,
    Category.comp_id]

theorem sEnum_blockSlot_symm (t : {t : Fin (n + 1) // t ≠ 0}) :
    sEnum Finset.univ ((blockSlot n).symm t) = predE n t := by
  rw [sEnum_univ]
  exact Fin.ext rfl

theorem down_higher (T : HigherSubsets n) : down T.1 = (ofHigher T).1 := by
  ext i
  simp [mem_down, ofHigher]

/-- **The point-level May object of a generator is the point evaluation of its fixed-grading May object.** -/
theorem Mpt_eq_ptEv (o : Pt (P.OIS I (op s) Finset.univ).hom) :
    Mpt I s o = (ptEv P (op s)).pushObj
      (toMayObj ((fixedObEquiv P (op s) (𝟙_ (Over SpecC)) I).symm (ptE _ o)).1) := by
  apply ((ptGData P (op s)).toGradedTPC.gradedMayObjEquiv n).injective
  refine (Equiv.apply_symm_apply ((ptGData P (op s)).toGradedTPC.gradedMayObjEquiv n)
    (⟨gradeOf I, ptX I s o, ptC I s o⟩ : (ptGData P (op s)).toGradedTPC.GradedObCoord n)).trans ?_
  symm
  refine GradedTPC.gradedObCoord_ext (fun t => ?_) (fun T => ?_)
  · change ptEvOb (op s) (((fixedObEquiv P (op s) (𝟙_ (Over SpecC)) I).symm (ptE _ o)).1.a (down (single t))) =
      (⟨gradeOf I t, ptX I s o t⟩ : Σ i, P.XP i (op s))
    rw [down_single, fixedOb_sing, ptEvOb_rkO]
    refine Eq.trans ?_ (sigma_castX s (rI_slot I t) _).symm
    rw [oiPtHomeo_snd]
    have hk := sEnum_blockSlot_symm t
    refine Eq.trans ?_ (sigma_xc_castX I s (ptE _ o) _ hk)
    have hidx : idx (Finset.mem_univ (predE n t)) = (blockSlot n).symm t :=
      (Finset.orderEmbOfFin (Finset.univ : Finset (Fin n)) rfl).injective ((sEnum_idx _).trans hk.symm)
    exact congrArg (fun y => (⟨I (predE n t), (ptE _).symm y⟩ : Σ i, P.XP i (op s)))
      (xc_castX_congr I s (ptE _ o) hidx (sEnum_idx _) hk)
  · apply GradedTPC.sigma_units_of_inv
    refine ((ptGData P (op s)).toGradedTPC.sigma_hcoord _ T).trans ?_
    rw [gammaApp_pushObjS, gammaApp_toMayObj, down_higher T, fixedOb_γ (A := ofHigher T)]
    refine (ptEv_invM_label (op s) _ (P.isIso_pointW _) _ (cArr_val _ _)).trans ?_
    rw [lift_snd]
    have hc : cOf (ptE _ o) (ofHigher T) ≫ eqToHom (congrArg P.G (lr_sl I (ofHigher T).1).symm) =
        (ptE _ o ≫ P.cc I (op s) Finset.univ ≫ finπ _ ((compEnum n).symm (ofHigher T))) ≫
          eqToHom ((congrArg (fun A : CompSub n => P.G (muI I A.1)) ((compEnum n).apply_symm_apply _)).trans
            (congrArg P.G (lr_sl I (ofHigher T).1).symm)) := by
      show ((ptE _ o ≫ P.cc I (op s) Finset.univ ≫ finπ _ ((compEnum n).symm (ofHigher T)) ≫ eqToHom _) ≫ _) = _
      simp only [Category.assoc, eqToHom_trans]
    rw [hc, sigma_eqToHomG_inv (((congrArg (fun A : CompSub n => muI I A.1)
      ((compEnum n).apply_symm_apply _))).trans (lr_sl I (ofHigher T).1).symm)]
    refine Eq.trans ?_ (sigma_castG_inv (muI_slot I T) _).symm
    rw [oiPtHomeo_fst]
    rfl

end Coord

section PushReindex

variable {P Q : StableAdams.SectionedFibrationClassification.PermCat.{0}} (F : StableAdams.SectionedFibrationClassification.StrictPermFunctor P Q) {A : Type} [DecidableEq A]
  {a₀ : A}

/-- Strict permutative functors commute with reindexing along pointed maps. -/
theorem pushObj_reindexObjS [Fintype A] {B : Type} [DecidableEq B] (d : A → B) (b₀ : B) (a : MayObj P A a₀) :
    F.pushObj (MayObj.reindexObj d b₀ a) = MayObj.reindexObj d b₀ (F.pushObj a) :=
  MayObj.ext_val (fun _ => rfl) fun S T h => by
    rw [StableAdams.SectionedFibrationClassification.StrictPermFunctor.pushObj_cmpVal, reindexObj_cmpVal', reindexObj_cmpVal']
    rfl

end PushReindex

section Gamma

variable {P : GradedPermCat (Over SpecC)} {m n : ℕ} (I : Fin m → ℕ) (s : SimplexCategory) (d : PtMap m n)

/-- **The Γ-lift at point level**: the point-level May object of `o ≫ F_d` is the reindexing of that of `o`. -/
theorem Mpt_gamma (o : Pt (P.OIS I (op s) Finset.univ).hom) :
    Mpt (imgGrading I d) s ((ptE _).symm (ptE _ o ≫ Fd P (op s) I d)) =
      MayObj.reindexObj (ptLift d) 0 (Mpt I s o) := by
  rw [Mpt_eq_ptEv, Mpt_eq_ptEv, ptE_symm_apply]
  have e : (fixedObEquiv P (op s) (𝟙_ (Over SpecC)) (imgGrading I d)).symm (ptE _ o ≫ Fd P (op s) I d) =
      gammaFixedOb P (op s) (𝟙_ (Over SpecC)) I d ((fixedObEquiv P (op s) (𝟙_ (Over SpecC)) I).symm (ptE _ o)) :=
    (Equiv.symm_apply_eq _).2 (fixedObEquiv_gamma (d := d) _).symm
  rw [e]
  show (ptEv P (op s)).pushObj (toMayObj (((fixedObEquiv P (op s) (𝟙_ (Over SpecC)) I).symm (ptE _ o)).1.reindex d)) = _
  rw [toMayObj_reindex, pushObj_reindexObjS]

end Gamma

end StableAdams.ArithmeticFractureSquare.Coherent
