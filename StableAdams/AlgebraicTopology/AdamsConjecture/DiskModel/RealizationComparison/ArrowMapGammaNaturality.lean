module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.PointEvaluation.PointCategory
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.RowsPointedMaps
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.PointEvaluation.GeneratorMayObject
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Γ-naturality of the realized May arrow map

For a pointed map `d : m → n` and a grading `I`:

* `ucast_hcoord_congr`, **`mayOut_eq`**, `mayArr_eq_of`: in a graded topological permutative category a May arrow
  is determined by its source, its target and its singleton labels (`outCoord_injective`);
* `pushArr_reindexS`: strict permutative functors commute with reindexing of May arrows;
* **`MarrP p`**: the point-level May arrow of a point `p` of `O_I × K_I`, the point evaluation (`ptEv`) of the
  fixed-grading arrow `fixedMorEquiv⁻¹ p`; **`MarrP_gamma`**: `MarrP (p ≫ Φ_d) = reindex (MarrP p)`
  (`fixedMorEquiv_gamma`, `toMor_reindex`);
* **`oIArrM_mk_eq`**: the realized May arrow `oIArrM [s, o, t] (ℓ g)` is the realization at `(s, t)` of
  `MarrP (o, g)` (`oIArrow_src_tgt`, `fixedMorEquiv_symm_src/tgt/lab`, `Mpt_eq_ptEv`);
* **`oIArrM_fdQ`**: `oIArrM (|F_d| y) (ℓ |H_d|(y, g)) = reindex (oIArrM y (ℓ g))`, for every `y ∈ |O_I|`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

section Ext

variable (Q : GradedTPC.{0}) {n : ℕ}

theorem ucast_hcoord_congr {b b' : MayObj Q.toPermCat (Fin (n + 1)) 0} (h : b = b') (T : HigherSubsets n) {k : ℕ}
    (e : Q.ρ b T.1 = k) (e' : Q.ρ b' T.1 = k) : Q.ucast e (Q.hcoord b T) = Q.ucast e' (Q.hcoord b' T) := by
  subst h; rfl

/-- **A May arrow is determined by its source, target and singleton labels.** -/
theorem mayOut_eq {a : MayObj Q.toPermCat (Fin (n + 1)) 0} (f f' : Q.MayOut a) (ht : f.1.tgt = f'.1.tgt)
    (hl : ∀ t, (⟨Q.morGrade (f.1.cv (single t)), Q.label (f.1.cv (single t))⟩ : Σ i, Q.G i) =
      ⟨Q.morGrade (f'.1.cv (single t)), Q.label (f'.1.cv (single t))⟩) : f = f' := by
  apply Q.outCoord_injective a
  refine Prod.ext (funext fun t => ?_) (funext fun T => ?_)
  · have h1 := (Q.sigma_labelAt _ (GradedTPC.morGrade_cv f t)).trans
      ((hl t).trans (Q.sigma_labelAt _ (GradedTPC.morGrade_cv f' t)).symm)
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  · show (Q.hcoord a T)⁻¹ * Q.ucast _ (Q.hcoord f.1.tgt T) = (Q.hcoord a T)⁻¹ * Q.ucast _ (Q.hcoord f'.1.tgt T)
    rw [ucast_hcoord_congr Q ht T _ (GradedTPC.ρ_tgt f' T.1)]

theorem sigma_label_cv_of_coord (f : MayArr Q.toPermCat (Fin (n + 1)) 0) {c : Q.GradedMorCoord n}
    (hc : Q.gradedMayMorEquiv n f = c) (u : {t : Fin (n + 1) // t ≠ 0}) :
    (⟨Q.morGrade (f.cv (single u)), Q.label (f.cv (single u))⟩ : Σ i, Q.G i) = ⟨c.1 u, c.2.2.1 u⟩ := by
  subst hc
  exact (Q.sigma_labelAt _ (GradedTPC.morGrade_cv ⟨f, rfl⟩ u)).symm

theorem mayArr_eq_of {f f' : MayArr Q.toPermCat (Fin (n + 1)) 0} (hs : f.src = f'.src) (ht : f.tgt = f'.tgt)
    (hl : ∀ t, (⟨Q.morGrade (f.cv (single t)), Q.label (f.cv (single t))⟩ : Σ i, Q.G i) =
      ⟨Q.morGrade (f'.cv (single t)), Q.label (f'.cv (single t))⟩) : f = f' :=
  congrArg Subtype.val (mayOut_eq Q ⟨f, rfl⟩ ⟨f', hs.symm⟩ ht hl)

end Ext

section PushReindex

variable {P Q : StableAdams.SectionedFibrationClassification.PermCat.{0}} (F : StableAdams.SectionedFibrationClassification.StrictPermFunctor P Q) {A : Type} [DecidableEq A]
  [Fintype A] {a₀ : A}

/-- Strict permutative functors commute with reindexing of May arrows. -/
theorem pushArr_reindexS {B : Type} [DecidableEq B] (d : A → B) (b₀ : B) (f : MayArr P A a₀) :
    F.pushArr (MayArr.reindex d b₀ f) = MayArr.reindex d b₀ (F.pushArr f) :=
  MayArr.ext_cv (pushObj_reindexObjS F d b₀ _) (pushObj_reindexObjS F d b₀ _) fun _ => rfl

end PushReindex

section Point

variable {P : GradedPermCat (Over SpecC)} {m n : ℕ} (s : SimplexCategoryᵒᵖ)

/-- **The point-level May arrow** of a point of `O_I × K_I`. -/
def MarrP (I : Fin n → ℕ) (p : 𝟙_ (Over SpecC) ⟶ P.OI I s ⊗ P.KI I) :
    MayArr (ptGData P s).toGradedTPC.toPermCat (Fin (n + 1)) 0 :=
  (ptEv P s).pushArr (toMor ((fixedMorEquiv P s (𝟙_ (Over SpecC)) I).symm p).1)

/-- **The point-level Γ-lift on arrows.** -/
theorem MarrP_gamma (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n) (p : 𝟙_ (Over SpecC) ⟶ P.OI I s ⊗ P.KI I) :
    MarrP s (imgGrading I d) (p ≫ Φd P s I d) = MayArr.reindex (ptLift d) 0 (MarrP s I p) := by
  have e : (fixedMorEquiv P s (𝟙_ (Over SpecC)) (imgGrading I d)).symm (p ≫ Φd P s I d) =
      gammaFixedMor P s (𝟙_ (Over SpecC)) I d ((fixedMorEquiv P s (𝟙_ (Over SpecC)) I).symm p) :=
    (Equiv.symm_apply_eq _).2 (fixedMorEquiv_gamma (d := d) _).symm
  unfold MarrP
  rw [e]
  show (ptEv P s).pushArr (toMor (MayMor.reindex d ((fixedMorEquiv P s (𝟙_ (Over SpecC)) I).symm p).1)) = _
  rw [toMor_reindex, pushArr_reindexS]

theorem lift_Fd_Hd (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n) (p : 𝟙_ (Over SpecC) ⟶ P.OI I s ⊗ P.KI I) :
    lift ((p ≫ fst _ _) ≫ Fd P s I d) (p ≫ Hd P s I d) = p ≫ Φd P s I d := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Φd_fst]
  · rw [lift_snd, Hd, Category.assoc]

end Point

variable {P : GradedPermCat (Over SpecC)} [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (B : BlockPres P) (hG : GroupConds P)

section Mk

variable {n : ℕ} (I : Fin n → ℕ) (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

set_option maxRecDepth 8000 in
/-- **The realized May arrow of a generator is the realization of its point-level May arrow.** -/
theorem oIArrM_mk_eq (s : SimplexCategory) (o : Pt (P.OIS I (op s) Finset.univ).hom) (g : Pt (P.KI I).hom)
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    oIArrM B hG hV (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t))
        (ptLabHomeo B hG I g) =
      ((ptRealGF B hG s t).F.mayMap (Fin (n + 1)) 0).morMap (MarrP (op s) I (lift (ptE _ o) (ptE _ g))) := by
  obtain ⟨hs, ht⟩ := oIArrow_src_tgt B hG hV s o g t
  apply mayArr_eq_of
  · refine hs.trans ?_
    refine (oIToMay_mk_eq B hG I s hV o t).trans ?_
    show _ = ((ptRealGF B hG s t).F.mayMap (Fin (n + 1)) 0).obMap ((ptEv P (op s)).pushObj
      (toMayObj ((fixedMorEquiv P (op s) (𝟙_ (Over SpecC)) I).symm (lift (ptE _ o) (ptE _ g))).1.src))
    rw [fixedMorEquiv_symm_src, lift_fst, ← Mpt_eq_ptEv]
  · refine ht.trans ?_
    refine (oIToMay_mk_eq B hG I s hV _ t).trans ?_
    show _ = ((ptRealGF B hG s t).F.mayMap (Fin (n + 1)) 0).obMap ((ptEv P (op s)).pushObj
      (toMayObj ((fixedMorEquiv P (op s) (𝟙_ (Over SpecC)) I).symm (lift (ptE _ o) (ptE _ g))).1.tgt))
    have hp : lift (ptE _ o) (ptE _ g) ≫ P.actMap I (op s) Finset.univ = ptE _ (actOI (op s) o g) :=
      (ptE_symm_apply _).symm
    rw [fixedMorEquiv_symm_tgt, hp, ← Mpt_eq_ptEv]
  · intro u
    have hc : (B.RR hG).gradedMayMorEquiv n (oIArrM B hG hV (WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t)) (ptLabHomeo B hG I g)) =
        ⟨gradeOf I, (B.oIFiber hG I (WithGeneratedByTopology.equiv.symm
          (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t)), ptLabHomeo B hG I g)⟩ :=
      ((B.RR hG).gradedMorHomeomorph n hV).apply_symm_apply _
    refine (sigma_label_cv_of_coord (B.RR hG) _ hc u).trans ?_
    refine Eq.trans ?_ ((ptRealGF B hG s t).sigma_label_morMap _).symm
    have hm : (⟨(ptGData P (op s)).toGradedTPC.morGrade (ptEvMor (op s)
          (((fixedMorEquiv P (op s) (𝟙_ (Over SpecC)) I).symm (lift (ptE _ o) (ptE _ g))).1.hom.α (down (single u)))),
        (ptGData P (op s)).toGradedTPC.label (ptEvMor (op s)
          (((fixedMorEquiv P (op s) (𝟙_ (Over SpecC)) I).symm (lift (ptE _ o) (ptE _ g))).1.hom.α (down (single u))))⟩ :
          Σ i, P.GP i) = ⟨I (predE n u), (ptE _).symm (ptE _ g ≫ P.gc I (predE n u))⟩ := by
      rw [down_single, fixedMorEquiv_symm_lab, ptEvMor_rkM]
      refine congrArg (Sigma.mk (I (predE n u))) ?_
      change (ptE _).symm (lift _ (((lift (ptE _ o) (ptE _ g) ≫ snd _ _) ≫ fst _ _) ≫ finπ _ (predE n u)) ≫
        snd _ _) = _
      rw [lift_snd, lift_snd, Category.assoc]
    refine Eq.trans ?_ hm.symm
    show (⟨gradeOf I u, gSlot g u⟩ : Σ i, P.GP i) = _
    rw [gSlot, kiPt_fst]
    rfl

end Mk

section Gamma

variable {m n : ℕ} (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)
  (hVm : ∀ (f : {t : Fin (m + 1) // t ≠ 0} → ℕ) (T : HigherSubsets m),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hVn : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

set_option maxRecDepth 8000 in
/-- **The realized May arrow map intertwines `(|F_d|, |H_d|)` with May reindexing.** -/
theorem oIArrM_fdQ (y : OIQ P I) (g : Pt (P.KI I).hom) :
    oIArrM B hG hVn (fdQ I d y) (ptLabHomeo B hG (imgGrading I d) (hdQ B I d y g)) =
      MayArr.reindex (ptLift d) 0 (oIArrM B hG hVm y (ptLabHomeo B hG I g)) := by
  induction y using StableAdams.ConnectiveComplexKTheory.TopReal.qk_induction with
  | h s o t =>
  have ho : ptFunctor.map (Fd P (op s) I d) o = (ptE _).symm (ptE _ o ≫ Fd P (op s) I d) :=
    (ptE _).injective (by erw [ptFunctor_map_pt, Equiv.apply_symm_apply])
  erw [hdQ_mk B I d s o t g]
  change oIArrM B hG hVn (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk
      (Z := anSO (OIsimp P (imgGrading I d) Finset.univ)) s (ptFunctor.map (Fd P (op s) I d) o) t)) _ = _
  rw [ho]
  refine (oIArrM_mk_eq B hG (imgGrading I d) hVn s _ _ t).trans ?_
  refine Eq.trans ?_ (congrArg (MayArr.reindex (ptLift d) 0) (oIArrM_mk_eq B hG I hVm s o g t)).symm
  have hp : lift (ptE _ ((ptE _).symm (ptE _ o ≫ Fd P (op s) I d)))
      (ptE _ ((ptE _).symm (lift (ptE _ o) (ptE _ g) ≫ Hd P (op s) I d))) =
      lift (ptE _ o) (ptE _ g) ≫ Φd P (op s) I d := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (lift_Fd_Hd (op s) I d _)
    exact congrArg (fun x => lift (x ≫ Fd P (op s) I d) (lift (ptE _ o) (ptE _ g) ≫ Hd P (op s) I d))
      (lift_fst _ _).symm
  refine (congrArg (fun q => ((ptRealGF B hG s t).F.mayMap (Fin (n + 1)) 0).morMap (MarrP (op s) (imgGrading I d) q))
    hp).trans ?_
  refine (congrArg ((ptRealGF B hG s t).F.mayMap (Fin (n + 1)) 0).morMap (MarrP_gamma (op s) I d _)).trans ?_
  exact pushArr_reindexS (ptRealGF B hG s t).F.toStrictPerm (ptLift d) 0 _

end Gamma

end StableAdams.ArithmeticFractureSquare.Coherent
