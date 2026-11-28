module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.MayCocycle.SectionCocycle
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Map
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.SectionLiftComposition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Composition of the actual corrected coefficients

* `gradedMapTo f I K hK`: the graded map `I → K` underlying `f` for any target grade `K` with `f_* I = K`;
* `vecCastF`: transport of rigid sections along an equality of grades; `sectionA_mapTo`;
* **`actualMayA_comp`**: the actual sectionwise block map composes,
  `A_{e, D_d h}(S) (A_{d,h}(e^*S) v) = A_{d e, h}(S) v` (transported along `push_comp` and `pullback_comp`);
* `secCast`, `peCast` and their evaluation/cancellation lemmas; `structural_supp`;
* `actualMayA_id`, **`correctedPE_id`**: the identity laws;
* **`correctedPE_comp`**: the actual corrected coefficients compose,
  `Q_e(D_d h, Q_d(h, p)) = Q_{d e}(h, p)` (transported along `push_comp`), with no hypothesis.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.MaySectionCocycle

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (X : SmashPow.PtSSet.{u})

/-- The graded map underlying `f` for an arbitrary target grade `K = f_* I`. -/
def gradedMapTo {m n : ℕ} (f : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (K : Vec n)
    (hK : MonoidGamma.push f I = K) : gradedObject I ⟶ gradedObject K :=
  ⟨f.toFun, f.map_zero, by subst hK; rfl⟩

/-- Transport of rigid-section points along an equality of grades. -/
def vecCastF {k : ℕ} {K K' : Vec k} (hK : K' = K) (S : RS k) :
    Fobj (factors X K') S → Fobj (factors X K) S := fun v => hK ▸ v

theorem sectionA_mapTo {m n : ℕ} (f : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (K : Vec n)
    (hK : MonoidGamma.push f I = K) (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) (S : RS n)
    (v : Fobj (factors X I) (pullback f.toFun 0 S)) :
    sectionA X (gradedMapTo f I K hK) h S v = vecCastF X hK S (sectionA X (gradedMap f I) h S v) := by
  subst hK
  rfl

/-- **The actual sectionwise block maps compose.** -/
theorem actualMayA_comp {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k) (I : Vec m)
    (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) (S : RS k)
    (v : Fobj (factors X I) (sourceSupport (d ≫ e) S)) :
    actualMayA X e (MonoidGamma.push d I)
        (higherReindex (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I) h) S
        (actualMayA X d I h (sourceSupport e S)
          (sectionCast X I (pullback_comp (d := d.toFun) e.toFun e.map_zero S) v)) =
      vecCastF X (MonoidGamma.push_comp d e I) S (actualMayA X (d ≫ e) I h S v) := by
  have h1 := sectionA_comp X (gradedMap d I) (gradedMap e (MonoidGamma.push d I)) h S v
  have h2 := sectionA_mapTo X (d ≫ e) I _ (MonoidGamma.push_comp d e I) h S v
  have h3 := sectionA_actualMayA X (d ≫ e) I h S v
  have h4 := sectionA_actualMayA X d I h (sourceSupport e S)
    (sectionCast X I (pullback_comp (d := d.toFun) e.toFun e.map_zero S) v)
  have h5 := sectionA_actualMayA X e (MonoidGamma.push d I)
    (higherReindex (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
      (mayGrade_push d I) h) S
    (actualMayA X d I h (sourceSupport e S) (sectionCast X I (pullback_comp (d := d.toFun) e.toFun e.map_zero S) v))
  refine h5.symm.trans ?_
  refine (congrArg (sectionA X (gradedMap e (MonoidGamma.push d I)) _ S) h4.symm).trans ?_
  refine h1.trans (h2.trans ?_)
  exact congrArg (vecCastF X (MonoidGamma.push_comp d e I) S) h3

section Coefficients

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (hA : StableAdams.SectionedSmashFibration.SectionedGammaSpace.IsSectioned X A)

theorem vecCastF_symm {k : ℕ} {K K' : Vec k} (hK : K' = K) (S : RS k) (y : Fobj (factors X K) S) :
    vecCastF X hK S (vecCastF X hK.symm S y) = y := by
  subst hK; rfl

theorem sectionCast_symm {m : ℕ} (I : Vec m) {S T : RS m} (h : S = T) (v : Fobj (factors X I) T) :
    sectionCast X I h (sectionCast X I h.symm v) = v := by
  subst h; rfl

/-- Transport of section values along an equality of grades. -/
def secCast {k : ℕ} {K K' : Vec k} (hK : K' = K) (S : RS k) :
    (sections A.X k K').obj S → (sections A.X k K).obj S := fun x => hK ▸ x

/-- Transport of moving points along an equality of grades. -/
def peCast {k : ℕ} {K K' : Vec k} (hK : K' = K) :
    PE (factors X K') (sections A.X k K') → PE (factors X K) (sections A.X k K) := fun q => hK ▸ q

theorem peCast_apply {k : ℕ} {K K' : Vec k} (hK : K' = K) (q : PE (factors X K') (sections A.X k K'))
    (S : RS k) (y : Fobj (factors X K) S) :
    (nat (PtoNE _ _ (peCast A X hK q))).val S y =
      secCast A hK S ((nat (PtoNE _ _ q)).val S (vecCastF X hK.symm S y)) := by
  subst hK; rfl

theorem toTop_eqToHom_apply {k : ℕ} {K K' : Vec k} (hK : K' = K) (S : RS k) (x : (sections A.X k K').obj S) :
    (SSet.toTop.map (eqToHom (congrArg (fun J => (A.X.sec k J).obj S) hK))).hom x = secCast A hK S x := by
  subst hK
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- Structural maps out of equal supports agree. -/
theorem structural_supp {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) {U U' : RS m} (hU : U = U')
    (V : RS n) (h : (imageRS d I U).carrier ⊆ V.carrier) (h' : (imageRS d I U').carrier ⊆ V.carrier)
    (p : PE (factors X I) (sections A.X m I)) (v : Fobj (factors X I) U) :
    structural A.X d I U' V h' ((nat (PtoNE _ _ p)).val U' (sectionCast X I hU v)) =
      structural A.X d I U V h ((nat (PtoNE _ _ p)).val U v) := by
  subst hU; rfl

/-- **The actual corrected coefficients compose.** -/
theorem correctedPE_comp {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k) (I : Vec m)
    (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) (p : PE (factors X I) (sections A.X m I)) :
    correctedPE A X hA e (MonoidGamma.push d I)
        (higherReindex (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I) h)
        (correctedPE A X hA d I h p) =
      peCast A X (MonoidGamma.push_comp d e I) (correctedPE A X hA (d ≫ e) I h p) := by
  apply pe_ext A X
  intro S y
  obtain ⟨w, rfl⟩ := actualMayA_surjective X e (MonoidGamma.push d I)
    (higherReindex (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
      (mayGrade_push d I) h) S y
  obtain ⟨v0, rfl⟩ := actualMayA_surjective X d I h (sourceSupport e S) w
  have pbc : sourceSupport (d ≫ e) S = sourceSupport d (sourceSupport e S) :=
    pullback_comp (d := d.toFun) e.toFun e.map_zero S
  set v := sectionCast X I pbc.symm v0 with hvdef
  have hv : sectionCast X I pbc v = v0 := sectionCast_symm X I pbc v0
  -- left side: two corrected steps
  have l1 := correctedPE_actualMayA A X hA e (MonoidGamma.push d I)
    (higherReindex (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
      (mayGrade_push d I) h) (correctedPE A X hA d I h p) S (actualMayA X d I h (sourceSupport e S) v0)
  have l2 := correctedPE_actualMayA A X hA d I h p (sourceSupport e S) v0
  -- right side: the composite step
  have r0 : actualMayA X e (MonoidGamma.push d I)
      (higherReindex (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
        (mayGrade_push d I) h) S (actualMayA X d I h (sourceSupport e S) v0) =
      vecCastF X (MonoidGamma.push_comp d e I) S (actualMayA X (d ≫ e) I h S v) :=
    (congrArg (fun z => actualMayA X e (MonoidGamma.push d I)
      (higherReindex (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
        (mayGrade_push d I) h) S (actualMayA X d I h (sourceSupport e S) z)) hv).symm.trans
      (actualMayA_comp X d e I h S v)
  have r1 := correctedPE_actualMayA A X hA (d ≫ e) I h p S v
  have s1 := congrArg (fun f : C((sections A.X m I).obj (sourceSupport d (sourceSupport e S)),
      (sections A.X k (MonoidGamma.push e (MonoidGamma.push d I))).obj S) =>
        f ((nat (PtoNE _ _ p)).val (sourceSupport d (sourceSupport e S)) v0))
    (structural_comp A.X d e I (sourceSupport d (sourceSupport e S)) (sourceSupport e S) S
      (image_sourceSupport_le d I (sourceSupport e S)) (image_sourceSupport_le e (MonoidGamma.push d I) S))
  have s2 := structural_supp A X (d ≫ e) I pbc S (image_sourceSupport_le (d ≫ e) I S)
    (liftTo_comp_le d e I (image_sourceSupport_le d I (sourceSupport e S))
      (image_sourceSupport_le e (MonoidGamma.push d I) S)) p v
  have s2' := (congrArg (fun z => structural A.X (d ≫ e) I (sourceSupport d (sourceSupport e S)) S
      (liftTo_comp_le d e I (image_sourceSupport_le d I (sourceSupport e S))
        (image_sourceSupport_le e (MonoidGamma.push d I) S))
      ((nat (PtoNE _ _ p)).val (sourceSupport d (sourceSupport e S)) z)) hv).symm.trans s2
  have t1 := toTop_eqToHom_apply A (MonoidGamma.push_comp d e I) S
    (structural A.X (d ≫ e) I (sourceSupport d (sourceSupport e S)) S
      (liftTo_comp_le d e I (image_sourceSupport_le d I (sourceSupport e S))
        (image_sourceSupport_le e (MonoidGamma.push d I) S))
      ((nat (PtoNE _ _ p)).val (sourceSupport d (sourceSupport e S)) v0))
  have lhs := (l1.trans (congrArg (structural A.X e (MonoidGamma.push d I) (sourceSupport e S) S
    (image_sourceSupport_le e (MonoidGamma.push d I) S)) l2)).trans (s1.trans t1)
  have rhs := (peCast_apply A X (MonoidGamma.push_comp d e I) (correctedPE A X hA (d ≫ e) I h p) S _).trans
    (congrArg (fun y => secCast A (MonoidGamma.push_comp d e I) S
      ((nat (PtoNE _ _ (correctedPE A X hA (d ≫ e) I h p))).val S
        (vecCastF X (MonoidGamma.push_comp d e I).symm S y))) r0)
  rw [vecCastF_symm, r1] at rhs
  exact lhs.trans ((congrArg (secCast A (MonoidGamma.push_comp d e I) S) s2').trans rhs.symm)

/-- **The actual sectionwise block map of the identity** is the support transport. -/
theorem actualMayA_id {m : ℕ} (I : Vec m) (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) (S : RS m)
    (w : Fobj (factors X I) (sourceSupport (𝟙 (FinPt.of m)) S)) :
    vecCastF X (MonoidGamma.push_id I) S (actualMayA X (𝟙 (FinPt.of m)) I h S w) =
      sectionCast X I (pullback_id S) w := by
  have h1 := sectionA_mapTo X (𝟙 (FinPt.of m)) I I (MonoidGamma.push_id I) h S w
  have h2 := sectionA_id X (gradedObject I) h S w
  have h3 := sectionA_actualMayA X (𝟙 (FinPt.of m)) I h S w
  exact (congrArg (vecCastF X (MonoidGamma.push_id I) S) h3.symm).trans (h1.symm.trans h2)

/-- **The actual corrected coefficient of the identity** is the grade transport. -/
theorem correctedPE_id {m : ℕ} (I : Vec m) (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (p : PE (factors X I) (sections A.X m I)) :
    correctedPE A X hA (𝟙 (FinPt.of m)) I h p = peCast A X (MonoidGamma.push_id I).symm p := by
  apply pe_ext A X
  intro S y
  obtain ⟨w, rfl⟩ := actualMayA_surjective X (𝟙 (FinPt.of m)) I h S y
  have hU : sourceSupport (𝟙 (FinPt.of m)) S = S := pullback_id S
  have l1 := correctedPE_actualMayA A X hA (𝟙 (FinPt.of m)) I h p S w
  have s1 := (structural_supp A X (𝟙 (FinPt.of m)) I hU S (image_sourceSupport_le (𝟙 (FinPt.of m)) I S)
    (liftTo_id_le I S) p w).symm
  have s2 := congrArg (fun f : C((sections A.X m I).obj S, (sections A.X m (MonoidGamma.push (𝟙 _) I)).obj S) =>
      f ((nat (PtoNE _ _ p)).val S (sectionCast X I hU w))) (structural_id A.X I S)
  have t1 := toTop_eqToHom_apply A (MonoidGamma.push_id I).symm S ((nat (PtoNE _ _ p)).val S (sectionCast X I hU w))
  have rhs := peCast_apply A X (MonoidGamma.push_id I).symm p S (actualMayA X (𝟙 (FinPt.of m)) I h S w)
  have a1 := actualMayA_id X I h S w
  exact (l1.trans (s1.trans (s2.trans t1))).trans
    ((congrArg (fun z => secCast A (MonoidGamma.push_id I).symm S ((nat (PtoNE _ _ p)).val S z)) a1.symm).trans
      rhs.symm)

end Coefficients

end StableAdams.SectionedFibrationClassification.CBar
