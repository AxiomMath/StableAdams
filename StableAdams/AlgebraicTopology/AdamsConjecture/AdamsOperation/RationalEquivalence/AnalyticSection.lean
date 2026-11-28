module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.ColumnwiseReduction
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticAdamsOperation
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SingularHomology.ULiftRational
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
open StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

universe u

/-!
# Rational homology of the sections of the analytic Adams operation

Over an arbitrary coefficient ring, homology isomorphisms are preserved by conjugation with
isomorphisms (`isIso_homologyMap_conj₂'`) and by the collapse `collapseF P` when `P` fails
(`isIso_homologyMap_collapse'`), hence pass to the section maps of `zRigHomC` at nonzero grades
(`zRigHomC_isIso_homologyMap'`). For the universe-one analytic Adams operation `psiAnRigSU k`:

* `original_psiAnRigSU_ratHomology_of_columns`: given `OriginalAnalyticPowerColumnwise k`, every
  section map at a nonzero grade is a rational homology equivalence;
* `psiAnRigSU_section_homology_nsmul`: if the map of the uncollapsed analytic section acts on
  rational homology in degree `d` by `c • 𝟙`, so does the section map of `psiAnRigSU k` at a nonzero
  grade, on homology with coefficients `BKRational.QMod`.
-/

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.AnalyticPower

theorem isIso_homologyMap_conj₂' {A X B Y : SSet.{u}} {R : Type u} [Ring R] {M : ModuleCat.{u} R} {r : ℕ} (e : A ≅ X)
    (t : X ⟶ Y) (e' : B ≅ Y) (ht : IsIso (SSet.homologyMap t M r)) :
    IsIso (SSet.homologyMap (e.hom ≫ t ≫ e'.inv) M r) := by
  haveI : IsIso (SSet.homologyMap e.hom M r) :=
    (inferInstance : IsIso ((SSet.homologyFunctor M r).map e.hom))
  haveI : IsIso (SSet.homologyMap e'.inv M r) :=
    (inferInstance : IsIso ((SSet.homologyFunctor M r).map e'.inv))
  rw [SSet.homologyMap_comp, SSet.homologyMap_comp]
  infer_instance

theorem isIso_homologyMap_collapse' {P : Prop} (hP : ¬ P) {X Y : SSet.{u}} {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    {r : ℕ} (t : X ⟶ Y) (ht : IsIso (SSet.homologyMap t M r)) :
    IsIso (SSet.homologyMap ((collapseF P).map t) M r) := by
  rw [collapseMap_eq_of_not hP]
  exact isIso_homologyMap_conj₂' _ t _ ht

section Generic

open StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

variable {P Q : GradedPermCat (Over ZB)} (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over ZB))
  (hDP : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J))
  (hRP : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S))
  (hDQ : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN Q J))
  (hRQ : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN Q J S))
  (F : GradedPermCat.Hom P Q) (hpP : P.BasepointFixed) (hpQ : Q.BasepointFixed)
  (E : C.FullSubcategory ⥤ SSet.{u}) (hT : C ptSimp)
  (e e' : (E.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
  (hcsP : ConstSymm P) (hcsQ : ConstSymm Q)

theorem zRigHomC_isIso_homologyMap' (n : ℕ) (I : Vec n) (S : RS n) (hI : I ≠ zv (FinPt.of n))
    {R : Type u} [Ring R] {M : ModuleCat.{u} R} {r : ℕ}
    (ht : IsIso (SSet.homologyMap (E.map (homRCC C hRP hRQ F (vecI I) (nz S.carrier))) M r)) :
    IsIso (SSet.homologyMap
      ((zRigHomC C hDP hRP hDQ hRQ F hpP hpQ E hT e e' hcsP hcsQ).φ n I S) M r) := by
  have h : IsIso (SSet.homologyMap ((collapseF (I = zv (FinPt.of n))).map
      (E.map (homRCC C hRP hRQ F (vecI I) (nz S.carrier)))) M r) :=
    isIso_homologyMap_collapse' hI _ ht
  exact h

end Generic

section Endo

open StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

variable {P : GradedPermCat (Over ZB)} (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over ZB))
  (hDP : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J))
  (hRP : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S))
  (F : GradedPermCat.Hom P P) (hpP : P.BasepointFixed)
  (E : C.FullSubcategory ⥤ SSet.{u}) (hT : C ptSimp)
  (e : (E.obj (termC C hT)).obj (op (SimplexCategory.mk 0))) (hcsP : ConstSymm P)

/-- Transport along a literal presentation of the source and of the endomorphism. -/
theorem rigSObj_isIso_homologyMap_of_heq {A : RigSObj.{u}} (ψ : A ⟶ A)
    (hA : A = RigSObj.mk (normGraded P C hDP E hT e) (normRigS C hDP E hT e hRP hpP hcsP))
    (hψ : HEq ψ (zRigHomC C hDP hRP hDP hRP F hpP hpP E hT e e hcsP hcsP))
    (n : ℕ) (I : Vec n) (S : RS n) (hI : I ≠ zv (FinPt.of n))
    {R : Type u} [Ring R] {M : ModuleCat.{u} R} {r : ℕ}
    (ht : IsIso (SSet.homologyMap (E.map (homRCC C hRP hRP F (vecI I) (nz S.carrier))) M r)) :
    IsIso (SSet.homologyMap (ψ.φ n I S) M r) := by
  subst hA
  obtain rfl := eq_of_heq hψ
  exact zRigHomC_isIso_homologyMap' C hDP hRP hDP hRP F hpP hpP E hT e e hcsP hcsP n I S hI ht

end Endo

theorem rigSObjAnU_eq : rigSObjAnU =
    RigSObj.mk (normGraded PZ CT hDG (E0an ⋙ idU) hTT eAnU)
      (normRigS CT hDG (E0an ⋙ idU) hTT eAnU hRG (basepointFixed_SN ZB) (constSymm_SN ZB)) := rfl

theorem psiAnRigSU_heq (k : ℕ) (hk : 0 < k) : HEq (psiAnRigSU k hk)
    (zRigHomC CT hDG hRG hDG hRG (psiSNHom k hk) (basepointFixed_SN ZB) (basepointFixed_SN ZB)
      (E0an ⋙ idU) hTT eAnU eAnU (constSymm_SN ZB) (constSymm_SN ZB)) := HEq.rfl

theorem E0an_idU_isIso_homologyMap {X Y : CT.FullSubcategory} (f : X ⟶ Y) {r : ℕ}
    (h : IsIso (SSet.homologyMap (SSet.uliftFunctor.{1, 0}.map (E0an.map f)) QMod.{1} r)) :
    IsIso (SSet.homologyMap ((E0an ⋙ idU).map f) QMod.{1} r) := h

theorem original_psiAnRigSU_ratHomology_of_columns (k : ℕ) (hk : 0 < k)
    (hcolumns : OriginalAnalyticPowerColumnwise k hk)
    (n : ℕ) (I : Vec n) (S : RS n) (hI : I ≠ zv (FinPt.of n)) :
    IsRatHomologyEquiv ((psiAnRigSU k hk).φ n I S) := by
  intro r
  have hf : IsIso (SSet.homologyMap (SSet.uliftFunctor.{1, 0}.map
      (E0an.map (homRCC CT hRT hRT (psiSNHom k hk) (vecI I) (nz S.carrier)))) QMod.{1} r) :=
    (StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates.isIso_ulift_ratHom_iff _ r).2
      (original_analytic_power_rat_section_of_columns k hk hcolumns (vecI I) (nz S.carrier) r)
  have h' := E0an_idU_isIso_homologyMap _ hf
  have key := rigSObj_isIso_homologyMap_of_heq (P := PZ) CT hDG hRG (psiSNHom k hk) (basepointFixed_SN ZB)
    (E0an ⋙ idU) hTT eAnU (constSymm_SN ZB) (psiAnRigSU k hk) rigSObjAnU_eq (psiAnRigSU_heq k hk)
    n I S hI (M := QMod.{1}) (r := r) h'
  exact key

set_option backward.isDefEq.respectTransparency false in
private theorem homologyMap_collapse_nsmul {P : Prop} (hP : ¬ P) {X : SSet.{u}}
    {R : Type u} [Ring R] (M : ModuleCat.{u} R) (f : X ⟶ X) (d c : ℕ)
    (hf : SSet.homologyMap f M d = c • 𝟙 _) :
    SSet.homologyMap ((collapseF P).map f) M d = c • 𝟙 _ := by
  rw [collapseMap_eq_of_not hP, SSet.homologyMap_comp, SSet.homologyMap_comp, hf]
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp,
    ← SSet.homologyMap_comp, Iso.hom_inv_id, SSet.homologyMap_id]

set_option maxHeartbeats 1000000 in
private theorem rigSObj_homology_nsmul_of_heq
    {P : GradedPermCat (Over ZB)} (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over ZB))
    (hDP : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J))
    (hRP : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S))
    (F : GradedPermCat.Hom P P) (hpP : P.BasepointFixed)
    (E : C.FullSubcategory ⥤ SSet.{u}) (hT : C ptSimp)
    (e : (E.obj (termC C hT)).obj (op (SimplexCategory.mk 0))) (hcsP : ConstSymm P)
    {A : RigSObj.{u}} (ψ : A ⟶ A)
    (hA : A = RigSObj.mk (normGraded P C hDP E hT e) (normRigS C hDP E hT e hRP hpP hcsP))
    (hψ : HEq ψ (zRigHomC C hDP hRP hDP hRP F hpP hpP E hT e e hcsP hcsP))
    (n : ℕ) (I : Vec n) (S : RS n) (hI : I ≠ zv (FinPt.of n))
    {R : Type u} [Ring R] (M : ModuleCat.{u} R) (d c : ℕ)
    (h : SSet.homologyMap (E.map (homRCC C hRP hRP F (vecI I) (nz S.carrier))) M d = c • 𝟙 _) :
    SSet.homologyMap (ψ.φ n I S) M d = c • 𝟙 _ := by
  subst hA
  obtain rfl := eq_of_heq hψ
  exact homologyMap_collapse_nsmul hI M _ d c h

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read the scalar on the literal universe-one analytic section. The input is the
calculation on the same uncollapsed analytic section before lifting universes. -/
theorem psiAnRigSU_section_homology_nsmul (k : ℕ) (hk : 0 < k)
    (n : ℕ) (I : Vec n) (S : RS n) (hI : I ≠ zv (FinPt.of n)) (d c : ℕ)
    (hraw : SSet.homologyMap
      (E0an.map (homRCC CT hRT hRT (psiSNHom k hk) (vecI I) (nz S.carrier)))
      (ModuleCat.of ℚ ℚ) d = c • 𝟙 _) :
    SSet.homologyMap ((psiAnRigSU k hk).φ n I S) QMod.{1} d = c • 𝟙 _ := by
  let f := (E0an ⋙ idU).map (homRCC CT hRT hRT (psiSNHom k hk) (vecI I) (nz S.carrier))
  have hx : SSet.homologyMap f QMod.{1} d = c • 𝟙 _ :=
    StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates.homologyMap_ulift_ratHom_nsmul _ d c hraw
  exact rigSObj_homology_nsmul_of_heq (P := PZ) CT hDG hRG (psiSNHom k hk)
    (basepointFixed_SN ZB) (E0an ⋙ idU) hTT eAnU (constSymm_SN ZB)
    (psiAnRigSU k hk) rigSObjAnU_eq (psiAnRigSU_heq k hk) n I S hI QMod.{1} d c hx

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.AnalyticPower
