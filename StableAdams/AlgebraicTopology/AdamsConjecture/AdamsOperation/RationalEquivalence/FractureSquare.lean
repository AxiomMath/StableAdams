module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import Mathlib.Tactic.Linter.HaveILetI
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.LadderFunctoriality
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.EtaleRowGaloisEquivariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
public import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyInvariance
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

noncomputable section
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.MarkedAdams

private theorem rational_straightenEnd {C : Type*} [Category C]
    {U V W : C ⥤ SSet.{1}} {f : U ⟶ V} {g : W ⟶ V}
    (a : U ⟶ U) (b : V ⟶ V) (d : W ⟶ W)
    (sf : f ≫ b = a ≫ f) (sg : d ≫ g = g ≫ b)
    (hg : Straighten.ObjWeak g) (S : C)
    (ha : SSetW.IsWeakEquivalence (ratCompletionFunctor.map (a.app S))) :
    SSetW.IsWeakEquivalence
      (ratCompletionFunctor.map ((Straighten.hatMap a b sf d sg).app S)) := by
  let Q := ratCompletionFunctor
  have hi := PLoc.weq_ratCompletion _ (Straighten.weq_iM f S)
  have hp := PLoc.weq_ratCompletion _ (Straighten.weq_prM f g hg S)
  have hm : SSetW.IsWeakEquivalence (Q.map ((Straighten.midMap a b sf).app S)) := by
    apply SSetW.IsWeakEquivalence.of_comp_right hi
    rw [← CategoryTheory.Functor.map_comp, ← NatTrans.comp_app, Straighten.iM_midMap,
      NatTrans.comp_app, CategoryTheory.Functor.map_comp]
    exact ha.comp hi
  apply SSetW.IsWeakEquivalence.of_comp_left hp
  rw [← CategoryTheory.Functor.map_comp, ← NatTrans.comp_app, Straighten.hatMap_prM,
    NatTrans.comp_app, CategoryTheory.Functor.map_comp]
  exact hp.comp hm

private theorem rational_conj {X Y : SSet.{1}} (e : X ≅ Y) (t : X ⟶ X)
    (ht : SSetW.IsWeakEquivalence (ratCompletionFunctor.map t)) :
    SSetW.IsWeakEquivalence (ratCompletionFunctor.map (e.inv ≫ t ≫ e.hom)) := by
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (ht.comp (SSetW.isWeakEquivalence_of_isIso _))

private theorem rational_conj' {X Y : SSet.{1}} (e : Y ≅ X) (t : X ⟶ X)
    (ht : SSetW.IsWeakEquivalence (ratCompletionFunctor.map t)) :
    SSetW.IsWeakEquivalence (ratCompletionFunctor.map (e.hom ≫ t ≫ e.inv)) :=
  rational_conj e.symm t ht

private theorem rational_nObjMap_end {A B D : RigSObj.{1}} (f : A ⟶ B) (g : D ⟶ B)
    (a : A ⟶ A) (b : B ⟶ B) (d : D ⟶ D)
    (sf : a ≫ f = f ≫ b) (sg : d ≫ g = g ≫ b) (hg : RigSObj.IsEquiv g)
    (ha : ∀ n (I : Vec n) (S : RS n), I ≠ zv (FinPt.of n) →
      SSetW.IsWeakEquivalence (ratCompletionFunctor.map (a.φ n I S)))
    (n : ℕ) (I : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence
      (ratCompletionFunctor.map ((nObjMap f g f g a b d sf sg).φ n I S)) := by
  let t := (hatMap f g f g a b d sf sg n I).app S
  change SSetW.IsWeakEquivalence (ratCompletionFunctor.map ((collapseF (I = zv (FinPt.of n))).map t))
  by_cases hI : I = zv (FinPt.of n)
  · have h : (collapseF (I = zv (FinPt.of n))).map t = 𝟙 _ :=
      NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        (collapse_subsingleton hI _ K).elim _ _)
    rw [h, CategoryTheory.Functor.map_id]
    exact SSetW.isWeakEquivalence_id _
  · have ht : SSetW.IsWeakEquivalence (ratCompletionFunctor.map t) := by
      dsimp only [t]
      rw [hatMap_eq_straighten]
      exact rational_straightenEnd _ _ _ _ _ (objWeak_secNat hg n I) S (ha n I S hI)
    rw [collapseMap_eq_of_not hI]
    exact rational_conj' _ t ht

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "hk" => (Fact.out : q.Prime).pos
local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p
local notation "Kt" => etC ℂ Cp (constSpec ℂ)
local notation "βpre" => psiAFSTop p E eP eS eE e₁ e₃

/-- The only analytic input to rational straightening, at the literal uncompleted maps. -/
abbrev OriginalAdamsAnalyticRat (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ n (I : Vec n) (S : RS n), I ≠ zv (FinPt.of n) →
    SSetW.IsWeakEquivalence
      (ratCompletionFunctor.map ((psiAnRigSU q (Fact.out : q.Prime).pos).φ n I S))

theorem original_adams_analytic_rat_of_homology
    (h : ∀ n (I : Vec n) (S : RS n), I ≠ zv (FinPt.of n) →
      IsRatHomologyEquiv ((psiAnRigSU q hk).φ n I S)) : OriginalAdamsAnalyticRat q := by
  intro n I S hI
  let f := (psiAnRigSU q hk).φ n I S
  by_cases hv : Nonempty (((rigSObjAnU.X.sec n I).obj S) _⦋0⦌)
  · exact (rat_completion_map_isWeakEquivalence f hv.some (h n I S hI)).2
  · have hinit := PLoc.isInitial_of_noVtx _ (not_nonempty_iff.1 hv)
    have he : f = 𝟙 _ := hinit.hom_ext _ _
    show SSetW.IsWeakEquivalence (ratCompletionFunctor.map f)
    rw [he, CategoryTheory.Functor.map_id]
    exact SSetW.isWeakEquivalence_id _

theorem original_psiHatAn_rat (hpq : p ≠ q) (hz : ZWeak (etF Cp ⋙ ihom Kt))
    (ha : OriginalAdamsAnalyticRat q) (n : ℕ) (I : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence
      (ratCompletionFunctor.map ((psiHatAn p E eP eS eE e₁).φ n I S)) := by
  have h₁ (m : ℕ) (J : Vec m) (T : RS m) :
      SSetW.IsWeakEquivalence
        (ratCompletionFunctor.map ((psiHatAn1 p E).φ m J T)) :=
    rational_nObjMap_end (unitAnU p) (iotaTopRigSCU p E)
      (psiAnRigSU q hk) (psiAnRigSCU p q hk) (labRigSCU p (frobenius (Fqbar q) q))
      (psiAnU_unit p q hk) (iotaTopU_frob_psiAn p E) (isEquiv_iotaTopRigSCU p E hpq) ha m J T
  exact rational_nObjMap_end (kapAn1 p E eP eS eE) (rigZ _ e₁ eE)
    (psiHatAn1 p E) (galEtS p (E.ψ⁻¹ : Gal ℂ) eE) (galEtEN p (E.ψ⁻¹ : Gal ℂ) e₁)
    (psiHatAn1_kapAn1 p E eP eS eE) (rigZ_gal p (E.ψ⁻¹ : Gal ℂ) e₁ eE).symm
    (isEquiv_rigZ hz e₁ eE) (fun m J T _ ↦ h₁ m J T) n I S

private theorem galEtGL_isEquiv (ρ : Gal ℂ) :
    RigSObj.IsEquiv (galEtGL p ρ e₃) := by
  intro n I S
  let f := galEtGL p ρ e₃
  let g := galEtGL p ρ⁻¹ e₃
  have h₁ : f.comp g = RigSHom.id _ := by
    dsimp only [f, g]
    rw [galEtGL_mul, mul_inv_cancel, galEtGL_one]
  have h₂ : g.comp f = RigSHom.id _ := by
    dsimp only [f, g]
    rw [galEtGL_mul, inv_mul_cancel, galEtGL_one]
  letI : IsIso (f.φ n I S) :=
    ⟨⟨g.φ n I S, congrArg (fun h ↦ h.φ n I S) h₁, congrArg (fun h ↦ h.φ n I S) h₂⟩⟩
  exact SSetW.isWeakEquivalence_of_isIso _

private theorem afsHom_isEquiv_of_rat {A B : RigSObj.{1}} {κ : A ⟶ B} (ψA : A ⟶ A) (ψB : B ⟶ B)
    (h : ψA ≫ κ = κ ≫ ψB)
    (hA : ∀ n (I : Vec n) (S : RS n),
      SSetW.IsWeakEquivalence (ratCompletionFunctor.map (ψA.φ n I S)))
    (hB : RigSObj.IsEquiv ψB) : RigSObj.IsEquiv (AFS.psiAFS ψA ψB h) := by
  refine AFS.isEquiv_afsHom_of _ _ h fun n I S ↦ ?_
  let C := ratArrowCospanHom (PsiMap ψA) (PsiMap ψB) (AFS.psi_sq h)
  let j : RigC.{1} := RigC.mk ⟨n, I, S⟩
  exact StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
    (isCubicalWeakEquivalence_hoPbMap _ _ _ (C.h1_app j) (C.h2_app j)
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence (hA n I S))
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
        (PLoc.weq_ratCompletion _ (hB n I S)))
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence (hB n I S)))

/-- Rational weakness on the original source and weakness of the unchanged Galois leg suffice. -/
theorem original_psiAFSTop_isEquiv (hpq : p ≠ q) (hz : ZWeak (etF Cp ⋙ ihom Kt))
    (ha : OriginalAdamsAnalyticRat q) : RigSObj.IsEquiv βpre :=
  afsHom_isEquiv_of_rat _ _ (psiHatAn_kapAn p E eP eS eE e₁ e₃)
    (original_psiHatAn_rat p E eP eS eE e₁ hpq hz ha) (galEtGL_isEquiv p e₃ (E.ψ⁻¹ : Gal ℂ))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.MarkedAdams
