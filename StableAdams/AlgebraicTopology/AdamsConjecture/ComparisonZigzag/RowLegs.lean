module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.PointSource
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.EtaleRigidSections
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.BousfieldKan
import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.PairingSecondProjection
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The concrete row of the paper's comparison, as maps of Γ-spaces with rigid sections

For `Cp = completionFunctor₀ p`, `K = ét_p(Spec ℂ) = etC ℂ Cp (constSpec ℂ)` and a graded permutative category `P`
(good factors, fixed basepoints, grade-constant symmetry), every leg of the paper's diagram is an actual
natural transformation of functors on the LFT domain (`RigidNerveEtaleComparison`), hence an actual map of
normalized Γ-spaces with rigid sections (`etRigHom`, `normRigSHom`), at arbitrary vertices:

* `rowAlpha` (`α̃ : Map(K, SÉt) ⟶ Map(K, ét)`), `rowBeta` (`β̃ : Map(K, SÉt) ⟶ Map(K, H)`), `rowTgt` (the inserted
  `tgtTildeN : Map(K, L) ⟶ Map(K, H)`, in its actual direction, not inverted), `rowReal`
  (`realTildeN : Map(K, L) ⟶ Map(K, R)`), `rowBetaE v` (the evaluated `β`), `rowTgtN` (`L ⟶ H`), `rowEta`
  (the lift `η̃` of the literal completion pairing) and `rowPoint` (`ulift C(constSingular)`);
* **the lifted square on rigid sections** `rowEta ≫ rowBetaE v = rowPoint ≫ rowTgtN` (`row_lifted_square`), an
  equality of rigid maps, from the natural `etaN_betaEN` and `sndCompatible_completion`;
* **sectionwise weak legs** on every normalized rigid section (every grade, support and zero grade):
  `rowBetaE v` and `rowTgtN` unconditionally (`weq_rowBetaE`, `weq_rowTgtN`, from the objectwise
  `betaC_bk`, `tgtN_isWeak`); `rowAlpha` (`weq_rowAlpha`) **given the external full-nerve
  comparison** `∀ J, weak (α̃ at fullL P hP J)`, transported to every rigid nerve because each
  rigid nerve is a natural retract of the full nerve (`insL`, `retrL`, `weq_app_of_retract`).
-/

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
  MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

universe v

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-! ### Natural retracts -/

lemma real_comp_apply {X Y Z : SSet.{v}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : SSet.toTop.obj X) :
    (SSet.toTop.map (f ≫ g)).hom a = (SSet.toTop.map g).hom ((SSet.toTop.map f).hom a) := by
  rw [Functor.map_comp]; rfl

/-- **Weak equivalences of a natural transformation pass to natural retracts.** -/
theorem weq_app_of_retract {C : Type*} [Category C] {E E' : C ⥤ SSet.{v}} (θ : E ⟶ E') {X Y : C}
    (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X) (hY : SSetW.IsWeakEquivalence (θ.app Y)) :
    SSetW.IsWeakEquivalence (θ.app X) := by
  have hE : E.map i ≫ E.map r = 𝟙 _ := by rw [← E.map_comp, h, E.map_id]
  have hE' : E'.map i ≫ E'.map r = 𝟙 _ := by rw [← E'.map_comp, h, E'.map_id]
  refine StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_retract (SSet.toTop.map (E.map i)).hom
    (SSet.toTop.map (E'.map i)).hom (SSet.toTop.map (E.map r)).hom (SSet.toTop.map (E'.map r)).hom
    (fun a => ?_) (fun a => ?_) (fun a => ?_) (fun a => ?_) hY
  · rw [← real_comp_apply, ← real_comp_apply, θ.naturality]
  · rw [← real_comp_apply, ← real_comp_apply, θ.naturality]
  · rw [← real_comp_apply, hE, SSet.toTop.map_id]; rfl
  · rw [← real_comp_apply, hE', SSet.toTop.map_id]; rfl

/-! ### The row -/

variable (p : ℕ) [Fact p.Prime] {P : GradedPermCat (Over specC)} (hP : GoodFactors P)
  (hpt : P.BasepointFixed) (hcs : ConstSymm P)

/-- Vertices of the terminal value. -/
abbrev Vtx (E : LFTSimp ⥤ SSet.{1}) : Type 1 := (E.obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0))

local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p
local notation "Kt" => etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)

/-- `α̃` on rigid sections. -/
abbrev rowAlpha (eS : Vtx (setF Cp ⋙ ihom Kt)) (eE : Vtx (etF Cp ⋙ ihom Kt)) :=
  etRigHom hP hpt hcs (alphaTildeN Cp) eS eE

/-- `β̃` on rigid sections. -/
abbrev rowBeta (eS : Vtx (setF Cp ⋙ ihom Kt)) (eH : Vtx (tgtF Cp ⋙ ihom Kt)) :=
  etRigHom hP hpt hcs (betaTildeN Cp) eS eH

/-- The inserted `tgtTildeN` on rigid sections (actual direction). -/
abbrev rowTgt (eL : Vtx (liftF Cp ⋙ ihom Kt)) (eH : Vtx (tgtF Cp ⋙ ihom Kt)) :=
  etRigHom hP hpt hcs (tgtTildeN Cp) eL eH

/-- `realTildeN` on rigid sections. -/
abbrev rowReal (eL : Vtx (liftF Cp ⋙ ihom Kt)) (eR : Vtx (singularAnalyticRealization Cp ⋙ ihom Kt)) :=
  etRigHom hP hpt hcs (realTildeN Cp) eL eR

/-- The evaluated `β` on rigid sections. -/
abbrev rowBetaE (v : 𝟙_ SSet.{1} ⟶ Kt) (eS : Vtx (setF Cp ⋙ ihom Kt)) (eH : Vtx (tgtF Cp)) :=
  etRigHom hP hpt hcs (betaEN Cp v) eS eH

/-- The target leg `L ⟶ H` on rigid sections. -/
abbrev rowTgtN (eL : Vtx (liftF Cp)) (eH : Vtx (tgtF Cp)) :=
  etRigHom hP hpt hcs (tgtN Cp) eL eH

/-- The lift `η̃` of the literal completion pairing on rigid sections. -/
abbrev rowEta (eP : Vtx (ptsF Cp)) (eS : Vtx (setF Cp ⋙ ihom Kt)) :=
  etRigHom hP hpt hcs (etaN Cp (EtaLift.completionNaturalPairing₀ p)) eP eS

/-- The point leg `ulift C(constSingular)` on rigid sections. -/
abbrev rowPoint (eP : Vtx (ptsF Cp)) (eL : Vtx (liftF Cp)) :=
  etRigHom hP hpt hcs (pointN Cp) eP eL

/-- **The lifted square on rigid sections.** -/
theorem row_lifted_square (v : 𝟙_ SSet.{1} ⟶ Kt) (eP : Vtx (ptsF Cp)) (eS : Vtx (setF Cp ⋙ ihom Kt))
    (eH : Vtx (tgtF Cp)) (eL : Vtx (liftF Cp)) :
    rowEta p hP hpt hcs eP eS ≫ rowBetaE p hP hpt hcs v eS eH =
      rowPoint p hP hpt hcs eP eL ≫ rowTgtN p hP hpt hcs eL eH := by
  have h := etaN_betaEN Cp (EtaLift.completionNaturalPairing₀ p) (EtaLift.sndCompatible_completion p) v
  exact (etRigHom_comp hP hpt hcs eP eS eH _ _).symm.trans
    ((etRigHom_congr hP hpt hcs eP eH h).trans (etRigHom_comp hP hpt hcs eP eL eH _ _))

/-! ### Sectionwise weak legs -/

theorem weq_rowTgtN (eL : Vtx (liftF Cp)) (eH : Vtx (tgtF Cp)) (n : ℕ) (I : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence ((show RigSHom _ _ from rowTgtN p hP hpt hcs eL eH).φ n I S) :=
  weq_etRigHom_φ hP hpt hcs eL eH _ (fun _ _ => tgtN_isWeak p _) n I S

theorem weq_rowBetaE (v : 𝟙_ SSet.{1} ⟶ Kt) (eS : Vtx (setF Cp ⋙ ihom Kt)) (eH : Vtx (tgtF Cp))
    (n : ℕ) (I : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence ((show RigSHom _ _ from rowBetaE p hP hpt hcs v eS eH).φ n I S) :=
  weq_etRigHom_φ hP hpt hcs eS eH _ (fun J S => by
    haveI := fun m => lftNoeth (rigC P lftC (lft_hR P hP) J S) m
    rw [betaEN_app]
    exact (betaE_isWeak_iff p _ v).2 (AnalyticMiddle.betaC_bk p _)) n I S

/-- **The `α̃` leg on every rigid section, given the external full-nerve comparison** (its exact
statement on the full nerves `fullL P hP J`), by the natural retracts `rigL J S ⇄ fullL J`. -/
theorem weq_rowAlpha
    (hα : ∀ {n : ℕ} (J : Fin n → ℕ), SSetW.IsWeakEquivalence ((alphaTildeN Cp).app (fullL P hP J)))
    (eS : Vtx (setF Cp ⋙ ihom Kt)) (eE : Vtx (etF Cp ⋙ ihom Kt)) (n : ℕ) (I : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence ((show RigSHom _ _ from rowAlpha p hP hpt hcs eS eE).φ n I S) :=
  weq_etRigHom_φ hP hpt hcs eS eE _ (fun J S => weq_app_of_retract _ (insL hP hpt J (R := S) (S := Finset.univ))
    (retrL hP J (Finset.subset_univ S)) (insL_retrL hP hpt J (Finset.subset_univ S)) (hα J)) n I S

end StableAdams.ArithmeticFractureSquare.ModP.Et
