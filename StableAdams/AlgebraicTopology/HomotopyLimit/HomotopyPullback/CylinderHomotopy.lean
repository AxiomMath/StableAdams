module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.CollapseSquare.CollapseQuotient
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Cylinder
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy cartesian squares under maps commuting up to compatible cylinder homotopies

Convention `StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact`.

* **`isHomotopyCartesian_cyl`** (generic): for a square `pa : P ⟶ A`, `pb : P ⟶ B`, `a : A ⟶ D`, `b : B ⟶ D`, a
  pair of product-cylinder homotopies `HP : P ⊗ Δ[1] ⟶ A`, `HB : B ⊗ Δ[1] ⟶ D` with `HP ≫ a = (pb ▷ Δ[1]) ≫ HB`
  gives a homotopy cartesian *cylinder square*; its two ends (along `ι₀`, `ι₁`) are homotopy cartesian iff it is.
  So the end squares `(ι₀ ≫ HP, ι₀ ≫ HB)` and `(ι₁ ≫ HP, ι₁ ≫ HB)` are simultaneously homotopy cartesian.
* **`isHomotopyCartesian_iff_of_cylComparison`**: invariance under a map of squares weak at all four corners whose
  `a`- and `pb`-faces commute strictly while the `pa`- and `b`-faces commute up to such a compatible pair of
  homotopies.
* **`C3HC_iff_of_cyl`**: the clause-(3) form, for a map of collapsing data whose base map `L0` and quotient
  structural map `fPd` commute with the comparison only up to compatible homotopies.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
  StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

universe u

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

section Generic

theorem isHC_congr {A B D P : SSet.{u}} (a : A ⟶ D) {b b₂ : B ⟶ D} {pa pa₂ : P ⟶ A} (pb : P ⟶ B)
    (w : pa ≫ a = pb ≫ b) (w₂ : pa₂ ≫ a = pb ≫ b₂) (h₁ : pa = pa₂) (h₂ : b = b₂) :
    IsHomotopyCartesian sSetFact a b pa pb w ↔ IsHomotopyCartesian sSetFact a b₂ pa₂ pb w₂ := by
  subst h₁ h₂; exact Iff.rfl

variable {A B D P : SSet.{u}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A) (pb : P ⟶ B)
  (HP : P ⊗ Δ[1] ⟶ A) (HB : B ⊗ Δ[1] ⟶ D) (hH : HP ≫ a = (pb ▷ Δ[1]) ≫ HB)

include hH in
theorem cyl_end_w (i : P ⟶ P ⊗ Δ[1]) (j : B ⟶ B ⊗ Δ[1]) (hij : i ≫ (pb ▷ Δ[1]) = pb ≫ j) :
    (i ≫ HP) ≫ a = pb ≫ (j ≫ HB) := by
  rw [Category.assoc, hH, ← Category.assoc, hij, Category.assoc]

theorem ι₀_whisker : (SSet.ι₀ : P ⟶ P ⊗ Δ[1]) ≫ (pb ▷ Δ[1]) = pb ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]

theorem ι₁_whisker : (SSet.ι₁ : P ⟶ P ⊗ Δ[1]) ≫ (pb ▷ Δ[1]) = pb ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]

include hH in
/-- **The two ends of a compatible pair of cylinder homotopies are simultaneously homotopy cartesian.** -/
theorem isHomotopyCartesian_cyl :
    IsHomotopyCartesian sSetFact a (SSet.ι₀ ≫ HB) (SSet.ι₀ ≫ HP) pb
        (cyl_end_w a pb HP HB hH _ _ (ι₀_whisker pb)) ↔
      IsHomotopyCartesian sSetFact a (SSet.ι₁ ≫ HB) (SSet.ι₁ ≫ HP) pb
        (cyl_end_w a pb HP HB hH _ _ (ι₁_whisker pb)) := by
  have e0 : IsHomotopyCartesian sSetFact a (SSet.ι₀ ≫ HB) (SSet.ι₀ ≫ HP) pb
        (cyl_end_w a pb HP HB hH _ _ (ι₀_whisker pb)) ↔
      IsHomotopyCartesian sSetFact a HB HP (pb ▷ Δ[1]) hH :=
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _ (𝟙 _) SSet.ι₀ (𝟙 _)
      SSet.ι₀ (by simp) (by simp) (by simp) (ι₀_whisker pb).symm (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.isWeakEquivalence_ι₀ _) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.isWeakEquivalence_ι₀ _)
  have e1 : IsHomotopyCartesian sSetFact a (SSet.ι₁ ≫ HB) (SSet.ι₁ ≫ HP) pb
        (cyl_end_w a pb HP HB hH _ _ (ι₁_whisker pb)) ↔
      IsHomotopyCartesian sSetFact a HB HP (pb ▷ Δ[1]) hH :=
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _ (𝟙 _) SSet.ι₁ (𝟙 _)
      SSet.ι₁ (by simp) (by simp) (by simp) (ι₁_whisker pb).symm (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.isWeakEquivalence_ι₁ _) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.isWeakEquivalence_ι₁ _)
  exact e0.trans e1.symm

end Generic

/-- **Invariance of homotopy cartesian squares under a map of squares commuting up to compatible homotopies** on
the `pa`- and `b`-faces (strict on the `a`- and `pb`-faces), weak at all four corners. -/
theorem isHomotopyCartesian_iff_of_cylComparison
    {A B D P A' B' D' P' : SSet.{u}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A)
    (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (a' : A' ⟶ D') (b' : B' ⟶ D') (pa' : P' ⟶ A')
    (pb' : P' ⟶ B') (w' : pa' ≫ a' = pb' ≫ b') (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D')
    (αP : P ⟶ P') (wa : a ≫ αD = αA ≫ a') (hB : pb ≫ αB = αP ≫ pb')
    (HP : P ⊗ Δ[1] ⟶ A') (HB : B ⊗ Δ[1] ⟶ D') (hP₀ : SSet.ι₀ ≫ HP = pa ≫ αA) (hP₁ : SSet.ι₁ ≫ HP = αP ≫ pa')
    (hB₀ : SSet.ι₀ ≫ HB = b ≫ αD) (hB₁ : SSet.ι₁ ≫ HB = αB ≫ b') (hH : HP ≫ a' = (pb ▷ Δ[1]) ≫ HB)
    (hαA : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence αA) (hαB : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence αB)
    (hαD : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence αD) (hαP : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence αP) :
    IsHomotopyCartesian sSetFact a b pa pb w ↔ IsHomotopyCartesian sSetFact a' b' pa' pb' w' := by
  have w0 : (pa ≫ αA) ≫ a' = pb ≫ (b ≫ αD) := by
    rw [Category.assoc, ← wa, ← Category.assoc, w, Category.assoc]
  have w1 : (αP ≫ pa') ≫ a' = pb ≫ (αB ≫ b') := by
    rw [Category.assoc, w', ← Category.assoc, ← hB, Category.assoc]
  have e1 : IsHomotopyCartesian sSetFact a b pa pb w ↔ IsHomotopyCartesian sSetFact a' (b ≫ αD) (pa ≫ αA) pb w0 :=
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _ αA (𝟙 _) αD (𝟙 _) wa
      (by simp) (by simp) (by simp) hαA (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) hαD
      (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
  have ec := isHomotopyCartesian_cyl a' pb HP HB hH
  have e2 : IsHomotopyCartesian sSetFact a' (b ≫ αD) (pa ≫ αA) pb w0 ↔
      IsHomotopyCartesian sSetFact a' (αB ≫ b') (αP ≫ pa') pb w1 := by
    have h0 : IsHomotopyCartesian sSetFact a' (b ≫ αD) (pa ≫ αA) pb w0 ↔
        IsHomotopyCartesian sSetFact a' (SSet.ι₀ ≫ HB) (SSet.ι₀ ≫ HP) pb
          (cyl_end_w a' pb HP HB hH _ _ (ι₀_whisker pb)) := by
      exact isHC_congr _ _ _ _ hP₀.symm hB₀.symm
    have h1 : IsHomotopyCartesian sSetFact a' (αB ≫ b') (αP ≫ pa') pb w1 ↔
        IsHomotopyCartesian sSetFact a' (SSet.ι₁ ≫ HB) (SSet.ι₁ ≫ HP) pb
          (cyl_end_w a' pb HP HB hH _ _ (ι₁_whisker pb)) := by
      exact isHC_congr _ _ _ _ hP₁.symm hB₁.symm
    exact h0.trans (ec.trans h1.symm)
  have e3 : IsHomotopyCartesian sSetFact a' (αB ≫ b') (αP ≫ pa') pb w1 ↔
      IsHomotopyCartesian sSetFact a' b' pa' pb' w' :=
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _ (𝟙 _) αB (𝟙 _) αP
      (by simp) (by simp) (by simp) hB (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
      hαB (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) hαP
  exact e1.trans (e2.trans e3)

section Desc

variable {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) (F : RS m ⥤ SSet.{u}) {E : SSet.{u}}

/-- The cylinder on the collapse quotient is the pushout of the cylinders. -/
theorem isPushout_fQuot_cyl :
    IsPushout ((fUnion d I U F).ι ▷ Δ[1]) (fUnionRetr d I U F ▷ Δ[1]) (fQuotMap d I U F ▷ Δ[1])
      (fQuotSec d I U F ▷ Δ[1]) :=
  (tensorRight Δ[1]).map_isPushout (IsPushout.of_hasPushout _ _)

/-- **A homotopy on the collapse quotient** from a homotopy on `F(U)` and one on the base agreeing on the collapse
union. -/
def fQuotCylDesc (HU : F.obj U ⊗ Δ[1] ⟶ E) (H0 : F.obj (zeroRS m) ⊗ Δ[1] ⟶ E)
    (h : ((fUnion d I U F).ι ▷ Δ[1]) ≫ HU = (fUnionRetr d I U F ▷ Δ[1]) ≫ H0) : fQuot d I U F ⊗ Δ[1] ⟶ E :=
  (isPushout_fQuot_cyl d I U F).desc HU H0 h

variable {d I U F}

theorem fQuotCylDesc_inl (HU : F.obj U ⊗ Δ[1] ⟶ E) (H0 : F.obj (zeroRS m) ⊗ Δ[1] ⟶ E)
    (h : ((fUnion d I U F).ι ▷ Δ[1]) ≫ HU = (fUnionRetr d I U F ▷ Δ[1]) ≫ H0) :
    (fQuotMap d I U F ▷ Δ[1]) ≫ fQuotCylDesc d I U F HU H0 h = HU :=
  (isPushout_fQuot_cyl d I U F).inl_desc _ _ _

theorem fQuotCylDesc_inr (HU : F.obj U ⊗ Δ[1] ⟶ E) (H0 : F.obj (zeroRS m) ⊗ Δ[1] ⟶ E)
    (h : ((fUnion d I U F).ι ▷ Δ[1]) ≫ HU = (fUnionRetr d I U F ▷ Δ[1]) ≫ H0) :
    (fQuotSec d I U F ▷ Δ[1]) ≫ fQuotCylDesc d I U F HU H0 h = H0 :=
  (isPushout_fQuot_cyl d I U F).inr_desc _ _ _

/-- The descended homotopy over a homotopy of the base. -/
theorem fQuotCylDesc_comp {E' B' : SSet.{u}} (HU : F.obj U ⊗ Δ[1] ⟶ E') (H0 : F.obj (zeroRS m) ⊗ Δ[1] ⟶ E')
    (h : ((fUnion d I U F).ι ▷ Δ[1]) ≫ HU = (fUnionRetr d I U F ▷ Δ[1]) ≫ H0) (ρ : E' ⟶ B')
    (HB : F.obj (zeroRS m) ⊗ Δ[1] ⟶ B') (hU : HU ≫ ρ = (fretr U F ▷ Δ[1]) ≫ HB) (h0 : H0 ≫ ρ = HB) :
    fQuotCylDesc d I U F HU H0 h ≫ ρ = (fQuotProj d I U F ▷ Δ[1]) ≫ HB := by
  refine (isPushout_fQuot_cyl d I U F).hom_ext ?_ ?_
  · rw [← Category.assoc, fQuotCylDesc_inl, hU, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      fQuotMap_proj]
  · rw [← Category.assoc, fQuotCylDesc_inr, h0, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
    have e : fQuotSec d I U F ≫ fQuotProj d I U F = 𝟙 _ := pushout.inr_desc _ _ _
    rw [e, MonoidalCategory.id_whiskerRight, Category.id_comp]

end Desc

section C3

variable {m n : ℕ} {d : FinPt.of m ⟶ FinPt.of n} {I : Vec m} {U : RS m}

/-- **Clause-(3) transfer along a comparison commuting with the base map and the quotient structural map only up to
compatible homotopies** (strict on the target retraction and the quotient projection), weak at every section
`V ⊆ U` and on the targets. -/
theorem C3HC_iff_of_cyl {F G : RS m ⥤ SSet.{u}} (D : C3Data d I U F) (D' : C3Data d I U G) (α : F ⟶ G)
    (β : D.E ⟶ D'.E) (γ : D.B' ⟶ D'.B') (hρ : D.ρ ≫ γ = β ≫ D'.ρ)
    (HP : fQuot d I U F ⊗ Δ[1] ⟶ D'.E) (HB : F.obj (zeroRS m) ⊗ Δ[1] ⟶ D'.B')
    (hP₀ : SSet.ι₀ ≫ HP = fPd d I U D.hcoll ≫ β) (hP₁ : SSet.ι₁ ≫ HP = fQuotHom d I U α ≫ fPd d I U D'.hcoll)
    (hB₀ : SSet.ι₀ ≫ HB = D.L0 ≫ γ) (hB₁ : SSet.ι₁ ≫ HB = α.app (zeroRS m) ≫ D'.L0)
    (hH : HP ≫ D'.ρ = (fQuotProj d I U F ▷ Δ[1]) ≫ HB)
    (hw : ∀ V : RS m, V.carrier ⊆ U.carrier → SSetW.IsWeakEquivalence (α.app V))
    (hβ : SSetW.IsWeakEquivalence β) (hγ : SSetW.IsWeakEquivalence γ) : C3HC D ↔ C3HC D' :=
  isHomotopyCartesian_iff_of_cylComparison _ _ _ _ _ _ _ _ _ _ β (α.app (zeroRS m)) γ (fQuotHom d I U α) hρ
    (fQuotHom_proj d I U α).symm HP HB hP₀ hP₁ hB₀ hB₁ hH hβ (hw _ (zeroRS_le m U)) hγ (weq_fQuotHom d I U α hw)

/-- **Clause-(3) transfer from section-level homotopies**: a homotopy `HU` on `F(U)` from `L ≫ β` to `α_U ≫ L'` and a
homotopy `HB` on the base from `L0 ≫ γ` to `α_0 ≫ L0'`, compatible with the target retraction and agreeing (through
the target zero section) on the collapse union, transfer the clause-(3) square. -/
theorem C3HC_iff_of_secCyl {F G : RS m ⥤ SSet.{u}} (D : C3Data d I U F) (D' : C3Data d I U G) (α : F ⟶ G)
    (β : D.E ⟶ D'.E) (γ : D.B' ⟶ D'.B') (hσ : D.σ ≫ β = γ ≫ D'.σ) (hρ : D.ρ ≫ γ = β ≫ D'.ρ)
    (HU : F.obj U ⊗ Δ[1] ⟶ D'.E) (HB : F.obj (zeroRS m) ⊗ Δ[1] ⟶ D'.B')
    (hU₀ : SSet.ι₀ ≫ HU = D.L ≫ β) (hU₁ : SSet.ι₁ ≫ HU = α.app U ≫ D'.L)
    (hB₀ : SSet.ι₀ ≫ HB = D.L0 ≫ γ) (hB₁ : SSet.ι₁ ≫ HB = α.app (zeroRS m) ≫ D'.L0)
    (hUρ : HU ≫ D'.ρ = (fretr U F ▷ Δ[1]) ≫ HB)
    (hUL : ((fUnion d I U F).ι ▷ Δ[1]) ≫ HU = (fUnionRetr d I U F ▷ Δ[1]) ≫ (HB ≫ D'.σ))
    (hw : ∀ V : RS m, V.carrier ⊆ U.carrier → SSetW.IsWeakEquivalence (α.app V))
    (hβ : SSetW.IsWeakEquivalence β) (hγ : SSetW.IsWeakEquivalence γ) : C3HC D ↔ C3HC D' := by
  refine C3HC_iff_of_cyl D D' α β γ hρ (fQuotCylDesc d I U F HU (HB ≫ D'.σ) hUL) HB ?_ ?_ hB₀ hB₁ ?_ hw hβ hγ
  · refine pushout.hom_ext ?_ ?_
    · rw [← Category.assoc, ← ι₀_whisker, Category.assoc, fQuotCylDesc_inl, hU₀, ← Category.assoc,
        quotMap_fPd]
    · rw [← Category.assoc, ← ι₀_whisker, Category.assoc, fQuotCylDesc_inr, ← Category.assoc, hB₀,
        ← Category.assoc, quotSec_fPd, Category.assoc, Category.assoc, hσ]
  · refine pushout.hom_ext ?_ ?_
    · rw [← Category.assoc, ← ι₁_whisker, Category.assoc, fQuotCylDesc_inl, hU₁, ← Category.assoc,
        quotMap_fQuotHom, Category.assoc, quotMap_fPd]
    · rw [← Category.assoc, ← ι₁_whisker, Category.assoc, fQuotCylDesc_inr, ← Category.assoc, hB₁,
        ← Category.assoc, quotSec_fQuotHom, Category.assoc]
      exact ((Category.assoc _ _ _).trans (congrArg (α.app (zeroRS m) ≫ ·) (quotSec_fPd d I U D'.hcoll))).symm
  · exact fQuotCylDesc_comp HU (HB ≫ D'.σ) hUL D'.ρ HB hUρ (by rw [Category.assoc, D'.hσρ, Category.comp_id])

end C3

end StableAdams.SectionedFibrationClassification.FracQ
