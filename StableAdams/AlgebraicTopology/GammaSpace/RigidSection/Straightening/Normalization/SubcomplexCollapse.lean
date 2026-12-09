module

public import StableAdams.Topology.Homotopy.HomotopyPullback.KanReplacement
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Reindex

@[expose] public section

/-!
# The quotient of a simplicial set by a subcomplex

For a subcomplex `Z ⊆ X`, `collapse Z = X ⊔_Z Δ[0]` is the quotient, with quotient map `collapseπ`.
A map `f` with `Z.image f ≤ Z'` descends to `collapseMap f h`, compatibly with the quotient maps
(`collapseπ_map`), and the identity descends to the identity (`collapseMap_id`).
-/

open CategoryTheory Limits SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.FixedSmashData
  StableAdams.SectionedFibrationClassification.KBar StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

section Collapse

variable {X Y W : SSet.{u}}

/-- **The quotient `X / Z = X ⊔_Z Δ[0]`.** -/
abbrev collapse (Z : X.Subcomplex) : SSet.{u} :=
  pushout Z.ι (SSet.stdSimplex.isTerminalObj₀.from (Z : SSet.{u}))

/-- The quotient map `X ⟶ X / Z`. -/
abbrev collapseπ (Z : X.Subcomplex) : X ⟶ collapse Z := pushout.inl _ _

/-- **Descent of a map** `f` with `f(Z) ⊆ Z'` to the quotients. -/
def collapseMap {Z : X.Subcomplex} {Z' : Y.Subcomplex} (f : X ⟶ Y) (h : Z.image f ≤ Z') :
    collapse Z ⟶ collapse Z' :=
  pushout.desc (f ≫ collapseπ Z') (pushout.inr _ _) (by
    have h' : Subcomplex.range (Z.ι ≫ f) ≤ Z' := by rwa [← Subcomplex.image_eq_range]
    have e : Z.ι ≫ f = Subcomplex.lift (Z.ι ≫ f) h' ≫ Z'.ι := (Subcomplex.lift_ι _ _).symm
    rw [← Category.assoc, e, Category.assoc, pushout.condition, ← Category.assoc]
    all_goals first | rfl | (congr 1; exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

@[reassoc (attr := simp)]
lemma collapseπ_map {Z : X.Subcomplex} {Z' : Y.Subcomplex} (f : X ⟶ Y) (h : Z.image f ≤ Z') :
    collapseπ Z ≫ collapseMap f h = f ≫ collapseπ Z' :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma collapse_inr_map {Z : X.Subcomplex} {Z' : Y.Subcomplex} (f : X ⟶ Y) (h : Z.image f ≤ Z') :
    pushout.inr _ _ ≫ collapseMap f h = pushout.inr _ _ :=
  pushout.inr_desc _ _ _

lemma collapseMap_id (Z : X.Subcomplex) (h : Z.image (𝟙 X) ≤ Z) :
    collapseMap (𝟙 X) h = 𝟙 (collapse Z) := by
  apply pushout.hom_ext
  · change collapseπ Z ≫ _ = collapseπ Z ≫ 𝟙 _
    rw [collapseπ_map, Category.id_comp, Category.comp_id]
  · rw [collapse_inr_map, Category.comp_id]

end Collapse

variable (p : ℕ) [_root_.Fact p.Prime]
variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [Fintype A] {a₀ : A} {I : NatGrade A a₀}

end StableAdams.ArithmeticFractureSquare.ModP
