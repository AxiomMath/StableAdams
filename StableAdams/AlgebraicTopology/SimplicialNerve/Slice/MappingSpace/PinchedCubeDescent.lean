module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Right
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeComplexKan
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Descent to the positive pinched cube with parameters, and cone families

* `descNF`: a map `(Y ⊗ Qⁿ) ⊗ Z → E` constant on the positive relations of `Qⁿ` descends to
  `(Y ⊗ Sⁿ₊) ⊗ Z → E`, `((y, nf z), w) ↦ F((y, z), w)` (the degreewise quotient presentation
  `Sⁿ₊ × Y × Z` of the parametrized pinched cube; the relations act only on the cube factor).
* `ofFam`: a cone family over `Y` is a map `Y → G_d(A)`, inverse to `toFam`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched CoherentMapRes

/-! ### Descent along the normal form -/

section Desc

variable {n : ℕ} {Y Z E : SSet.{v}}

lemma nf_imp {U : SimplexCategoryᵒᵖ} (P : (cube.{v} n).obj U → Prop) (hP : ∀ z z', Rel (lab.{v} (n := n)) z z' → (P z ↔ P z'))
    {z z' : (cube.{v} n).obj U} (h : nf lab z = nf lab z') : P z ↔ P z' := by
  have key : ∀ x : (cube.{v} n).obj U, P x ↔ P (rep lab (nf lab x)) := fun x => by
    rcases rel_rep lab lab_ne_bot lab_surj (lab_injective n) x with e | e
    · exact e ▸ Iff.rfl
    · exact hP _ _ e
  rw [key z, key z', h]

/-- **A positive-relation invariant map on `(Y ⊗ Qⁿ) ⊗ Z` is invariant under equality of normal forms.** -/
lemma eq_of_nf (F : (Y ⊗ cube.{v} n) ⊗ Z ⟶ E)
    (hF : ∀ (U : SimplexCategoryᵒᵖ) y (z z' : (cube.{v} n).obj U) w, Rel (lab.{v} (n := n)) z z' →
      F.app U (((y, z), w) : ((Y ⊗ cube.{v} n) ⊗ Z : SSet.{v}).obj U) = F.app U ((y, z'), w))
    {U : SimplexCategoryᵒᵖ} (y : Y.obj U) {z z' : (cube.{v} n).obj U} (w : Z.obj U) (h : nf lab z = nf lab z') :
    F.app U (((y, z), w) : ((Y ⊗ cube.{v} n) ⊗ Z : SSet.{v}).obj U) = F.app U ((y, z'), w) := by
  have := nf_imp (U := U) (fun x => F.app U (((y, z), w) : ((Y ⊗ cube.{v} n) ⊗ Z : SSet.{v}).obj U) =
    F.app U ((y, x), w)) (fun x x' hr => by rw [hF U y x x' w hr]) h
  exact this.1 rfl

/-- **Descent to `(Y ⊗ Sⁿ₊) ⊗ Z`.** -/
noncomputable def descNF (F : (Y ⊗ cube.{v} n) ⊗ Z ⟶ E)
    (hF : ∀ (U : SimplexCategoryᵒᵖ) y (z z' : (cube.{v} n).obj U) w, Rel (lab.{v} (n := n)) z z' →
      F.app U (((y, z), w) : ((Y ⊗ cube.{v} n) ⊗ Z : SSet.{v}).obj U) = F.app U ((y, z'), w)) :
    (Y ⊗ SpU.{v} n) ⊗ Z ⟶ E where
  app U := ↾fun ysw => F.app U (((ysw.1.1, rep lab ysw.1.2), ysw.2) : ((Y ⊗ cube.{v} n) ⊗ Z : SSet.{v}).obj U)
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun ysw => ?_
    obtain ⟨⟨y, s⟩, w⟩ := ysw
    change F.app V (((Y.map θ y, rep lab ((flagSSet _).map θ s)), Z.map θ w) : ((Y ⊗ cube.{v} n) ⊗ Z : SSet.{v}).obj V) =
      E.map θ (F.app U (((y, rep lab s), w) : ((Y ⊗ cube.{v} n) ⊗ Z : SSet.{v}).obj U))
    refine (eq_of_nf F hF (Y.map θ y) (Z.map θ w) (z' := (cube.{v} n).map θ (rep lab s)) ?_).trans
      (NatTrans.naturality_apply F θ (((y, rep lab s), w) : ((Y ⊗ cube.{v} n) ⊗ Z : SSet.{v}).obj U))
    change nf lab (rep lab (s.restrict θ.unop.toOrderHom)) = nf lab ((cube.{v} n).map θ (rep lab s))
    erw [nf_rep lab lab_ne_bot lab_surj, nf_map, nf_rep lab lab_ne_bot lab_surj]

lemma descNF_app (F : (Y ⊗ cube.{v} n) ⊗ Z ⟶ E) (hF) {U : SimplexCategoryᵒᵖ} (y : Y.obj U) (z : (cube.{v} n).obj U)
    (w : Z.obj U) :
    (descNF F hF).app U (((y, nf lab z), w) : ((Y ⊗ SpU.{v} n) ⊗ Z : SSet.{v}).obj U) =
      F.app U (((y, z), w) : ((Y ⊗ cube.{v} n) ⊗ Z : SSet.{v}).obj U) := by
  change F.app U (((y, rep lab (nf lab z)), w) : ((Y ⊗ cube.{v} n) ⊗ Z : SSet.{v}).obj U) = _
  exact eq_of_nf F hF y w (nf_rep lab lab_ne_bot lab_surj _)

lemma descNF_app' (F : (Y ⊗ cube.{v} n) ⊗ Z ⟶ E) (hF) {U : SimplexCategoryᵒᵖ} (y : Y.obj U) (s : (SpU.{v} n).obj U)
    (w : Z.obj U) :
    (descNF F hF).app U (((y, s), w) : ((Y ⊗ SpU.{v} n) ⊗ Z : SSet.{v}).obj U) =
      F.app U (((y, rep lab s), w) : ((Y ⊗ cube.{v} n) ⊗ Z : SSet.{v}).obj U) := rfl

/-- Maps out of `(Y ⊗ Sⁿ₊) ⊗ Z` are determined on normal forms. -/
lemma descNF_ext {g g' : (Y ⊗ SpU.{v} n) ⊗ Z ⟶ E}
    (h : ∀ (U : SimplexCategoryᵒᵖ) y (z : (cube.{v} n).obj U) w,
      g.app U (((y, nf lab z), w) : ((Y ⊗ SpU.{v} n) ⊗ Z : SSet.{v}).obj U) = g'.app U ((y, nf lab z), w)) : g = g' := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun ysw => ?_)
  obtain ⟨⟨y, s⟩, w⟩ := ysw
  have := h U y (rep lab s) w
  erw [nf_rep lab lab_ne_bot lab_surj] at this
  exact this

end Desc

/-! ### Cone families are maps into `G_d(A)` -/

section OfFam

variable {O : Type u} [EnrichedCategory SSet.{v} O] {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex}
  {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A : O} {Y : SSet.{v}}

/-- **The map `Y → G_d(A)` of a cone family over `Y`.** -/
noncomputable def ofFam (g : Fam K d A Y) (hg : IsCone g) : Y ⟶ G K d A where
  app U := ↾fun y => ⟨g.pull (yonedaEquiv.symm y), hg.pull _⟩
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun y => G_ext ?_
    change g.pull (yonedaEquiv.symm (Y.map θ y)) = (g.pull (yonedaEquiv.symm y)).pull (SSet.stdSimplex.map θ.unop)
    rw [← Fam.pull_comp]
    congr 1
    exact (yonedaEquiv_symm_naturality_left θ.unop y).symm

lemma toFam_ofFam (g : Fam K d A Y) (hg : IsCone g) : toFam (ofFam g hg) = g := by
  funext t B h
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun yc => ?_)
  obtain ⟨y, c⟩ := yc
  change (g t B h).app U (((yonedaEquiv.symm y).app U (ProductCone.idS U), c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) = _
  congr 2
  exact yonedaEquiv_symm_app_id y

lemma ofFam_toFam (φ : Y ⟶ G K d A) : ofFam (toFam φ) (isCone_toFam φ) = φ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => G_ext ?_)
  funext t B h
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun sc => ?_)
  obtain ⟨s, c⟩ := sc
  change (toFam φ t B h).app V (((yonedaEquiv.symm y).app V s, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj V) =
    ((φ.app U y).1 t B h).app V ((s, c) : (SSet.stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj V)
  rw [app_eq_toFam φ y t B h s c]
  congr 2

/-- Maps into `G_d(A)` are determined by their cone families. -/
lemma toFam_injective {φ ψ : Y ⟶ G K d A} (h : toFam φ = toFam ψ) : φ = ψ := by
  rw [← ofFam_toFam φ, ← ofFam_toFam ψ]
  congr 1

end OfFam

end SufComma

end StableAdams.SectionedFibrationClassification
