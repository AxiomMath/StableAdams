module

public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import StableAdams.AlgebraicTopology.Quasicategory.Core.Components
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.MarkedRectangle
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Currying into function complexes and evaluations

* `curryM G : X ⟶ E^K` for `G : K × X → E`, with `yonedaEquiv (e ≫ curryM G) = (K ◁ e) ≫ G`;
* `evalAt k : E^K ⟶ E`, evaluation at a vertex `k` of `K`;
* `evM : E^{Δ[1]} × Δ[1] ⟶ E`, evaluation of paths;
* edges of nerves of arbitrary categories given by isomorphisms are equivalences (for `J`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe v u

namespace PW

open SSet FunComplex QCat

/-- **Currying** `K × X → E` into `X → E^K`. -/
def curryM {K X E : SSet.{u}} (G : K ⊗ X ⟶ E) : X ⟶ mapObj K E where
  app U := ↾fun x => (K ◁ (SSet.yonedaEquiv (X := X) (n := U.unop)).symm x) ≫ G
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (K ◁ SSet.yonedaEquiv.symm (X.map θ x)) ≫ G =
      (K ◁ SSet.stdSimplex.map θ.unop) ≫ (K ◁ SSet.yonedaEquiv.symm x) ≫ G
    rw [show θ = θ.unop.op from rfl, ← yonedaEquiv_symm_naturality_left, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rfl

lemma curryM_edge {K X E : SSet.{u}} (G : K ⊗ X ⟶ E) {n : ℕ} (e : (Δ[n] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (e ≫ curryM G) = (K ◁ e) ≫ G := by
  rw [yonedaEquiv_comp]
  change (K ◁ SSet.yonedaEquiv.symm (SSet.yonedaEquiv e)) ≫ G = _
  rw [Equiv.symm_apply_apply]

lemma curryM_comp {K X X' E : SSet.{u}} (G : K ⊗ X ⟶ E) (g : X' ⟶ X) : g ≫ curryM G = curryM ((K ◁ g) ≫ G) := by
  ext U x
  change (K ◁ SSet.yonedaEquiv.symm (g.app _ x)) ≫ G = (K ◁ SSet.yonedaEquiv.symm x) ≫ (K ◁ g) ≫ G
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← SSet.yonedaEquiv_symm_comp]

/-- **Evaluation at a vertex** `k : E^K → E`. -/
noncomputable def evalAt {K E : SSet.{u}} (k : K _⦋0⦌) : mapObj K E ⟶ E where
  app U := ↾fun f => SSet.yonedaEquiv (lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ≫ f)
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    let f' : K ⊗ SSet.stdSimplex.obj U.unop ⟶ E := f
    change SSet.yonedaEquiv (lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ≫
        (K ◁ SSet.stdSimplex.map θ.unop) ≫ f') =
      E.map θ (SSet.yonedaEquiv (lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ≫ f'))
    rw [show θ = θ.unop.op from rfl, SSet.yonedaEquiv_naturality, ← Category.assoc, ← Category.assoc]
    congr 2

/-- **Evaluation of paths** `E^{Δ[1]} × Δ[1] → E`. -/
noncomputable def evM (E : SSet.{u}) : pathObj E ⊗ Δ[1] ⟶ E where
  app U := ↾fun p => SSet.yonedaEquiv (lift ((SSet.yonedaEquiv (X := Δ[1]) (n := U.unop)).symm p.2) (𝟙 _) ≫ p.1)
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    let h : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ E := p.1
    change SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map θ p.2)) (𝟙 _) ≫
        (Δ[1] ◁ SSet.stdSimplex.map θ.unop) ≫ h) =
      E.map θ (SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm p.2) (𝟙 _) ≫ h))
    rw [show θ = θ.unop.op from rfl, SSet.yonedaEquiv_naturality, ← Category.assoc, ← Category.assoc]
    congr 2

/-! ### Equivalence edges in nerves -/

section NerveIso

variable {B : Type u} [Category.{v} B]

/-- A `1`-simplex of a nerve. -/
abbrev m1 {x y : B} (f : x ⟶ y) : (nerve B) _⦋1⦌ := ComposableArrows.mk₁ f
/-- A `2`-simplex of a nerve. -/
abbrev m2 {x y z : B} (f : x ⟶ y) (g : y ⟶ z) : (nerve B) _⦋2⦌ := ComposableArrows.mk₂ f g
/-- A vertex of a nerve. -/
abbrev m0 (x : B) : (nerve B) _⦋0⦌ := ComposableArrows.mk₀ x

variable {x y z : B} (f : x ⟶ y) (g : y ⟶ z)

lemma m2_δ2 : (nerve B).δ 2 (m2 f g) = m1 f := nerve.δ₂_mk₂_eq f g
lemma m2_δ0 : (nerve B).δ 0 (m2 f g) = m1 g := nerve.δ₀_mk₂_eq f g
lemma m2_δ1 : (nerve B).δ 1 (m2 f g) = m1 (f ≫ g) := nerve.δ₁_mk₂_eq f g
lemma m1_δ1 : (nerve B).δ 1 (m1 f) = m0 x := ComposableArrows.ext₀ rfl
lemma m1_δ0 : (nerve B).δ 0 (m1 f) = m0 y := ComposableArrows.ext₀ rfl
lemma m0_σ0 : (nerve B).σ 0 (m0 x) = m1 (𝟙 x) := nerve.σ₀_mk₀_eq x

/-- **Edges of a nerve given by isomorphisms are equivalences** (any hom universe). -/
theorem isEquivEdge_nerve_iso' [IsIso f] : IsEquivEdge (SSet.Edge.mk' (m1 f)) := by
  have h := Core.isEquivEdge_of_inverse (Y := nerve B) (SSet.yonedaEquiv.symm (m1 f))
    (SSet.yonedaEquiv.symm (m1 (inv f))) (SSet.yonedaEquiv.symm (m2 f (inv f)))
    (SSet.yonedaEquiv.symm (m2 (inv f) f))
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, m2_δ2])
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, m2_δ0])
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, m2_δ1, IsIso.hom_inv_id,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.σ_comp_yonedaEquiv_symm, m1_δ1, m0_σ0])
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, m2_δ2])
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, m2_δ0])
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, m2_δ1, IsIso.inv_hom_id,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.σ_comp_yonedaEquiv_symm, m1_δ0, m0_σ0])
  exact MarkedRect.isEquivEdge_of_eq (Equiv.apply_symm_apply _ _) h

end NerveIso

/-- **The edge `Δ[1] ↪ J` is an equivalence edge of `J`.** -/
theorem isEquivEdge_ΔJ : IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv Core.ΔJ.{u})) := by
  have h : SSet.yonedaEquiv Core.ΔJ.{u} =
      m1 (B := 𝒥.{u}) (x := ⟨ULift.up 0⟩) (y := ⟨ULift.up 1⟩) default :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  rw [h]
  have : IsIso (X := (⟨ULift.up 0⟩ : 𝒥.{u})) (Y := ⟨ULift.up 1⟩) default :=
    ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact isEquivEdge_nerve_iso' _

end PW

end StableAdams.SectionedFibrationClassification
