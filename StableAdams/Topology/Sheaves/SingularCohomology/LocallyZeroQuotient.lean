module

public import StableAdams.Topology.Sheaves.SingularCohomology.CochainPresheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular cochains modulo locally zero cochains

The presheaf `Q^n(U) = Cⁿ(U) / Cⁿ₀(U)` of singular cochains
modulo locally zero ones, on the opens of a space `X`. On hereditarily paracompact spaces it is the sheaf of
singular cochains (gluing: `qPre_glue`); flasqueness and the locality half of the sheaf condition hold on
every space and are proved here.

* `locZero k n U`: cochains on `U` vanishing on all singular simplices of some neighbourhood of every point;
  `locZero_map`: preserved by restriction;
* `qPre k n`, `qMk`: the quotient presheaf and the projection;
* **`isFlasque_qPre`**: `Qⁿ` is flasque;
* **`qPre_locality`**: a section of `Qⁿ(U)` restricting to `0` on every member of an open cover of `U` is `0`;
* `qD`, **`qD_comp`**: the induced coboundary, `d ∘ d = 0`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Simplicial StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable (k : Type u) [Field k] {X : TopCat.{u}}

lemma cochPre_map_comp_apply (n : ℕ) {W V U : Opens X} (g : W ⟶ V) (h : V ⟶ U)
    (c : (cochPre (X := X) k n).obj (op U)) :
    (cochPre k n).map (g ≫ h).op c = (cochPre k n).map g.op ((cochPre k n).map h.op c) := by
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

/-- **Locally zero cochains** on `U`. -/
def locZero (n : ℕ) (U : Opens X) : AddSubgroup ((cochPre (X := X) k n).obj (op U)) where
  carrier := {c | ∀ x ∈ U, ∃ (W : Opens X) (h : W ⟶ U), x ∈ W ∧ (cochPre k n).map h.op c = 0}
  zero_mem' x hx := ⟨U, 𝟙 U, hx, map_zero _⟩
  add_mem' {a b} ha hb x hx := by
    obtain ⟨W₁, h₁, hx₁, e₁⟩ := ha x hx
    obtain ⟨W₂, h₂, hx₂, e₂⟩ := hb x hx
    refine ⟨W₁ ⊓ W₂, homOfLE inf_le_left ≫ h₁, ⟨hx₁, hx₂⟩, ?_⟩
    have e₂' : (cochPre k n).map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂) ≫ h₂).op b = 0 := by
      rw [cochPre_map_comp_apply, e₂, map_zero]
    have hh : homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ h₁ = homOfLE inf_le_right ≫ h₂ := Subsingleton.elim _ _
    rw [map_add, cochPre_map_comp_apply, e₁, map_zero, zero_add, hh, e₂']
  neg_mem' {a} ha x hx := by
    obtain ⟨W, h, hxW, e⟩ := ha x hx
    exact ⟨W, h, hxW, by rw [map_neg, e, neg_zero]⟩

variable {k}

lemma locZero_map (n : ℕ) {V U : Opens X} (i : V ⟶ U) {c : (cochPre (X := X) k n).obj (op U)}
    (hc : c ∈ locZero k n U) : (cochPre k n).map i.op c ∈ locZero k n V := by
  intro x hx
  obtain ⟨W, h, hxW, e⟩ := hc x (leOfHom i hx)
  refine ⟨W ⊓ V, homOfLE inf_le_right, ⟨hxW, hx⟩, ?_⟩
  have hh : homOfLE (inf_le_right : W ⊓ V ≤ V) ≫ i = homOfLE inf_le_left ≫ h := Subsingleton.elim _ _
  rw [← cochPre_map_comp_apply, hh, cochPre_map_comp_apply, e, map_zero]

variable (k)

/-- **The presheaf `Qⁿ = Cⁿ / Cⁿ₀`.** -/
def qPre (n : ℕ) : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of ((cochPre (X := X) k n).obj (op U.unop) ⧸ locZero k n U.unop)
  map {U V} i := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ ((cochPre k n).map i).hom
    (fun c hc => locZero_map n i.unop hc))
  map_id U := by
    ext c
    change (QuotientAddGroup.mk ((cochPre k n).map (𝟙 U) c) : _ ⧸ _) = QuotientAddGroup.mk c
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {U V W} i j := by
    ext c
    change (QuotientAddGroup.mk ((cochPre k n).map (i ≫ j) c) : _ ⧸ _) =
      QuotientAddGroup.mk ((cochPre k n).map j ((cochPre k n).map i c))
    rw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

/-- The projection `Cⁿ ⟶ Qⁿ`. -/
def qMk (n : ℕ) : cochPre (X := X) k n ⟶ qPre k n where
  app U := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (locZero k n U.unop))
  naturality _ _ _ := rfl

lemma qMk_app (n : ℕ) (U : Opens X) (c : (cochPre (X := X) k n).obj (op U)) :
    (qMk k n).app (op U) c = (QuotientAddGroup.mk c : _ ⧸ locZero k n U) := rfl

/-- **`Qⁿ` is flasque.** -/
theorem isFlasque_qPre (n : ℕ) : TopCat.Presheaf.IsFlasque (qPre (X := X) k n) where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H c =>
      have h := (AddCommGrpCat.epi_iff_surjective _).1 ((isFlasque_cochPre (X := X) k n).epi i)
      obtain ⟨c', hc'⟩ := h c
      exact ⟨QuotientAddGroup.mk c', by rw [← hc']; rfl⟩

/-- **Locality**: a section of `Qⁿ(U)` vanishing on every member of an open cover of `U` is `0`. -/
theorem qPre_locality (n : ℕ) {U : Opens X} {ι : Type*} (V : ι → Opens X) (hV : ∀ i, V i ≤ U)
    (hcov : ∀ x ∈ U, ∃ i, x ∈ V i) (q : (qPre (X := X) k n).obj (op U))
    (hq : ∀ i, (qPre k n).map (homOfLE (hV i)).op q = 0) : q = 0 := by
  induction q using QuotientAddGroup.induction_on with
  | H c =>
    apply (QuotientAddGroup.eq_zero_iff c).2
    intro x hx
    obtain ⟨i, hxi⟩ := hcov x hx
    have hi : (cochPre k n).map (homOfLE (hV i)).op c ∈ locZero k n (V i) :=
      (QuotientAddGroup.eq_zero_iff _).1 (hq i)
    obtain ⟨W, h, hxW, e⟩ := hi x hxi
    exact ⟨W, h ≫ homOfLE (hV i), hxW, by rw [cochPre_map_comp_apply, e]⟩

/-- **The induced coboundary** `Qⁿ ⟶ Q^{n+1}`. -/
def qD (n : ℕ) : qPre (X := X) k n ⟶ qPre k (n + 1) where
  app U := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ ((cochD k n).app U).hom (fun c hc x hx => by
    obtain ⟨W, h, hxW, e⟩ := hc x hx
    refine ⟨W, h, hxW, ?_⟩
    have := congrArg (fun f => f c) (congrArg ConcreteCategory.hom ((cochD (X := X) k n).naturality h.op))
    simp only [ConcreteCategory.comp_apply] at this
    rw [← this, e, map_zero]))
  naturality {U V} i := by
    ext q
    induction q using QuotientAddGroup.induction_on with
    | H c =>
      change (QuotientAddGroup.mk ((cochD k n).app V ((cochPre k n).map i c)) : _ ⧸ _) =
        QuotientAddGroup.mk ((cochPre k (n + 1)).map i ((cochD k n).app U c))
      have := congrArg (fun f => f c) (congrArg ConcreteCategory.hom ((cochD (X := X) k n).naturality i))
      simp only [ConcreteCategory.comp_apply] at this
      rw [this]

/-- **`d ∘ d = 0` on `Q`.** -/
theorem qD_comp (n : ℕ) : qD (X := X) k n ≫ qD k (n + 1) = 0 := by
  ext U q
  induction q using QuotientAddGroup.induction_on with
  | H c =>
    change (QuotientAddGroup.mk ((cochD k (n + 1)).app U ((cochD k n).app U c)) : _ ⧸ _) = 0
    have := congrArg (fun f => f c) (congrArg ConcreteCategory.hom
      (congrArg (fun φ => NatTrans.app φ U) (cochD_comp (X := X) k n)))
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at this
    rw [this]
    rfl

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
