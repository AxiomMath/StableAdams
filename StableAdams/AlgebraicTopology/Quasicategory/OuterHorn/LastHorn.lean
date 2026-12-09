module

public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.RightKan
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal

@[expose] public section

/-!
# Relative last horns with an invertible last edge

Dual to the relative initial-horn theorem: for an inner fibration `p : E → S` over a quasicategory,
every relative `Λ^N[N]` problem (`N ≥ 2`) whose edge `(N - 1) N` has an inverse with both inverse
triangles in `E` has a filler over its base simplex. Proof: reverse the whole lifting square. Reversal
preserves inner fibrations and quasicategories, sends `Λ^N[N]` to `Λ^0[N]`, the last edge `e` to the
reversed first edge, and the triangles `α = (e, g, 1)`, `β = (g, e, 1)` to `β^rev = (e^rev, g^rev, 1)`
and `α^rev = (g^rev, e^rev, 1)`; fill by the initial-horn theorem and reverse back.
-/

open CategoryTheory Simplicial Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet

/-! ### Reversal of simplices -/

lemma map_opIso_inv {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : stdSimplex.map f ≫ (stdSimplex.opIso.{u} ⦋n⦌).inv =
    (stdSimplex.opIso ⦋m⦌).inv ≫ opFunctor.map (stdSimplex.map (SimplexCategory.rev.map f)) := by
  ext ⟨⟨d⟩⟩ x
  apply stdSimplex.ext
  intro j
  change (f.toOrderHom (x j.rev)).rev = (SimplexCategory.rev.map f).toOrderHom ((x j.rev).rev)
  simp [SimplexCategory.rev_map_apply]

lemma δ_opIso_inv {n : ℕ} (i : Fin (n + 2)) :
    stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋n + 1⦌).inv =
      (stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
  ext ⟨⟨d⟩⟩ x
  apply stdSimplex.ext
  intro j
  change (Fin.succAbove i (x j.rev)).rev = Fin.succAbove i.rev (x j.rev).rev
  exact Fin.rev_succAbove _ _

lemma σ_opIso_inv {n : ℕ} (i : Fin (n + 1)) :
    stdSimplex.σ i ≫ (stdSimplex.opIso.{u} ⦋n⦌).inv =
      (stdSimplex.opIso ⦋n + 1⦌).inv ≫ opFunctor.map (stdSimplex.σ i.rev) := by
  ext ⟨⟨d⟩⟩ x
  apply stdSimplex.ext
  intro j
  change (Fin.predAbove i (x j.rev)).rev = Fin.predAbove i.rev (x j.rev).rev
  exact Fin.rev_predAbove _ _

lemma opop_opIso (n : ℕ) : opFunctorCompOpFunctorIso.{u}.inv.app (Δ[n]) ≫ opFunctor.map (stdSimplex.opIso ⦋n⦌).hom =
    (stdSimplex.opIso ⦋n⦌).inv := by
  ext ⟨⟨d⟩⟩ x
  apply stdSimplex.ext
  intro j
  rfl

lemma op_unit_counit (X : SSet.{u}) : opFunctor.map (opFunctorCompOpFunctorIso.inv.app X) ≫
    opFunctorCompOpFunctorIso.hom.app (opFunctor.obj X) = 𝟙 _ := rfl

/-- **Reversal of a simplex** `x : Δ[n] → E` to `x^rev : Δ[n] → Eᵒᵖ`. -/
noncomputable def revMap {n : ℕ} {E : SSet.{u}} (x : (Δ[n] : SSet.{u}) ⟶ E) : (Δ[n] : SSet.{u}) ⟶ opFunctor.obj E :=
  (stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map x

/-- **Faces of reversed simplices**: `dᵢ(x^rev) = (d_{n-i} x)^rev`. -/
lemma δ_revMap {n : ℕ} {E : SSet.{u}} (x : (Δ[n + 1] : SSet.{u}) ⟶ E) (i : Fin (n + 2)) :
    stdSimplex.δ i ≫ revMap x = revMap (stdSimplex.δ i.rev ≫ x) := by
  rw [revMap, revMap, ← Category.assoc, δ_opIso_inv, Category.assoc, ← Functor.map_comp]

/-- **Degeneracies of reversed simplices**: `sᵢ(x^rev) = (s_{n-i} x)^rev`. -/
lemma σ_revMap {n : ℕ} {E : SSet.{u}} (x : (Δ[n] : SSet.{u}) ⟶ E) (i : Fin (n + 1)) :
    stdSimplex.σ i ≫ revMap x = revMap (stdSimplex.σ i.rev ≫ x) := by
  rw [revMap, revMap, ← Category.assoc, σ_opIso_inv, Category.assoc, ← Functor.map_comp]

/-! ### Reversal of the base -/

lemma quasicategory_op (S : SSet.{u}) [Quasicategory S] : Quasicategory (opFunctor.obj S) :=
  (quasicategory_iff_of_isTerminal (opFunctor.map (terminal.from S)) isTerminal_op_terminal).2
    ⟨(innerFibrations_op_iff _).2 (mem_innerFibrations _)⟩

/-- The last edge `(N - 1) N : Δ[1] → Λ^N[N]`. -/
def hornEdgeLast (N : ℕ) (hN : 2 ≤ N) : (Δ[1] : SSet.{u}) ⟶ (horn.{u} N (Fin.last N) : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun i => ⟨N - 1 + i, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
      fun i i' h => show N - 1 + i.val ≤ N - 1 + i'.val by have : i.val ≤ i'.val := h; omega⟩ :
        SimplexCategory.mk 1 ⟶ SimplexCategory.mk N)) (by
    rintro U _ ⟨x, rfl⟩
    rw [mem_horn_iff_notMem_range (d := U.unop.len)]
    refine ⟨0, by simp [Fin.ext_iff]; omega, fun ⟨l, hl⟩ => ?_⟩
    have := congrArg Fin.val hl
    change N - 1 + ((stdSimplex.objEquiv x).toOrderHom l).val = 0 at this
    omega)

lemma rev_map_edge01 (N : ℕ) (hN : 2 ≤ N) :
    SimplexCategory.rev.map (SimplexCategory.Hom.mk
      ⟨fun i => ⟨i, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
        fun i i' h => show i.val ≤ i'.val from h⟩ : SimplexCategory.mk 1 ⟶ SimplexCategory.mk N) =
    (SimplexCategory.Hom.mk
      ⟨fun i => ⟨N - 1 + i, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
        fun i i' h => show N - 1 + i.val ≤ N - 1 + i'.val by have : i.val ≤ i'.val := h; omega⟩ :
          SimplexCategory.mk 1 ⟶ SimplexCategory.mk N) := by
  ext i : 3
  simp only [SimplexCategory.rev_map_apply, SimplexCategory.Hom.toOrderHom_mk]
  apply Fin.ext
  fin_cases i
  · change N - 1 = N - 1 + 0; omega
  · change N - 0 = N - 1 + 1; omega

/-- `Λ^N[N]` written as `Λ^{rev 0}[N]` (definitionally the same horn). -/
abbrev hornEdgeLast' (N : ℕ) (hN : 2 ≤ N) : (Δ[1] : SSet.{u}) ⟶ (horn.{u} N (Fin.rev 0) : SSet.{u}) :=
  hornEdgeLast N hN

theorem hornLast_lift_aux {E S : SSet.{u}} (p : E ⟶ S) [InnerFibration p] [Quasicategory S]
    {N : ℕ} (hN : 2 ≤ N) (a : (horn.{u} N (Fin.rev 0) : SSet.{u}) ⟶ E) (b : (Δ[N] : SSet.{u}) ⟶ S)
    (hab : a ≫ p = (horn N (Fin.rev 0)).ι ≫ b) (g : (Δ[1] : SSet.{u}) ⟶ E) (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = hornEdgeLast' N hN ≫ a) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ hornEdgeLast' N hN ≫ a)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = hornEdgeLast' N hN ≫ a)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ hornEdgeLast' N hN ≫ a) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ E, (horn N (Fin.rev 0)).ι ≫ l = a ∧ l ≫ p = b := by
  have : InnerFibration (opFunctor.map p) := ⟨(innerFibrations_op_iff p).2 (mem_innerFibrations p)⟩
  have : Quasicategory (opFunctor.obj S) := quasicategory_op S
  let Λ0 := horn.{u} N 0
  let Λ := horn.{u} N (Fin.rev 0)
  let ι' := opFunctorCompOpFunctorIso.{u}
  let e := hornEdgeLast' N hN ≫ a
  -- the reversed problem
  let a₁ : ((Λ0 : SSet.{u}) : SSet.{u}).op ⟶ E := hornOpLift N 0 ≫ a
  let a₂ : (Λ0 : SSet.{u}) ⟶ opFunctor.obj E := ι'.inv.app _ ≫ opFunctor.map a₁
  have hlift : hornOpLift.{u} N 0 ≫ Λ.ι = opFunctor.map Λ0.ι ≫ (stdSimplex.opIso ⦋N⦌).hom := rfl
  have nat : Λ0.ι ≫ ι'.inv.app (Δ[N] : SSet.{u}) = ι'.inv.app (Λ0 : SSet.{u}) ≫ opFunctor.map (opFunctor.map Λ0.ι) :=
    ι'.inv.naturality Λ0.ι
  have hab₂ : a₂ ≫ opFunctor.map p = Λ0.ι ≫ revMap b := by
    have step : opFunctor.map a₁ ≫ opFunctor.map p =
        opFunctor.map (opFunctor.map Λ0.ι) ≫ opFunctor.map (stdSimplex.opIso ⦋N⦌).hom ≫ opFunctor.map b := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      change hornOpLift N 0 ≫ a ≫ p = _
      exact (congrArg (fun t => hornOpLift N 0 ≫ t) hab).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ b) hlift).trans (Category.assoc _ _ _)))
    calc a₂ ≫ opFunctor.map p = ι'.inv.app _ ≫ (opFunctor.map a₁ ≫ opFunctor.map p) := Category.assoc _ _ _
      _ = (ι'.inv.app _ ≫ opFunctor.map (opFunctor.map Λ0.ι)) ≫ opFunctor.map (stdSimplex.opIso ⦋N⦌).hom ≫
          opFunctor.map b := by rw [step, Category.assoc]
      _ = Λ0.ι ≫ (ι'.inv.app (Δ[N] : SSet.{u}) ≫ opFunctor.map (stdSimplex.opIso ⦋N⦌).hom) ≫ opFunctor.map b := by
          rw [← nat]; try simp only [Category.assoc]
      _ = Λ0.ι ≫ revMap b := by rw [opop_opIso]; rfl
  -- the reversed first edge
  have hedge : hornEdge N hN ≫ a₂ = revMap e := by
    have hmono : Mono (opFunctor.map Λ.ι) := Functor.map_mono opEquivalence.functor Λ.ι
    have hlift' : opFunctor.map (hornOpLift N 0) ≫ opFunctor.map Λ.ι =
        opFunctor.map (opFunctor.map Λ0.ι) ≫ opFunctor.map (stdSimplex.opIso ⦋N⦌).hom := by
      rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ hlift
    have key : hornEdge N hN ≫ ι'.inv.app (Λ0 : SSet.{u}) ≫ opFunctor.map (hornOpLift N 0) =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (hornEdgeLast' N hN) := by
      rw [← cancel_mono (opFunctor.map Λ.ι)]
      calc (hornEdge N hN ≫ ι'.inv.app (Λ0 : SSet.{u}) ≫ opFunctor.map (hornOpLift N 0)) ≫ opFunctor.map Λ.ι
          = hornEdge N hN ≫ ι'.inv.app (Λ0 : SSet.{u}) ≫ opFunctor.map (opFunctor.map Λ0.ι) ≫
              opFunctor.map (stdSimplex.opIso ⦋N⦌).hom := by
            rw [Category.assoc, Category.assoc, hlift']
        _ = (hornEdge N hN ≫ Λ0.ι) ≫ (ι'.inv.app (Δ[N] : SSet.{u}) ≫ opFunctor.map (stdSimplex.opIso ⦋N⦌).hom) := by
            rw [← Category.assoc (ι'.inv.app (Λ0 : SSet.{u})), ← nat]; try simp only [Category.assoc]
        _ = stdSimplex.map _ ≫ (stdSimplex.opIso ⦋N⦌).inv := by rw [opop_opIso]; rfl
        _ = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.map _) := by
            rw [map_opIso_inv, rev_map_edge01 N hN]
        _ = ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (hornEdgeLast' N hN)) ≫ opFunctor.map Λ.ι := by
            rw [Category.assoc, ← Functor.map_comp]; rfl
    calc hornEdge N hN ≫ a₂ = (hornEdge N hN ≫ ι'.inv.app (Λ0 : SSet.{u}) ≫ opFunctor.map (hornOpLift N 0)) ≫
          opFunctor.map a := by
          change hornEdge N hN ≫ ι'.inv.app (Λ0 : SSet.{u}) ≫ opFunctor.map (hornOpLift N 0 ≫ a) = _
          rw [Functor.map_comp]; simp only [Category.assoc]
      _ = revMap e := by
          rw [key, Category.assoc, ← Functor.map_comp]; rfl
  -- reversed inverse data
  have r2 : (2 : Fin 3).rev = 0 := rfl
  have r0 : (0 : Fin 3).rev = 2 := rfl
  have r1 : (1 : Fin 3).rev = 1 := rfl
  have s0 : (0 : Fin 1).rev = 0 := rfl
  have e1 : (1 : Fin 2).rev = 0 := rfl
  have e0 : (0 : Fin 2).rev = 1 := rfl
  obtain ⟨l₂, hl₁, hl₂⟩ := hornZero_lift_gen (opFunctor.map p) hN a₂ (revMap b) hab₂ (revMap g)
    (revMap β) (revMap α)
    (by rw [hedge, δ_revMap, r2, hβ₀])
    (by rw [δ_revMap, r0, hβ₂])
    (by rw [hedge, δ_revMap, r1, hβ₁, δ_revMap, e1, σ_revMap, s0])
    (by rw [δ_revMap, r2, hα₀])
    (by rw [hedge, δ_revMap, r0, hα₂])
    (by rw [hedge, δ_revMap, r1, hα₁, δ_revMap, e0, σ_revMap, s0])
  -- reverse back
  have W : (stdSimplex.opIso ⦋N⦌).inv ≫ opFunctor.map (stdSimplex.opIso.{u} ⦋N⦌).inv ≫ ι'.hom.app _ = 𝟙 _ := by
    have W' : opFunctor.map (stdSimplex.opIso.{u} ⦋N⦌).inv =
        (stdSimplex.opIso ⦋N⦌).hom ≫ ι'.inv.app (Δ[N] : SSet.{u}) := by
      rw [← cancel_mono (opFunctor.map (stdSimplex.opIso.{u} ⦋N⦌).hom), ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.assoc, opop_opIso, Iso.hom_inv_id]
    rw [W', Category.assoc, Iso.inv_hom_id_assoc]
    exact ι'.inv_hom_id_app _
  refine ⟨(stdSimplex.opIso ⦋N⦌).inv ≫ opFunctor.map l₂ ≫ ι'.hom.app E, ?_, ?_⟩
  · rw [← cancel_epi (hornOpLift N 0)]
    calc hornOpLift N 0 ≫ Λ.ι ≫ (stdSimplex.opIso ⦋N⦌).inv ≫ opFunctor.map l₂ ≫ ι'.hom.app E
        = opFunctor.map Λ0.ι ≫ ((stdSimplex.opIso ⦋N⦌).hom ≫ (stdSimplex.opIso ⦋N⦌).inv) ≫
            opFunctor.map l₂ ≫ ι'.hom.app E := by
          rw [← Category.assoc, hlift]; simp only [Category.assoc]
      _ = opFunctor.map a₂ ≫ ι'.hom.app E := by
          rw [Iso.hom_inv_id, Category.id_comp, ← Category.assoc, ← Functor.map_comp, hl₁]
      _ = opFunctor.map (ι'.inv.app _) ≫ (opFunctor.map (opFunctor.map a₁) ≫ ι'.hom.app E) := by
          change opFunctor.map (ι'.inv.app _ ≫ opFunctor.map a₁) ≫ _ = _
          rw [Functor.map_comp, Category.assoc]
      _ = (opFunctor.map (ι'.inv.app _) ≫ ι'.hom.app _) ≫ a₁ := by
          rw [show opFunctor.map (opFunctor.map a₁) ≫ ι'.hom.app E = ι'.hom.app _ ≫ a₁ from
            ι'.hom.naturality a₁, Category.assoc]; rfl
      _ = hornOpLift N 0 ≫ a := by rw [op_unit_counit, Category.id_comp]
  · calc ((stdSimplex.opIso ⦋N⦌).inv ≫ opFunctor.map l₂ ≫ ι'.hom.app E) ≫ p
        = (stdSimplex.opIso ⦋N⦌).inv ≫ opFunctor.map (l₂ ≫ opFunctor.map p) ≫ ι'.hom.app S := by
          rw [Functor.map_comp]; simp only [Category.assoc]
          rw [show ι'.hom.app E ≫ p = opFunctor.map (opFunctor.map p) ≫ ι'.hom.app S from
            (ι'.hom.naturality p).symm]
      _ = ((stdSimplex.opIso ⦋N⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋N⦌).inv ≫
          ι'.hom.app (Δ[N] : SSet.{u})) ≫ b := by
          rw [hl₂]
          change _ ≫ opFunctor.map ((stdSimplex.opIso ⦋N⦌).inv ≫ opFunctor.map b) ≫ _ = _
          rw [Functor.map_comp]
          simp only [Category.assoc]
          rw [show opFunctor.map (opFunctor.map b) ≫ ι'.hom.app S = ι'.hom.app _ ≫ b from ι'.hom.naturality b]
          rfl
      _ = b := by rw [W, Category.id_comp]

/-- **Relative last horns with an invertible last edge have fillers**: for an inner fibration
`p : E → S` over a quasicategory, a relative `Λ^N[N]` problem (`N ≥ 2`) whose edge `(N - 1) N` is
`e`, given `g` and the inverse triangles `α = (e, g, 1)` and `β = (g, e, 1)` in `E`, has a filler over
the given base simplex. No verticality of `e` is required. -/
theorem hornLast_lift {E S : SSet.{u}} (p : E ⟶ S) [InnerFibration p] [Quasicategory S]
    {N : ℕ} (hN : 2 ≤ N) (a : (horn.{u} N (Fin.last N) : SSet.{u}) ⟶ E) (b : (Δ[N] : SSet.{u}) ⟶ S)
    (hab : a ≫ p = (horn N (Fin.last N)).ι ≫ b) (g : (Δ[1] : SSet.{u}) ⟶ E) (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = hornEdgeLast N hN ≫ a) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ hornEdgeLast N hN ≫ a)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = hornEdgeLast N hN ≫ a)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ hornEdgeLast N hN ≫ a) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ E, (horn N (Fin.last N)).ι ≫ l = a ∧ l ≫ p = b :=
  hornLast_lift_aux p hN a b hab g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁

end StableAdams.SectionedFibrationClassification

namespace StableAdams.SectionedFibrationClassification

open SSet CategoryTheory Limits MonoidalCategory

universe v

/-! ### Reversal preserves products, unions and pullbacks -/

/-- **Reversal preserves unions of subcomplexes.** -/
lemma op_sup {X : SSet.{v}} (A B : X.Subcomplex) : (A ⊔ B).op = A.op ⊔ B.op := rfl

/-- Reversal preserves intersections of subcomplexes. -/
lemma op_inf {X : SSet.{v}} (A B : X.Subcomplex) : (A ⊓ B).op = A.op ⊓ B.op := rfl

end StableAdams.SectionedFibrationClassification
