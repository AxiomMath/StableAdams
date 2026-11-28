module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionLifting
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.MarkedRectangle
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Core restriction along monomorphisms is a Kan fibration

`M(Δ[b]) → M(Λ_k[b])` lifts every boundary inclusion `∂Δ[a] ↪ Δ[a]`: for `a ≥ 1` this is the marked
rectangle extension (every vertical edge lies over a vertex of `∂Δ[a]`), and for `a = 0` it is a horn
in the Kan core of `X`. So it lifts every monomorphism, and by transfer the core restriction
`𝓕(B, X) → 𝓕(A, X)` along any mono lifts every horn: it is a Kan fibration.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CoreRes

open SSet SSet.modelCategoryQuillen FunComplex QCat PW MarkedFun Core

variable (X : SSet.{u}) [X.Quasicategory]

lemma mem_boundary_const {a d : ℕ} (ha : 1 ≤ a) (v : Fin (a + 1)) :
    (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋a⦌ v) : (Δ[a] : SSet.{u}) _⦋d⦌) ∈
      (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).obj _ := by
  rw [mem_boundary_iff_notMem_range]
  by_cases hv : v = 0
  · refine ⟨Fin.last a, fun ⟨t, ht⟩ => ?_⟩
    have : v = Fin.last a := ht
    rw [hv] at this
    exact absurd (congrArg Fin.val this) (by simp; omega)
  · exact ⟨0, fun ⟨t, ht⟩ => hv ht⟩

omit [X.Quasicategory] in
lemma dg_eq {a : ℕ} (c : (Δ[a] : SSet.{u}) _⦋0⦌) :
    dg c = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋a⦌ ((stdSimplex.objEquiv c).toOrderHom 0)) := by
  apply stdSimplex.objEquiv.injective
  ext t : 3
  rfl

/-- **`M(Δ[b]) → M(Λ_k[b])` lifts the boundary of `Δ[a]`, `a ≥ 1`.** -/
theorem resM_lift_boundary {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : Fin (b + 1)) :
    HasLiftingProperty (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).ι (resM X (Λ[b, k] : (Δ[b] : SSet.{u}).Subcomplex).ι) := by
  constructor
  intro t bt sq
  let Λ' : (Δ[b] : SSet.{u}).Subcomplex := Λ[b, k]
  let Bd : (Δ[a] : SSet.{u}).Subcomplex := ∂Δ[a]
  let T := (E1 X Δ[b] Bd t).1
  let Bt := (E1 X Λ' Δ[a] bt).1
  have w0 : (Λ'.ι ▷ (Bd : SSet.{u})) ≫ T = ((Λ' : SSet.{u}) ◁ Bd.ι) ≫ Bt := by
    have := congrArg (fun g => (E1 X Λ' Bd g).1) sq.w
    simp only [E1_res, E1_comp] at this
    exact this
  let f₁ : (Δ[a] : SSet.{u}) ⊗ (Λ' : SSet.{u}) ⟶ X := (β_ _ _).hom ≫ Bt
  let f₂ : (Bd : SSet.{u}) ⊗ Δ[b] ⟶ X := (β_ _ _).hom ≫ T
  have hw : (Bd.ι ▷ (Λ' : SSet.{u})) ≫ f₁ = ((Bd : SSet.{u}) ◁ Λ'.ι) ≫ f₂ := by
    change (Bd.ι ▷ _) ≫ (β_ _ _).hom ≫ Bt = (_ ◁ Λ'.ι) ≫ (β_ _ _).hom ≫ T
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, ← Category.assoc,
      BraidedCategory.braiding_naturality_right, Category.assoc, Category.assoc, w0]
  let φ := (Subcomplex.unionProd.isPushout Bd Λ').desc f₁ f₂ hw
  have hφ₁ : Subcomplex.unionProd.ι₁ Bd Λ' ≫ φ = f₁ := (Subcomplex.unionProd.isPushout Bd Λ').inl_desc _ _ _
  have hφ₂ : Subcomplex.unionProd.ι₂ Bd Λ' ≫ φ = f₂ := (Subcomplex.unionProd.isPushout Bd Λ').inr_desc _ _ _
  have hmark : ∀ (v : Fin (a + 1)) (e : (Δ[b] : SSet.{u}) _⦋1⦌) (h : MarkedRect.vert v e ∈ (Bd.unionProd Λ').obj _),
      IsEquivEdge (SSet.Edge.mk' (φ.app _ ⟨MarkedRect.vert v e, h⟩)) := by
    intro v e h
    let c : (Bd : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋a⦌ v), mem_boundary_const ha v⟩
    have hc : dg c = ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋a⦌ v), mem_boundary_const ha v⟩ :=
      Subtype.ext (by apply stdSimplex.objEquiv.injective; ext t : 3; rfl)
    have he : (⟨MarkedRect.vert v e, h⟩ : (Bd.unionProd Λ' : SSet.{u}) _⦋1⦌) =
        (Subcomplex.unionProd.ι₂ Bd Λ').app _ (pairS (dg c) e) := by
      apply Subtype.ext
      change MarkedRect.vert v e = ((dg c).1, e)
      rw [hc]
      rfl
    rw [he]
    have := congrArg (fun F => F.app _ (pairS (X := (Bd : SSet.{u})) (Y := Δ[b]) (dg c) e)) hφ₂
    change φ.app _ ((Subcomplex.unionProd.ι₂ Bd Λ').app _ _) = T.app _ (pairS e (dg c)) at this
    rw [this]
    exact (E1 X Δ[b] Bd t).2 c e
  obtain ⟨L, hL, hLm⟩ := MarkedRect.extend ha hb k φ hmark
  have hLall : ∀ (c : (Δ[a] : SSet.{u}) _⦋0⦌) (w : (Δ[b] : SSet.{u}) _⦋1⦌),
      IsEquivEdge (SSet.Edge.mk' (((β_ (Δ[b] : SSet.{u}) Δ[a]).hom ≫ L).app _ (pairS w (dg c)))) := by
    intro c w
    change IsEquivEdge (SSet.Edge.mk' (L.app _ ((dg c), w)))
    rw [dg_eq c]
    refine hLm _ w ?_
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (mem_boundary_const ha _))
  let l := (E1 X Δ[b] Δ[a]).symm ⟨(β_ _ _).hom ≫ L, hLall⟩
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (E1 X Δ[b] Bd).injective
    apply Subtype.ext
    rw [E1_comp, Equiv.apply_symm_apply]
    change (_ ◁ Bd.ι) ≫ (β_ _ _).hom ≫ L = T
    rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc,
      ← Subcomplex.unionProd.ι₂_ι Bd Λ', Category.assoc, hL, hφ₂]
    change (β_ _ _).hom ≫ (β_ _ _).hom ≫ T = T
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  · apply (E1 X Λ' Δ[a]).injective
    apply Subtype.ext
    rw [E1_res, Equiv.apply_symm_apply]
    change (Λ'.ι ▷ _) ≫ (β_ _ _).hom ≫ L = Bt
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← Subcomplex.unionProd.ι₁_ι Bd Λ', Category.assoc, hL, hφ₁]
    change (β_ _ _).hom ≫ (β_ _ _).hom ≫ Bt = Bt
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

/-- **`M(Δ[b]) → M(Λ_k[b])` lifts `∂Δ[0] ↪ Δ[0]`** (horns in the Kan core of `X`). -/
theorem resM_lift_point {n : ℕ} (k : Fin (n + 2)) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (resM X (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) := by
  constructor
  intro t bt sq
  let Λ' : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, k]
  let G := (E1 X Λ' Δ[0] bt).1
  let g0 : (Λ' : SSet.{u}) ⟶ X := lift (𝟙 _) (RelNerve.toPt _) ≫ G
  have hg0 : ∀ w : (Λ' : SSet.{u}) _⦋1⦌, IsEquivEdge (SSet.Edge.mk' (g0.app _ w)) := by
    intro w
    have := (E1 X Λ' Δ[0] bt).2 (stdSimplex.const 0 0 _) w
    refine MarkedRect.isEquivEdge_of_eq ?_ this
    change G.app _ (pairS w _) = G.app _ (pairS w _)
    congr 2
  let gc : (Λ' : SSet.{u}) ⟶ (core X : SSet.{u}) := Subcomplex.lift g0 (by
    rintro U _ ⟨σ, rfl⟩ α
    rw [← NatTrans.naturality_apply]
    exact hg0 _)
  haveI : KanComplex (core X : SSet.{u}) := core_kanComplex
  have hfib : Fibration (terminal.from (core X : SSet.{u})) := by
    have := (inferInstance : KanComplex (core X : SSet.{u}))
    rwa [KanComplex, isFibrant_iff] at this
  have sq0 : CommSq gc Λ'.ι (terminal.from _) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let f := sq0.lift
  have hfa : ∀ w : (Δ[n + 1] : SSet.{u}) _⦋1⦌, IsEquivEdge (SSet.Edge.mk' (f.app _ w).1) := by
    intro w
    have := (f.app _ w).2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  let l := (E1 X Δ[n + 1] Δ[0]).symm ⟨fst _ _ ≫ f ≫ (core X).ι, fun c w => hfa w⟩
  refine ⟨⟨{ l := l, fac_left := boundary.hom_ext₀, fac_right := ?_ }⟩⟩
  apply (E1 X Λ' Δ[0]).injective
  apply Subtype.ext
  rw [E1_res, Equiv.apply_symm_apply]
  change (Λ'.ι ▷ _) ≫ fst _ _ ≫ f ≫ (core X).ι = G
  rw [whiskerRight_fst_assoc, ← Category.assoc Λ'.ι, sq0.fac_left]
  have e : fst (Λ' : SSet.{u}) Δ[0] ≫ lift (𝟙 _) (RelNerve.toPt _) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (ProductCone.toPt_ext _ _)
  change fst _ _ ≫ lift (𝟙 _) (RelNerve.toPt _) ≫ G = G
  rw [← Category.assoc, e, Category.id_comp]

/-- **`M(Δ[b]) → M(Λ_k[b])` lifts every monomorphism.** -/
theorem resM_rlp_mono {n : ℕ} (k : Fin (n + 2)) :
    (monomorphisms SSet.{u}).rlp (resM X (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) := by
  have hpt := resM_lift_point X k
  have hbd : ∀ a : ℕ, 0 < a → HasLiftingProperty (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).ι
      (resM X (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) :=
    fun a ha => resM_lift_boundary X ha (by omega) k
  rw [KQ.rlp_mono_iff]
  intro A B j hj
  obtain ⟨a⟩ := hj
  rcases Nat.eq_zero_or_pos a with h0 | ha
  · subst h0
    exact hpt
  · exact hbd a ha

/-- **Core restriction along a monomorphism is a Kan fibration.** -/
theorem cr_fibration {A B : SSet.{u}} (i : A ⟶ B) [Mono i] : Fibration (cr X i) := by
  rw [fibration_iff_horns]
  intro n k
  have : HasLiftingProperty i (resM X (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) :=
    resM_rlp_mono X k i (monomorphisms.infer_property i)
  exact transfer X i _

end CoreRes

end StableAdams.SectionedFibrationClassification
