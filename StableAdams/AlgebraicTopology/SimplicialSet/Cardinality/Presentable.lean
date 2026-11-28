module

public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.SizeBound
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.RegularEpi
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Small simplicial sets are presentable

For a regular uncountable cardinal `μ`, a simplicial set with fewer than `μ` simplices is `μ`-presentable: it is a
coequalizer of coproducts of fewer than `μ` standard simplices (as in Mathlib's finite case).
-/

open CategoryTheory Limits Simplicial Opposite Cardinal

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet

variable (μ : Cardinal.{u}) [Fact μ.IsRegular]

instance stdSimplex_isCardinalPresentable (n : SimplexCategory) : IsCardinalPresentable (stdSimplex.{u}.obj n) μ :=
  inferInstanceAs (IsCardinalPresentable (uliftYoneda.obj n) μ)

lemma mk_N_le_size (X : SSet.{u}) : #X.N ≤ size X :=
  mk_le_of_injective (f := fun s : X.N => (⟨s.dim, s.simplex⟩ : Σ n : ℕ, X _⦋n⦌)) fun s t h => by
    rw [SSet.N.ext_iff, SSet.S.ext_iff']
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
    refine ⟨h₁, ?_⟩
    have key : ∀ (a b : X.S) (e : a.dim = b.dim), HEq a.simplex b.simplex → (a.cast e).simplex = b.simplex := by
      intro a b e hab
      obtain ⟨n, x, rfl⟩ := a.mk_surjective
      obtain ⟨m, y, rfl⟩ := b.mk_surjective
      change n = m at e
      subst e
      exact eq_of_heq hab
    exact key _ _ h₁ h₂

lemma size_le_of_degree_le {X : SSet.{u}} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (h : ∀ n : ℕ, #(X _⦋n⦌) ≤ c) :
    size X ≤ c := mk_sigma_countable_le hc h

variable {μ}

lemma exists_epi_small (hμ : ℵ₀ < μ) (X : SSet.{u}) (hX : size X < μ) :
    ∃ (Y : SSet.{u}) (_ : IsCardinalPresentable Y μ) (_ : size Y < μ) (p : Y ⟶ X), Epi p := by
  have hN : #X.N < μ := (mk_N_le_size X).trans_lt hX
  refine ⟨∐ (fun (s : X.N) ↦ Δ[s.dim]), ?_, ?_, Sigma.desc (fun s ↦ yonedaEquiv.symm s.simplex), ?_⟩
  · apply +allowSynthFailures isCardinalPresentable_of_isColimit' _ (coproductIsCoproduct _)
    · rw [hasCardinalLT_arrow_discrete_iff, hasCardinalLT_iff_cardinal_mk_lt]
      exact hN
    · intro s
      dsimp
      infer_instance
  · let c : Cardinal.{u} := max #X.N ℵ₀
    have hc : c < μ := max_lt hN hμ
    refine (size_le_of_degree_le (le_max_right _ _) fun n => ?_).trans_lt hc
    have hcol := isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) (coproductIsCoproduct (fun (s : X.N) ↦ Δ[s.dim]))
    refine (mk_le_of_surjective (f := fun x : Σ s : X.N, (Δ[s.dim] : SSet.{u}) _⦋n⦌ =>
      (Sigma.ι (fun (s : X.N) ↦ Δ[s.dim]) x.1).app _ x.2) ?_).trans ?_
    · intro y
      obtain ⟨⟨s⟩, x, hx⟩ := Types.jointly_surjective_of_isColimit hcol y
      exact ⟨⟨s, x⟩, hx⟩
    · rw [mk_sigma]
      refine (sum_le_mk_mul_iSup _).trans (mul_le_of_le (le_max_right _ _) (le_max_left _ _)
        (ciSup_le' fun s => mk_le_aleph0.trans (le_max_right _ _)))
  · simp only [← Subcomplex.range_eq_top_iff, range_eq_iSup_sigma_ι,
        colimit.ι_desc, Cofan.mk_ι_app, ← N.iSup_subcomplex_eq_top,
        Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]

omit [Fact μ.IsRegular] in
lemma size_pullback_lt (hμ : ℵ₀ < μ) {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (hX : size X < μ) (hY : size Y < μ) :
    size (pullback f g) < μ := by
  let c : Cardinal.{u} := max (max (size X) (size Y)) ℵ₀
  have hc : c < μ := max_lt (max_lt hX hY) hμ
  refine (size_le_of_degree_le (le_max_right _ _) fun n => ?_).trans_lt hc
  refine (mk_le_of_injective (f := fun s : (pullback f g) _⦋n⦌ =>
    ((pullback.fst f g).app _ s, (pullback.snd f g).app _ s)) ?_).trans ?_
  · intro s s' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    apply yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h₁]
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h₂]
  · rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le (le_max_right _ _) ((mk_obj_le_size X n).trans ((le_max_left _ _).trans (le_max_left _ _)))
      ((mk_obj_le_size Y n).trans ((le_max_right _ _).trans (le_max_left _ _)))

/-- **A simplicial set with fewer than `μ` simplices is `μ`-presentable** (`μ` regular uncountable). -/
theorem isCardinalPresentable_of_size_lt (hμ : ℵ₀ < μ) (X : SSet.{u}) (hX : size X < μ) :
    IsCardinalPresentable X μ := by
  obtain ⟨Y, hY, hYs, p, _⟩ := exists_epi_small hμ X hX
  obtain ⟨Z, hZ, -, q, _⟩ := exists_epi_small hμ (pullback p p) (size_pullback_lt hμ p p hYs hYs)
  have := IsRegularEpiCategory.regularEpiOfEpi p
  apply +allowSynthFailures isCardinalPresentable_of_isColimit' _
      (isCoequalizerEpiComp ((EffectiveEpi.getStruct p).isColimitCoforkOfIsPullback
        (IsPullback.of_hasPullback p p)) q) _
  · exact hasCardinalLT_of_finite _ _ (le_of_lt hμ)
  · rintro (_ | _) <;> dsimp <;> infer_instance

end KanFill

end StableAdams.SectionedFibrationClassification
