module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.UnitCounitNaturality
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.PreservesMono
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free cells of comma rectification: the pushout squares

If every simplex of `Δ[n]` outside a subcomplex `K` has last vertex `n`, then `L_B K → L_B Δ[n]_σ` is obtained
from `F_{c(n)} K → F_{c(n)} Δ[n]` by a pushout of diagrams `B → sSet`. Degreewise: the comparison is a pullback,
`L_B K → L_B Δ[n]` is injective, every pair `(θ, β)` either has `θ ∈ K` or is the free cell `(β, θ)` (as
`θ(m) = n`), and distinct free cells outside `K` have distinct images.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet

variable {B : Type u} [SmallCategory B] {n : ℕ} (c : ComposableArrows B n) (K : (Δ[n] : SSet.{u}).Subcomplex)

lemma LBf_ι_ofPair {c' : B} {m : ℕ} (x : (K : SSet.{u}) _⦋m⦌) (β : ((K.ι ≫ sg c).app _ x).obj (Fin.last m) ⟶ c') :
    (LBf K.ι (rfl : K.ι ≫ sg c = K.ι ≫ sg c) c').app _ (ofPair (K.ι ≫ sg c) x β) = ofPair (sg c) x.1 β := by
  rw [LBf_ofPair]
  exact congrArg (ofPair (sg c) x.1) (eqToHom_comp_self _ _)

lemma cell_LBf_ι {c' : B} {m : ℕ} (γ : c.obj (Fin.last n) ⟶ c') (x : (K : SSet.{u}) _⦋m⦌) :
    (LBf K.ι (rfl : K.ι ≫ sg c = K.ι ≫ sg c) c').app _ (((cell c K.ι).app c').app _ (γ, x)) =
      ((cellΔ c).app c').app _ (γ, x.1) := by
  exact LBf_ι_ofPair c K x _

/-- The square commutes. -/
lemma cell_w : cell c K.ι ≫ LBnat K.ι rfl = FbMap (c.obj (Fin.last n)) K.ι ≫ cellΔ c := by
  refine NatTrans.ext (funext fun c' => NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun q => ?_))
  obtain ⟨⟨m⟩⟩ := U
  rcases q with ⟨γ, x⟩
  exact cell_LBf_ι c K γ x

lemma βx_eqToHom {m : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋m⦌) (h : (stdSimplex.objEquiv θ).toOrderHom (Fin.last m) = Fin.last n) :
    βx c θ = eqToHom (congrArg c.obj h) :=
  map_homOfLE_eq_eqToHom c h

lemma eqToHom_cancel {X Y Z : B} (f : X ⟶ Y) (h₁ : X = Y) (hf : f = eqToHom h₁) (h₂ : Y = X) (β : X ⟶ Z) :
    f ≫ eqToHom h₂ ≫ β = β := by
  subst hf
  simp

lemma eqToHom_cancel' {X Y Z : B} (f : X ⟶ Y) (h₁ : X = Y) (hf : f = eqToHom h₁) (γ γ' : Y ⟶ Z)
    (h : f ≫ γ = f ≫ γ') : γ = γ' := by
  subst hf
  subst h₁
  simpa using h

variable (hK : ∀ {m : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋m⦌), θ ∉ K.obj (op ⦋m⦌) →
  (stdSimplex.objEquiv θ).toOrderHom (Fin.last m) = Fin.last n)

include hK in
/-- **The free-cell pushout.** -/
theorem cell_isPushout :
    IsPushout (cell c K.ι) (FbMap (c.obj (Fin.last n)) K.ι) (LBnat K.ι rfl) (cellΔ c) := by
  refine IsPushout.of_forall_isPushout_app fun c' => IsPushout.of_forall_isPushout_app fun U => ?_
  obtain ⟨⟨m⟩⟩ := U
  have hmono : Function.Injective ((LBf K.ι (rfl : K.ι ≫ sg c = K.ι ≫ sg c) c').app (op ⦋m⦌)) := by
    have := LBf_mono K.ι (rfl : K.ι ≫ sg c = K.ι ≫ sg c) c'
    rw [NatTrans.mono_iff_mono_app] at this
    exact (mono_iff_injective _).1 (this _)
  have : Mono (((LBnat K.ι (rfl : K.ι ≫ sg c = K.ι ≫ sg c)).app c').app (op ⦋m⦌)) := (mono_iff_injective _).2 hmono
  apply Types.isPushout_of_isPullback_of_mono'
  · rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact congrArg (fun φ => φ.app (op ⦋m⦌)) (congrArg (fun ψ => ψ.app c') (cell_w c K))
    · rintro ⟨γ, x⟩ ⟨γ', x'⟩ ⟨-, h⟩
      have h' : (γ, x.1) = (γ', x'.1) := h
      simp only [Prod.mk.injEq] at h'
      rw [h'.1, Subtype.ext h'.2]
    · intro s ⟨γ, θ⟩ hs
      obtain ⟨β, hβ⟩ := exists_ofPair (K.ι ≫ sg c) s
      let x := (pullback.fst (K.ι ≫ sg c) (fgt c')).app _ s
      change (LBf K.ι rfl c').app _ s = ofPair (sg c) θ (βx c θ ≫ γ) at hs
      rw [hβ, LBf_ι_ofPair] at hs
      have hθ : x.1 = θ := (fst_ofPair (sg c) _ _).symm.trans ((congrArg _ hs).trans (fst_ofPair (sg c) _ _))
      subst hθ
      have hb := ofPair_injective (sg c) _ hs
      refine ⟨(γ, x), ?_, rfl⟩
      exact (congrArg (ofPair (K.ι ≫ sg c) x) hb.symm).trans hβ.symm
  · ext s
    simp only [Set.sup_eq_union, Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨β, hβ⟩ := exists_ofPair (sg c) s
    let θ := (pullback.fst (sg c) (fgt c')).app _ s
    by_cases hθ : θ ∈ K.obj (op ⦋m⦌)
    · left
      refine ⟨ofPair (K.ι ≫ sg c) (⟨θ, hθ⟩ : (K : SSet.{u}) _⦋m⦌) β, ?_⟩
      exact (LBf_ι_ofPair c K (⟨θ, hθ⟩ : (K : SSet.{u}) _⦋m⦌) β).trans hβ.symm
    · right
      have hl := hK θ hθ
      refine ⟨(eqToHom (congrArg c.obj hl).symm ≫ β, θ), ?_⟩
      exact (congrArg (ofPair (sg c) θ) (eqToHom_cancel _ _ (βx_eqToHom c θ hl) _ β)).trans hβ.symm
  · rintro ⟨γ, θ⟩ ⟨γ', θ'⟩ h₁ h₂ h
    have hθ₁ : θ ∉ K.obj (op ⦋m⦌) := fun hm => h₁ ⟨(γ, ⟨θ, hm⟩), rfl⟩
    change ofPair (sg c) θ (βx c θ ≫ γ) = ofPair (sg c) θ' (βx c θ' ≫ γ') at h
    have he : θ = θ' := (fst_ofPair (sg c) _ _).symm.trans ((congrArg _ h).trans (fst_ofPair (sg c) _ _))
    subst he
    have hb := ofPair_injective (sg c) _ h
    rw [eqToHom_cancel' _ _ (βx_eqToHom c θ (hK θ hθ₁)) γ γ' hb]

end CommaRect

end StableAdams.SectionedFibrationClassification
