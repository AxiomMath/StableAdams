module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Wedge splitting for special Γ-spaces

A pair of based maps
`f : A → A₁`, `g : A → A₂` of finite pointed sets is a *wedge decomposition* (`IsWedge`) when every
nonbase element of `A` is sent to a nonbase element by exactly one of them and `f`, `g` restrict to
bijections onto the nonbase elements of `A₁`, `A₂`, i.e. `A ≅ A₁ ∨ A₂` with `f`, `g` the collapse
maps. For a special Γ-space `B`, the map `(B f, B g) : B(A) → B(A₁) × B(A₂)` is a weak equivalence
(`isWeakEquivalence_wedge`): followed by the product of the Segal maps of `A₁` and `A₂` it becomes
the Segal map of `A` followed by a coordinate bijection.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

/-- `f : A → A₁`, `g : A → A₂` exhibit `A` as the wedge `A₁ ∨ A₂` with collapse maps `f`, `g`. -/
structure IsWedge {A A₁ A₂ : FinPt} (f : A ⟶ A₁) (g : A ⟶ A₂) : Prop where
  cover : ∀ a : A.Elt, a ≠ 0 → (f.toFun a = 0 ↔ g.toFun a ≠ 0)
  inj₁ : ∀ a b : A.Elt, f.toFun a ≠ 0 → f.toFun a = f.toFun b → a = b
  inj₂ : ∀ a b : A.Elt, g.toFun a ≠ 0 → g.toFun a = g.toFun b → a = b
  surj₁ : ∀ c : A₁.Elt, ∃ a, f.toFun a = c
  surj₂ : ∀ c : A₂.Elt, ∃ a, g.toFun a = c


section Index

variable {A A₁ : FinPt} (f : A ⟶ A₁)
  (inj : ∀ a b : A.Elt, f.toFun a ≠ 0 → f.toFun a = f.toFun b → a = b)
  (surj : ∀ c : A₁.Elt, ∃ a, f.toFun a = c)

include surj in
lemma choose_ne_zero (i : Fin A₁.n) : Classical.choose (surj i.succ) ≠ 0 := by
  intro h
  have := Classical.choose_spec (surj i.succ)
  rw [h, f.map_zero] at this
  exact Fin.succ_ne_zero i this.symm

/-- The nonbase element of `A` over the `i`-th nonbase element of `A₁`. -/
noncomputable def wedgeIndex (i : Fin A₁.n) : Fin A.n :=
  (Classical.choose (surj i.succ)).pred (choose_ne_zero f surj i)

lemma wedgeIndex_spec (i : Fin A₁.n) : f.toFun (wedgeIndex f surj i).succ = i.succ := by
  rw [wedgeIndex, Fin.succ_pred]
  exact Classical.choose_spec (surj i.succ)

include inj in
lemma wedgeIndex_eq_iff (i : Fin A₁.n) (a : A.Elt) :
    f.toFun a = i.succ ↔ a = (wedgeIndex f surj i).succ := by
  constructor
  · intro h
    refine (inj _ _ ?_ ?_).symm
    · rw [wedgeIndex_spec]; exact Fin.succ_ne_zero i
    · rw [wedgeIndex_spec, h]
  · rintro rfl; exact wedgeIndex_spec f surj i

include inj in
/-- The Segal projections are compatible: `proj_i ∘ f = proj_{e(i)}`. -/
lemma comp_proj_wedgeIndex (i : Fin A₁.n) :
    f ≫ FinPt.proj A₁.n i = FinPt.proj A.n (wedgeIndex f surj i) := by
  refine FinPt.hom_ext fun a => ?_
  change (if f.toFun a = i.succ then 1 else 0) = (if a = (wedgeIndex f surj i).succ then 1 else 0)
  simp only [wedgeIndex_eq_iff f inj surj]

end Index

section Bij

variable {A A₁ A₂ : FinPt} {f : A ⟶ A₁} {g : A ⟶ A₂} (h : IsWedge f g)

/-- The coordinate map `Fin A₁.n ⊕ Fin A₂.n → Fin A.n` of a wedge decomposition. -/
noncomputable def wedgeSum : Fin A₁.n ⊕ Fin A₂.n → Fin A.n :=
  Sum.elim (wedgeIndex f h.surj₁) (wedgeIndex g h.surj₂)

lemma wedgeSum_bijective : Function.Bijective (wedgeSum h) := by
  have hf := wedgeIndex_spec f h.surj₁
  have hg := wedgeIndex_spec g h.surj₂
  refine ⟨?_, fun a => ?_⟩
  · rintro (i | j) (i' | j') e <;> simp only [wedgeSum, Sum.elim_inl, Sum.elim_inr] at e
    · have := hf i; rw [e, hf i'] at this; exact congrArg Sum.inl (Fin.succ_injective _ this).symm
    · exfalso
      have h1 := hf i
      have h2 := hg j'
      rw [← e] at h2
      exact Fin.succ_ne_zero i (h1.symm.trans ((h.cover _ (Fin.succ_ne_zero _)).2
        (by rw [h2]; exact Fin.succ_ne_zero j')))
    · exfalso
      have h1 := hg j
      have h2 := hf i'
      rw [← e] at h2
      exact Fin.succ_ne_zero i' (h2.symm.trans ((h.cover _ (Fin.succ_ne_zero _)).2
        (by rw [h1]; exact Fin.succ_ne_zero j)))
    · have := hg j; rw [e, hg j'] at this; exact congrArg Sum.inr (Fin.succ_injective _ this).symm
  · by_cases ha : f.toFun a.succ = 0
    · have hga := (h.cover _ (Fin.succ_ne_zero a)).1 ha
      obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hga
      refine ⟨Sum.inr j, ?_⟩
      exact Fin.succ_injective _ ((wedgeIndex_eq_iff g h.inj₂ h.surj₂ j a.succ).1 hj).symm
    · obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero ha
      refine ⟨Sum.inl i, ?_⟩
      exact Fin.succ_injective _ ((wedgeIndex_eq_iff f h.inj₁ h.surj₁ i a.succ).1 hi).symm

end Bij

section Special

variable (B : GammaSpace.{u}) {A A₁ A₂ : FinPt} {f : A ⟶ A₁} {g : A ⟶ A₂} (h : IsWedge f g)

/-- The coordinate reindexing `Xᴬ → X^{A₁} × X^{A₂}` of a wedge decomposition. -/
noncomputable def wedgeReindex (X : SSet.{u}) : SSetPow X A.n ⟶ SSetPow X A₁.n ⊗ SSetPow X A₂.n where
  app K := TypeCat.ofHom fun x => (fun i => x (wedgeSum h (Sum.inl i)),
    fun j => x (wedgeSum h (Sum.inr j)))
  naturality _ _ _ := rfl

lemma isIso_wedgeReindex (X : SSet.{u}) : IsIso (wedgeReindex h X) := by
  suffices H : ∀ K, IsIso ((wedgeReindex h X).app K) from NatIso.isIso_of_isIso_app _
  intro K
  rw [isIso_iff_bijective]
  let e := Equiv.ofBijective _ (wedgeSum_bijective h)
  let E : (Fin A.n → X.obj K) ≃ (Fin A₁.n → X.obj K) × (Fin A₂.n → X.obj K) :=
    (e.arrowCongr (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have : ⇑((wedgeReindex h X).app K) = ⇑E := by
    funext x
    rfl
  rw [this]
  exact E.bijective

include h in
/-- **Wedge splitting**: for a special Γ-space `B` and a wedge decomposition `(f, g)` of `A`, the
map `(B f, B g) : B(A) → B(A₁) × B(A₂)` is a weak equivalence. -/
theorem isWeakEquivalence_wedge (hB : B.IsSpecial) :
    SSetW.IsWeakEquivalence (lift (PtSSet.toSSet.map (B.obj.map f))
      (PtSSet.toSSet.map (B.obj.map g))) := by
  have key : lift (PtSSet.toSSet.map (B.obj.map f)) (PtSSet.toSSet.map (B.obj.map g)) ≫
      (B.segalMap A₁.n ⊗ₘ B.segalMap A₂.n) = B.segalMap A.n ≫ wedgeReindex h _ := by
    ext K x
    · funext i
      change B.act (FinPt.proj A₁.n i) K (B.act f K x) =
        B.act (FinPt.proj A.n (wedgeIndex f h.surj₁ i)) K x
      exact (B.act_comp f _ K x).symm.trans
        (congrArg (fun φ => B.act φ K x) (comp_proj_wedgeIndex f h.inj₁ h.surj₁ i))
    · funext j
      change B.act (FinPt.proj A₂.n j) K (B.act g K x) =
        B.act (FinPt.proj A.n (wedgeIndex g h.surj₂ j)) K x
      exact (B.act_comp g _ K x).symm.trans
        (congrArg (fun φ => B.act φ K x) (comp_proj_wedgeIndex g h.inj₂ h.surj₂ j))
  have := isIso_wedgeReindex h (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1)))
  have h2 : SSetW.IsWeakEquivalence (B.segalMap A.n ≫ wedgeReindex h _) :=
    (hB A.n).comp (SSetW.isWeakEquivalence_of_isIso _)
  rw [← key] at h2
  exact SSetW.IsWeakEquivalence.of_comp_left
    (SSetW.isWeakEquivalence_tensorHom (hB A₁.n) (hB A₂.n)) h2

end Special

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
