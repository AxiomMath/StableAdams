module

public import Mathlib.Topology.Separation.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Descending a product trivialization along a finite quotient

Local triviality for non-normal surfaces: the points of a reduced algebra are a finite quotient of the points of
its normalization.

Let `π : X̃ → X` be a continuous closed surjection with finite fibres, `p : X → N` any map, and
`Ψ : N × F ≃ₜ X̃` a trivialization over `N` (`p (π (Ψ (n, a))) = n`). If the identification pattern of `π` along
`Ψ` does not depend on the base point, then **`quotient_triv`**: `X ≃ₜ N × Y` over `N`, with `Y` the fibre of `p`
over a chosen `n₀`.
-/

noncomputable section

open Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {N F X Xt : Type*} [TopologicalSpace N] [T1Space N] [TopologicalSpace F] [TopologicalSpace X]
  [TopologicalSpace Xt]

/-- **Descent of a trivialization along a finite quotient with constant identification pattern.** -/
theorem quotient_triv (π : Xt → X) (hπc : Continuous π) (hπcl : IsClosedMap π) (hπs : Function.Surjective π)
    (hπf : ∀ y, (π ⁻¹' {y}).Finite) (p : X → N) (Ψ : N × F ≃ₜ Xt)
    (hpΨ : ∀ z, p (π (Ψ z)) = z.1)
    (hpat : ∀ n n' : N, ∀ a a' : F, π (Ψ (n, a)) = π (Ψ (n, a')) ↔ π (Ψ (n', a)) = π (Ψ (n', a')))
    (n₀ : N) :
    ∃ e : X ≃ₜ N × {y : X // p y = n₀}, ∀ x, (e x).1 = p x := by
  classical
  set Y := {y : X // p y = n₀}
  let q : N × F → X := π ∘ Ψ
  have hqc : Continuous q := hπc.comp Ψ.continuous
  have hqcl : IsClosedMap q := hπcl.comp Ψ.isClosedMap
  have hqs : Function.Surjective q := hπs.comp Ψ.surjective
  have hqq : IsQuotientMap q := hqcl.isQuotientMap hqc hqs
  let g : F → Y := fun a => ⟨q (n₀, a), hpΨ _⟩
  have hgc : Continuous g := (hqc.comp (Continuous.prodMk_right n₀)).subtype_mk _
  have hgs : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨⟨n, a⟩, rfl⟩ := hqs y
    have : n = n₀ := (hpΨ (n, a)).symm.trans hy
    subst this
    exact ⟨a, rfl⟩
  have hgcl : IsClosedMap g := by
    intro Z hZ
    have hZ' : IsClosed (q '' ({n₀} ×ˢ Z)) := hqcl _ (isClosed_singleton.prod hZ)
    convert hZ'.preimage continuous_subtype_val using 1
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨a, ha, hya⟩
      exact ⟨(n₀, a), ⟨rfl, ha⟩, congrArg Subtype.val hya⟩
    · rintro ⟨⟨n, a⟩, ⟨hn, ha⟩, hya⟩
      simp only [Set.mem_singleton_iff] at hn
      subst hn
      exact ⟨a, ha, Subtype.ext hya⟩
  have hgf : ∀ y, (g ⁻¹' {y}).Finite := by
    intro y
    refine ((hπf y.1).preimage (f := fun a => Ψ (n₀, a)) ?_).subset ?_
    · intro a _ b _ h
      have := Ψ.injective h
      simpa using this
    · intro a ha
      have : g a = y := ha
      show π (Ψ (n₀, a)) ∈ ({y.1} : Set X)
      rw [← this]; rfl
  have hgp : IsProperMap g :=
    isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hgc, hgcl, fun y => (hgf y).isCompact⟩
  have hprod : IsProperMap (Prod.map (id : N → N) g) :=
    (Homeomorph.refl N).isClosedEmbedding.isProperMap.prodMap hgp
  have hpq : IsQuotientMap (Prod.map (id : N → N) g) :=
    hprod.isClosedMap.isQuotientMap hprod.continuous (Function.surjective_id.prodMap hgs)
  -- the two quotient descriptions agree
  have hresp : ∀ z z' : N × F, q z = q z' ↔ Prod.map id g z = Prod.map id g z' := by
    rintro ⟨n, a⟩ ⟨n', a'⟩
    constructor
    · intro h
      have hn : n = n' := (hpΨ (n, a)).symm.trans ((congrArg p h).trans (hpΨ (n', a')))
      subst hn
      refine Prod.ext rfl (Subtype.ext ?_)
      exact (hpat n n₀ a a').1 h
    · intro h
      have hn : n = n' := congrArg Prod.fst h
      subst hn
      have h2 : q (n₀, a) = q (n₀, a') := congrArg (fun w => (w.2 : Y).1) h
      exact (hpat n₀ n a a').1 h2
  let e : X → N × Y := fun x => Prod.map id g (Function.surjInv hqs x)
  let f : N × Y → X := fun w => q (Function.surjInv hpq.surjective w)
  have he : ∀ z, e (q z) = Prod.map id g z := fun z =>
    (hresp _ z).1 (Function.surjInv_eq hqs (q z))
  have hf : ∀ z, f (Prod.map id g z) = q z := fun z =>
    (hresp _ z).2 (Function.surjInv_eq hpq.surjective (Prod.map id g z))
  have hec : Continuous e := hqq.continuous_iff.2 (by
    have : e ∘ q = Prod.map id g := funext he
    rw [this]; exact hprod.continuous)
  have hfc : Continuous f := hpq.continuous_iff.2 (by
    have : f ∘ Prod.map id g = q := funext hf
    rw [this]; exact hqc)
  have hl : Function.LeftInverse f e := fun x => by
    obtain ⟨z, rfl⟩ := hqs x
    rw [he, hf]
  have hr : Function.RightInverse f e := fun w => by
    obtain ⟨z, rfl⟩ := hpq.surjective w
    rw [hf, he]
  refine ⟨⟨⟨e, f, hl, hr⟩, hec, hfc⟩, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := hqs x
  show (e (q z)).1 = p (q z)
  rw [he]
  exact (hpΨ z).symm

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
