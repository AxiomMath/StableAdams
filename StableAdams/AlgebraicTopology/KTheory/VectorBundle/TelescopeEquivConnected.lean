module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.ClassifyingMonoid
public import StableAdams.AlgebraicTopology.KTheory.Telescope.StageLifting
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stage maps of the telescope and classes of single-rank maps

* `shItC i`, `stgTCs k`: the iterated telescope shift and the stage maps `Σ n, G∞(n) → T` as
  continuous maps; `stgT_shIt : stgT (a + i) (shiftT^[i] p) = stgT a p`, and every stage map is
  injective (`stgT_injective`).

For a nonempty compact preconnected space `X`:

* `sclass g`: the class in `VectC X` of a map `g : X → Σ n, G∞(n)` (of a single rank), with
  `sclass_eq`, `sclass_sigC` and homotopy invariance `sclass_homotopic`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Function Topology
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- The iterated telescope shift. -/
def shItC (i : ℕ) : C(Σ n, Ginf n, Σ n, Ginf n) := ⟨shiftT^[i], continuous_shiftT.iterate i⟩

theorem stgT_shIt (a : ℕ) (p : Σ n, Ginf n) : ∀ i, stgT (a + i) (shiftT^[i] p) = stgT a p
  | 0 => rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', ← Nat.add_assoc, stgT_shiftT]
    exact stgT_shIt a p i

theorem stgT_injective (N : ℕ) : Injective (stgT N) := fun _ _ h =>
  padT_injective N (congrArg Subtype.val h)

/-- The stage map as a continuous map. -/
def stgTCs (k : ℕ) : C(Σ n, Ginf n, Tel) := ⟨stgT k, Union.continuous_stg padT k⟩

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X]

/-- A rank-`n` family as a map to `Σ n, G∞(n)`. -/
def sigC {n : ℕ} (f : C(X, Ginf n)) : C(X, Σ k, Ginf k) := ⟨fun x => ⟨n, f x⟩, continuous_sigmaMk.comp f.continuous⟩

theorem sig_eq_of {n₁ n : ℕ} (f₁ : C(X, Ginf n₁)) (f : C(X, Ginf n))
    (h : ∀ x, (⟨n₁, f₁ x⟩ : Σ k, Ginf k) = ⟨n, f x⟩) : (⟨n₁, ⟦f₁⟧⟩ : VectC X) = ⟨n, ⟦f⟧⟩ := by
  have hn : n₁ = n := congrArg Sigma.fst (h (Classical.arbitrary X))
  subst hn
  have e : f₁ = f := ContinuousMap.ext fun x => eq_of_heq (Sigma.mk.inj (h x)).2
  rw [e]

/-- The class of a single-rank map to `Σ n, G∞(n)`. -/
def sclass (g : C(X, Σ n, Ginf n)) : VectC X :=
  ⟨(exists_rank_family g (Classical.arbitrary X)).choose,
    ⟦(exists_rank_family g (Classical.arbitrary X)).choose_spec.choose⟧⟩

theorem sclass_eq (g : C(X, Σ n, Ginf n)) {n : ℕ} (f : C(X, Ginf n)) (hf : ∀ x, g x = ⟨n, f x⟩) :
    sclass g = ⟨n, ⟦f⟧⟩ :=
  sig_eq_of _ f fun x =>
    ((exists_rank_family g (Classical.arbitrary X)).choose_spec.choose_spec x).symm.trans (hf x)

theorem sclass_sigC {n : ℕ} (f : C(X, Ginf n)) : sclass (sigC f) = ⟨n, ⟦f⟧⟩ := sclass_eq _ f fun _ => rfl

theorem sclass_homotopic {g₀ g₁ : C(X, Σ n, Ginf n)} (h : g₀.Homotopic g₁) : sclass g₀ = sclass g₁ := by
  obtain ⟨G⟩ := h
  obtain ⟨m, hm, hG⟩ := exists_rank_family G.toContinuousMap ((0 : I), Classical.arbitrary X)
  let s : I → C(X, Ginf m) := fun t => ⟨fun x => hm (t, x), hm.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h0 : sclass g₀ = ⟨m, ⟦s 0⟧⟩ := sclass_eq g₀ (s 0) fun x => (G.apply_zero x).symm.trans (hG (0, x))
  have h1 : sclass g₁ = ⟨m, ⟦s 1⟧⟩ := sclass_eq g₁ (s 1) fun x => (G.apply_one x).symm.trans (hG (1, x))
  rw [h0, h1]
  exact congrArg (Sigma.mk m) (Quotient.sound ⟨⟨hm, fun _ => rfl, fun _ => rfl⟩⟩)

end StableAdams.ConnectiveComplexKTheory.KGeom
