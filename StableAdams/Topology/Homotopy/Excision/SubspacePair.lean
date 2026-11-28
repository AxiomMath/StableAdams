module

public import StableAdams.Topology.Homotopy.Excision.TwoCell.ExcisionRange
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Compression

@[expose] public section

/-!
# Subspace pairs, inclusion pair maps and excision ranges

For subsets `P ⊆ Q` of a space `X` the pair `(Q, P)` is `(↥Q, rel P Q)` with
`rel P Q = {z : ↥Q | ↑z ∈ P}` and basepoint `bp h p hp = ⟨⟨p, _⟩, hp⟩`. For `Q ⊆ Q'`, `P ⊆ P'`
the actual inclusion `incl : (Q, P) → (Q', P')` is a based pair map; `PR P Q P' Q' N` says that it
has excision range `N` (`TwoCellRelativeExcision.ExcRange`: surjective on `π_j` for `3 ≤ j ≤ N`, injective for
`3 ≤ j < N`) for **every** basepoint `p ∈ P`. `PR` depends only on the four sets, so it can be
rewritten along set equalities.

* `PR.comp`: ranges compose to the minimum; `PR_refl`: identities;
  `PR_self`: the groups of `(Q, Q)` are trivial (compression), so `(P, P) → (P', P')` has every
  range.
* `PR_of_directed`: **compact exhaustion.** If `(Q, P)` and `(Q', P')` are exhausted on compact
  sets by directed families of sub-pairs whose inclusions have range `N`, then so does
  `(Q, P) → (Q', P')`. Representatives and homotopies have compact images.
-/

open Set Topology
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

variable {X : Type u} [TopologicalSpace X]

/-- `P` as a subset of `Q`. -/
def rel (P Q : Set X) : Set Q := {z | (z : X) ∈ P}

/-- The basepoint `p ∈ P` of the pair `(Q, P)`. -/
def bp {P Q : Set X} (h : P ⊆ Q) (p : X) (hp : p ∈ P) : rel P Q := ⟨⟨p, h hp⟩, hp⟩

/-- The actual inclusion of pairs `(Q, P) → (Q', P')`. -/
def incl {P Q P' Q' : Set X} (hPQ : P ⊆ Q) (hPQ' : P' ⊆ Q') (hQ : Q ⊆ Q') (hP : P ⊆ P')
    (p : X) (hp : p ∈ P) :
    BasedPairMap (rel P Q) (rel P' Q') (bp hPQ p hp) (bp hPQ' p (hP hp)) where
  toContinuousMap := ⟨Set.inclusion hQ, continuous_inclusion hQ⟩
  mapsTo' := fun _ hz => hP hz
  map_basepoint' := rfl

@[simp] theorem incl_apply {P Q P' Q' : Set X} (hPQ : P ⊆ Q) (hPQ' : P' ⊆ Q') (hQ : Q ⊆ Q')
    (hP : P ⊆ P') (p : X) (hp : p ∈ P) (z : Q) :
    ((incl hPQ hPQ' hQ hP p hp).toContinuousMap z : X) = z := rfl

theorem incl_comp {P Q P' Q' P'' Q'' : Set X} (hPQ : P ⊆ Q) (hPQ' : P' ⊆ Q')
    (hPQ'' : P'' ⊆ Q'') (hQ : Q ⊆ Q') (hP : P ⊆ P') (hQ' : Q' ⊆ Q'') (hP' : P' ⊆ P'')
    (p : X) (hp : p ∈ P) :
    (incl hPQ' hPQ'' hQ' hP' p (hP hp)).comp (incl hPQ hPQ' hQ hP p hp) =
      incl hPQ hPQ'' (hQ.trans hQ') (hP.trans hP') p hp := by
  apply BasedPairMap.ext; ext; rfl

/-- **Excision range of the inclusion `(Q, P) → (Q', P')`**, for every basepoint in `P`. -/
def PR (P Q P' Q' : Set X) (N : ℕ) : Prop :=
  ∀ (hPQ : P ⊆ Q) (hPQ' : P' ⊆ Q') (hQ : Q ⊆ Q') (hP : P ⊆ P') (p : X) (hp : p ∈ P),
    ExcRange (incl hPQ hPQ' hQ hP p hp) N

theorem PR.mono {P Q P' Q' : Set X} {N M : ℕ} (h : PR P Q P' Q' N) (hMN : M ≤ N) :
    PR P Q P' Q' M := by
  intro hPQ hPQ' hQ hP p hp
  obtain ⟨h1, h2⟩ := h hPQ hPQ' hQ hP p hp
  exact ⟨fun n hn => h1 n (hn.trans hMN), fun n hn => h2 n (lt_of_lt_of_le hn hMN)⟩

theorem PR.comp {P Q P' Q' P'' Q'' : Set X} {N M : ℕ} (h1 : PR P Q P' Q' N)
    (h2 : PR P' Q' P'' Q'' M) (hPQ' : P' ⊆ Q') (hQ : Q ⊆ Q') (hP : P ⊆ P') (hQ' : Q' ⊆ Q'')
    (hP' : P' ⊆ P'') : PR P Q P'' Q'' (min N M) := by
  intro hPQ hPQ'' _ _ p hp
  have := (h1 hPQ hPQ' hQ hP p hp).comp (h2 hPQ' hPQ'' hQ' hP' p (hP hp))
  rwa [incl_comp] at this

/-! ### Bijective pair maps -/

theorem mapHom_bijective_of_inverse {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} {a : A} {b : B} (f : BasedPairMap A B a b)
    (g : BasedPairMap B A b a) (hgf : g.comp f = BasedPairMap.id)
    (hfg : f.comp g = BasedPairMap.id) (n : ℕ) :
    Function.Bijective (RelHomotopyGroup.mapHom n f) := by
  refine Function.bijective_iff_has_inverse.2 ⟨RelHomotopyGroup.mapHom n g, fun x => ?_,
    fun x => ?_⟩
  · have := congrArg (fun φ => φ x) (RelHomotopyGroup.mapHom_comp (n := n) g f)
    simp only [MonoidHom.coe_comp, Function.comp_apply] at this
    rw [this, hgf, RelHomotopyGroup.mapHom_id]; rfl
  · have := congrArg (fun φ => φ x) (RelHomotopyGroup.mapHom_comp (n := n) f g)
    simp only [MonoidHom.coe_comp, Function.comp_apply] at this
    rw [this, hfg, RelHomotopyGroup.mapHom_id]; rfl

theorem ExcRange.of_bijective {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} {a : A} {b : B} {f : BasedPairMap A B a b}
    (h : ∀ n, Function.Bijective (RelHomotopyGroup.mapHom (n + 1) f)) (N : ℕ) :
    ExcRange f N :=
  ⟨fun n _ => (h n).2, fun n _ => (h n).1⟩

theorem PR_refl (P Q : Set X) (N : ℕ) : PR P Q P Q N := by
  intro hPQ hPQ' hQ hP p hp
  refine ExcRange.of_bijective (fun n => mapHom_bijective_of_inverse _
    (incl hPQ hPQ' hQ hP p hp) ?_ ?_ _) N <;>
  · apply BasedPairMap.ext; ext; rfl

/-- The relative groups of `(Q, Q)` are trivial. -/
theorem rel_self_trivial (Q : Set X) (a : rel Q Q) (n : ℕ) (x : π_rel (n + 3) Q (rel Q Q) a) :
    x = 1 := by
  induction x using Quotient.inductionOn with
  | h f =>
  rw [RelHomotopyGroup.one_def]
  exact RelHomotopyGroup.compression_criterion_1 (n + 2) Q (rel Q Q) a f f.1
    (by rintro _ ⟨y, rfl⟩; exact (f.1 y).2) (ContinuousMap.HomotopyRel.refl _ _)

theorem PR_self (P P' : Set X) (N : ℕ) : PR P P P' P' N := by
  intro hPQ hPQ' hQ hP p hp
  refine ExcRange.of_bijective (fun n => ⟨fun x y _ => ?_, fun y => ⟨1, ?_⟩⟩) N
  · rw [rel_self_trivial P _ n x, rel_self_trivial P _ n y]
  · rw [rel_self_trivial P' _ n y, map_one]

/-! ### Lifting cubes and homotopies to smaller pairs -/

section Lift

variable {P Q P₀ Q₀ : Set X} (hPQ₀ : P₀ ⊆ Q₀) (hPQ : P ⊆ Q) (hQ₀ : Q₀ ⊆ Q) (hP₀ : P₀ ⊆ P)
  (p : X) (hp₀ : p ∈ P₀) {n : ℕ}

/-- A cube of `(Q, P)` with image in `Q₀` and boundary in `P₀`, as a cube of `(Q₀, P₀)`. -/
def liftLoop (f : RelGenLoop n Q (rel P Q) (bp hPQ p (hP₀ hp₀)))
    (hr : ∀ y, (f.1 y : X) ∈ Q₀) (hb : ∀ y ∈ ∂I^n, (f.1 y : X) ∈ P₀) :
    RelGenLoop n Q₀ (rel P₀ Q₀) (bp hPQ₀ p hp₀) :=
  ⟨⟨fun y => ⟨f.1 y, hr y⟩, (continuous_subtype_val.comp f.1.continuous).subtype_mk _⟩,
    fun y hy => hb y hy, fun y hy => by
      apply Subtype.ext
      change ((f.1 y : Q) : X) = p
      rw [f.2.2 y hy]; rfl⟩

theorem map_liftLoop (f : RelGenLoop n Q (rel P Q) (bp hPQ p (hP₀ hp₀)))
    (hr : ∀ y, (f.1 y : X) ∈ Q₀) (hb : ∀ y ∈ ∂I^n, (f.1 y : X) ∈ P₀) :
    RelGenLoop.map (incl hPQ₀ hPQ hQ₀ hP₀ p hp₀) (liftLoop hPQ₀ hPQ hP₀ p hp₀ f hr hb) = f := by
  apply Subtype.ext; ext; rfl

/-- A homotopy in `(Q, P)` of two lifted cubes, with image in `Q₀` and boundary in `P₀`, lifts. -/
theorem homotopic_of_lift (f g : RelGenLoop n Q₀ (rel P₀ Q₀) (bp hPQ₀ p hp₀))
    (H : ContinuousMap.HomotopyWith (RelGenLoop.map (incl hPQ₀ hPQ hQ₀ hP₀ p hp₀) f).1
        (RelGenLoop.map (incl hPQ₀ hPQ hQ₀ hP₀ p hp₀) g).1
        (fun h => h ∈ RelGenLoop n Q (rel P Q) (bp hPQ p (hP₀ hp₀))))
    (hr : ∀ ty, (H ty : X) ∈ Q₀) (hb : ∀ t y, y ∈ (∂I^n) → (H (t, y) : X) ∈ P₀) :
    RelGenLoop.Homotopic f g := by
  refine ⟨⟨⟨⟨fun ty => ⟨(H ty : X), hr ty⟩,
    (continuous_subtype_val.comp H.continuous).subtype_mk _⟩, fun y => ?_, fun y => ?_⟩,
    fun t => ⟨fun y hy => hb t y hy, fun y hy => ?_⟩⟩⟩
  · apply Subtype.ext
    have h := congrArg Subtype.val (H.apply_zero y)
    exact h
  · apply Subtype.ext
    have h := congrArg Subtype.val (H.apply_one y)
    exact h
  · apply Subtype.ext
    have h := congrArg Subtype.val ((H.prop t).2 y hy)
    exact h

end Lift

/-! ### Compact exhaustion -/

section Directed

variable {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]

/-- **Compact exhaustion.** -/
theorem PR_of_directed {P Q P' Q' : Set X} (Pk Qk Pk' Qk' : ι → Set X) {N : ℕ}
    (hPQk : ∀ i, Pk i ⊆ Qk i) (hPQk' : ∀ i, Pk' i ⊆ Qk' i) (hQk : ∀ i, Qk i ⊆ Qk' i)
    (hPk : ∀ i, Pk i ⊆ Pk' i) (hQs : ∀ i, Qk i ⊆ Q) (hPs : ∀ i, Pk i ⊆ P)
    (hQs' : ∀ i, Qk' i ⊆ Q') (hPs' : ∀ i, Pk' i ⊆ P')
    (hmQ : Monotone Qk) (hmP : Monotone Pk) (hmQ' : Monotone Qk') (hmP' : Monotone Pk')
    (hc : ∀ K, IsCompact K → K ⊆ Q → ∃ i, K ⊆ Qk i ∧ K ∩ P ⊆ Pk i)
    (hc' : ∀ K, IsCompact K → K ⊆ Q' → ∃ i, K ⊆ Qk' i ∧ K ∩ P' ⊆ Pk' i)
    (hk : ∀ i, PR (Pk i) (Qk i) (Pk' i) (Qk' i) N) : PR P Q P' Q' N := by
  intro hPQ hPQ' hQ hP p hp
  obtain ⟨i₀, -, hi₀⟩ := hc {p} isCompact_singleton (singleton_subset_iff.2 (hPQ hp))
  have hp₀ : p ∈ Pk i₀ := hi₀ ⟨rfl, hp⟩
  have nat : ∀ j (hpj : p ∈ Pk j),
      (incl (hPQk' j) hPQ' (hQs' j) (hPs' j) p (hPk j hpj)).comp
        (incl (hPQk j) (hPQk' j) (hQk j) (hPk j) p hpj) =
      (incl hPQ hPQ' hQ hP p hp).comp (incl (hPQk j) hPQ (hQs j) (hPs j) p hpj) := by
    intro j hpj; apply BasedPairMap.ext; ext; rfl
  refine ⟨fun n hn y => ?_, fun n hn x x' hxx' => ?_⟩
  · induction y using Quotient.inductionOn with
    | h f =>
    have hK : IsCompact (range fun y => ((f.1 y : Q') : X)) :=
      isCompact_range (continuous_subtype_val.comp f.1.continuous)
    obtain ⟨i₁, hK1, hK2⟩ := hc' _ hK (by rintro _ ⟨y, rfl⟩; exact (f.1 y).2)
    obtain ⟨j, hi₀j, hi₁j⟩ := directed_of (· ≤ ·) i₀ i₁
    have hpj : p ∈ Pk j := hmP hi₀j hp₀
    let f' := liftLoop (hPQk' j) hPQ' (hPs' j) p (hPk j hpj) f
      (fun y => hmQ' hi₁j (hK1 ⟨y, rfl⟩)) (fun y hy => hmP' hi₁j (hK2 ⟨⟨y, rfl⟩, f.2.1 y hy⟩))
    obtain ⟨z, hz⟩ := ((hk j) (hPQk j) (hPQk' j) (hQk j) (hPk j) p hpj).1 n hn ⟦f'⟧
    refine ⟨RelHomotopyGroup.map (incl (hPQk j) hPQ (hQs j) (hPs j) p hpj) z, ?_⟩
    rw [RelHomotopyGroup.mapHom_apply, RelHomotopyGroup.map_comp_apply, ← nat j hpj,
      ← RelHomotopyGroup.map_comp_apply]
    rw [RelHomotopyGroup.mapHom_apply] at hz
    rw [hz, RelHomotopyGroup.map_mk, map_liftLoop]
  · induction x using Quotient.inductionOn with
    | h f =>
    induction x' using Quotient.inductionOn with
    | h g =>
    have hfg : RelGenLoop.Homotopic (RelGenLoop.map (incl hPQ hPQ' hQ hP p hp) f)
        (RelGenLoop.map (incl hPQ hPQ' hQ hP p hp) g) := Quotient.exact hxx'
    obtain ⟨H⟩ := hfg
    have hK1 : IsCompact (range fun y => ((f.1 y : Q) : X)) :=
      isCompact_range (continuous_subtype_val.comp f.1.continuous)
    have hK2 : IsCompact (range fun y => ((g.1 y : Q) : X)) :=
      isCompact_range (continuous_subtype_val.comp g.1.continuous)
    have hK3 : IsCompact (range fun ty => ((H ty : Q') : X)) :=
      isCompact_range (continuous_subtype_val.comp H.continuous)
    obtain ⟨i₁, hf1, hf2⟩ := hc _ hK1 (by rintro _ ⟨y, rfl⟩; exact (f.1 y).2)
    obtain ⟨i₂, hg1, hg2⟩ := hc _ hK2 (by rintro _ ⟨y, rfl⟩; exact (g.1 y).2)
    obtain ⟨i₃, hH1, hH2⟩ := hc' _ hK3 (by rintro _ ⟨y, rfl⟩; exact (H y).2)
    obtain ⟨j₁, h01, h11⟩ := directed_of (· ≤ ·) i₀ i₁
    obtain ⟨j₂, h12, h22⟩ := directed_of (· ≤ ·) j₁ i₂
    obtain ⟨j, h2j, h3j⟩ := directed_of (· ≤ ·) j₂ i₃
    have h0j : i₀ ≤ j := (h01.trans h12).trans h2j
    have h1j : i₁ ≤ j := (h11.trans h12).trans h2j
    have h2j' : i₂ ≤ j := h22.trans h2j
    have hpj : p ∈ Pk j := hmP h0j hp₀
    let f' := liftLoop (hPQk j) hPQ (hPs j) p hpj f
      (fun y => hmQ h1j (hf1 ⟨y, rfl⟩)) (fun y hy => hmP h1j (hf2 ⟨⟨y, rfl⟩, f.2.1 y hy⟩))
    let g' := liftLoop (hPQk j) hPQ (hPs j) p hpj g
      (fun y => hmQ h2j' (hg1 ⟨y, rfl⟩)) (fun y hy => hmP h2j' (hg2 ⟨⟨y, rfl⟩, g.2.1 y hy⟩))
    have key : RelGenLoop.Homotopic
        (RelGenLoop.map (incl (hPQk j) (hPQk' j) (hQk j) (hPk j) p hpj) f')
        (RelGenLoop.map (incl (hPQk j) (hPQk' j) (hQk j) (hPk j) p hpj) g') :=
      homotopic_of_lift (hPQk' j) hPQ' (hQs' j) (hPs' j) p (hPk j hpj) _ _ H
        (fun ty => hmQ' h3j (hH1 ⟨ty, rfl⟩))
        (fun t y hy => hmP' h3j (hH2 ⟨⟨(t, y), rfl⟩, (H.prop t).1 y hy⟩))
    have e1 : RelHomotopyGroup.mapHom (n + 1)
        (incl (hPQk j) (hPQk' j) (hQk j) (hPk j) p hpj) ⟦f'⟧ =
        RelHomotopyGroup.mapHom (n + 1) (incl (hPQk j) (hPQk' j) (hQk j) (hPk j) p hpj) ⟦g'⟧ :=
      Quotient.sound key
    have e2 := ((hk j) (hPQk j) (hPQk' j) (hQk j) (hPk j) p hpj).2 n hn e1
    have e3 := congrArg (RelHomotopyGroup.map (incl (hPQk j) hPQ (hQs j) (hPs j) p hpj)) e2
    rw [RelHomotopyGroup.map_mk, RelHomotopyGroup.map_mk, map_liftLoop, map_liftLoop] at e3
    exact e3

end Directed

end StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision
