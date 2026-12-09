module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.Analysis.Complex.RiemannSurface.Finiteness.H1DiscVanishing

@[expose] public section

/-!
# Čech `H¹` of local subsheaves and Leray refinement

* `LocalSubsheaf X`: a subsheaf of the sheaf of `ℂ`-valued functions on `X`, given by a predicate
  `P W f` ("`f` is a section over `W`"): monotone, local on values, closed under `0, +, -`, and
  glueing along open covers.
* `IsCocycle`, `IsCobdry`, `H1Zero`: Čech 1-cocycles and coboundaries for a family of sets, and the
  vanishing of `H¹`.
* **`leray_surj`**: let `W` be a family of open sets refining `V` via `τ`, with `W` covering each
  `V i`. Suppose `H¹` vanishes on each `V i` for the cover `(V i ∩ W j)_j`. Then every cocycle `ζ` on
  `W` has the form `ζ j k = ξ (τ j) (τ k) + η k - η j` for a cocycle `ξ` on `V` and sections `η j` on
  `W j`.
* `holoSheaf`: holomorphic functions on open subsets of `ℂ`; `h1Zero_disc` is `cech_disc` in this
  language.
-/

noncomputable section

open Set Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **A local subsheaf of the sheaf of `ℂ`-valued functions.** -/
structure LocalSubsheaf (X : Type*) [TopologicalSpace X] where
  /-- `f` is a section over `W` -/
  P : Set X → (X → ℂ) → Prop
  mono : ∀ {W W' : Set X} {f : X → ℂ}, P W f → W' ⊆ W → P W' f
  congr : ∀ {W : Set X} {f g : X → ℂ}, P W f → (∀ x ∈ W, f x = g x) → P W g
  zero : ∀ W, P W 0
  add : ∀ {W : Set X} {f g : X → ℂ}, P W f → P W g → P W (f + g)
  neg : ∀ {W : Set X} {f : X → ℂ}, P W f → P W (-f)
  glue : ∀ {κ : Type} {W : κ → Set X} {f : X → ℂ}, (∀ a, IsOpen (W a)) → (∀ a, P (W a) f) →
    P (⋃ a, W a) f

namespace LocalSubsheaf

variable {X : Type*} [TopologicalSpace X] (S : LocalSubsheaf X)

lemma sub {W : Set X} {f g : X → ℂ} (hf : S.P W f) (hg : S.P W g) : S.P W (f - g) := by
  rw [sub_eq_add_neg]; exact S.add hf (S.neg hg)

variable {ι : Type*}

/-- Čech 1-cocycles on the family `V`. -/
def IsCocycle (V : ι → Set X) (c : ι → ι → X → ℂ) : Prop :=
  (∀ i j, S.P (V i ∩ V j) (c i j)) ∧ ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k, c i k x = c i j x + c j k x

/-- Čech 1-coboundaries on the family `V`. -/
def IsCobdry (V : ι → Set X) (c : ι → ι → X → ℂ) : Prop :=
  ∃ g : ι → X → ℂ, (∀ i, S.P (V i) (g i)) ∧ ∀ i j, ∀ x ∈ V i ∩ V j, c i j x = g j x - g i x

/-- **Vanishing of `H¹`** on the family `V`. -/
def H1Zero (V : ι → Set X) : Prop := ∀ c, S.IsCocycle V c → S.IsCobdry V c

variable {I J : Type} (V : I → Set X) (W : J → Set X)

/-- **Leray refinement**: cocycles on a refinement are cohomologous to restrictions of cocycles. -/
theorem leray_surj (hVo : ∀ i, IsOpen (V i)) (hWo : ∀ j, IsOpen (W j)) (τ : J → I)
    (hτ : ∀ j, W j ⊆ V (τ j)) (hcov : ∀ i, V i ⊆ ⋃ j, W j)
    (hH : ∀ i, S.H1Zero fun j => V i ∩ W j) (ζ : J → J → X → ℂ) (hζ : S.IsCocycle W ζ) :
    ∃ ξ : I → I → X → ℂ, ∃ η : J → X → ℂ, S.IsCocycle V ξ ∧ (∀ j, S.P (W j) (η j)) ∧
      ∀ j k, ∀ x ∈ W j ∩ W k, ζ j k x = ξ (τ j) (τ k) x + η k x - η j x := by
  classical
  -- local primitives on each `V i`
  have hloc : ∀ i, S.IsCobdry (fun j => V i ∩ W j) ζ := fun i => by
    refine hH i ζ ⟨fun j k => S.mono (hζ.1 j k) fun x hx => ⟨hx.1.2, hx.2.2⟩, ?_⟩
    intro j k l x hx
    exact hζ.2 j k l x ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2.2⟩
  choose g hgP hg using hloc
  -- independence of the index
  have hind : ∀ i l j j', ∀ x ∈ V i ∩ V l ∩ W j ∩ W j',
      g i j x - g l j x = g i j' x - g l j' x := fun i l j j' x hx => by
    have h1 := hg i j j' x ⟨⟨hx.1.1.1, hx.1.2⟩, ⟨hx.1.1.1, hx.2⟩⟩
    have h2 := hg l j j' x ⟨⟨hx.1.1.2, hx.1.2⟩, ⟨hx.1.1.2, hx.2⟩⟩
    linear_combination h1 - h2
  let ξ : I → I → X → ℂ := fun i l x =>
    if h : ∃ j, x ∈ W j then g i h.choose x - g l h.choose x else 0
  have hξval : ∀ i l j x, x ∈ V i ∩ V l ∩ W j → ξ i l x = g i j x - g l j x := fun i l j x hx => by
    have hex : ∃ j, x ∈ W j := ⟨j, hx.2⟩
    simp only [ξ, dite_eq_left hex]
    exact hind i l _ j x ⟨⟨hx.1, hex.choose_spec⟩, hx.2⟩
  have hξP : ∀ i l, S.P (V i ∩ V l) (ξ i l) := fun i l => by
    have hset : V i ∩ V l = ⋃ j, (V i ∩ V l ∩ W j) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov i hx.1)
        exact mem_iUnion.2 ⟨j, hx, hj⟩
      · intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact hj.1
    rw [hset]
    refine S.glue (fun j => ((hVo i).inter (hVo l)).inter (hWo j)) fun j => ?_
    refine S.congr (S.sub (S.mono (hgP i j) fun x hx => ⟨hx.1.1, hx.2⟩)
      (S.mono (hgP l j) fun x hx => ⟨hx.1.2, hx.2⟩)) fun x hx => ?_
    rw [hξval i l j x hx]
    rfl
  refine ⟨ξ, fun j => g (τ j) j, ⟨hξP, fun i l m x hx => ?_⟩, fun j => ?_, fun j k x hx => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov i hx.1.1)
    rw [hξval i m j x ⟨⟨hx.1.1, hx.2⟩, hj⟩, hξval i l j x ⟨⟨hx.1.1, hx.1.2⟩, hj⟩,
      hξval l m j x ⟨⟨hx.1.2, hx.2⟩, hj⟩]
    ring
  · exact S.mono (hgP (τ j) j) fun x hx => ⟨hτ j hx, hx⟩
  · have hxj : x ∈ V (τ j) := hτ j hx.1
    have hxk : x ∈ V (τ k) := hτ k hx.2
    rw [hξval (τ j) (τ k) k x ⟨⟨hxj, hxk⟩, hx.2⟩, hg (τ j) j k x ⟨⟨hxj, hx.1⟩, ⟨hxj, hx.2⟩⟩]
    ring

end LocalSubsheaf

/-- **The sheaf of holomorphic functions on open subsets of `ℂ`.** -/
def holoSheaf : LocalSubsheaf ℂ where
  P W f := DifferentiableOn ℂ f W
  mono hf hW := hf.mono hW
  congr hf h := hf.congr fun x hx => (h x hx).symm
  zero _ := differentiableOn_const 0
  add hf hg := hf.add hg
  neg hf := hf.neg
  glue {κ W f} hWo hf := fun x hx => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    exact ((hf a x ha).differentiableAt ((hWo a).mem_nhds ha)).differentiableWithinAt

/-- **`H¹` of a disc vanishes for finite open covers**, in the language of local subsheaves. -/
theorem h1Zero_disc {ι : Type} [Fintype ι] {R : ℝ} (hR : 0 < R) (U : ι → Set ℂ)
    (hUo : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Metric.ball (0 : ℂ) R) :
    holoSheaf.H1Zero U := fun c hc =>
  cech_disc hR U hUo hcov c hc.1 hc.2

end Artin

end StableAdams.EtaleHomotopyType
