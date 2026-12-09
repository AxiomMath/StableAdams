/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Topology.Covering.Basic
public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberExact
import StableAdams.Topology.Covering.Sheets
import StableAdams.Topology.Sheaves.DirectImage.EvenlyCoveredGerm
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite pushforward of a local system along the covering locus

Let `f : X ⟶ Y` be finite-closed (`IsFiniteClosed`) and a covering over an open `O`. Let `Bs` be a basis at the
points of `O`, and `F` an abelian sheaf on `X` whose germ maps are bijective on every open `V` that `f` maps
injectively onto a member of `Bs`. Then:

* **`push_bijective_basis`**: every neighbourhood of every `y ∈ O` contains a member `U ∈ Bs` that lies in an evenly
  covered open, and on which every germ map of `f_* F` is bijective.

The proof cuts the sheets of `exists_sheets` down to `U` and applies `push_germ_bijective`. This is the
`presheafLocSys` input (germ maps bijective on a basis) for `f_* F`. With `f = ν : {δ = 0} → ℂ^{m'}` over its
covering locus, it gives the `i'`-part `ν_* i'^* F` of the base induction over the bad locus as a local
system on a dense open of `ℂ^{m'}`, as soon as `i'^* F` is one on the corresponding sheets.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.EtaleHomotopyType.FiniteAnalytic

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (F : TopCat.Sheaf AddCommGrpCat.{0} X)

/-- **Germ maps of `f_* F` are bijective on a basis of the covering locus.** -/
theorem push_bijective_basis (hf : IsFiniteClosed f) {O : Set Y} (hO : IsOpen O) (hcovO : IsCoveringMapOn f O)
    (Bs : Set (Opens Y)) (hbasis : ∀ y ∈ O, ∀ W : Opens Y, y ∈ W → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W)
    (hF : ∀ U ∈ Bs, ∀ V : Opens X, (V : Set X) ⊆ f ⁻¹' U → Set.InjOn f V → f '' V = U →
      ∀ x (hx : x ∈ V), Function.Bijective (F.presheaf.germ V x hx)) :
    ∀ y ∈ O, ∀ W : Opens Y, y ∈ W → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W ∧
      ∀ y' (hy' : y' ∈ U), Function.Bijective ((f _* F.presheaf).germ U y' hy') := by
  intro y hy W hyW
  obtain ⟨U₀, hU₀, hyU₀, hU₀W, V₀, hV₀o, -, hV₀U, hcov₀, hdisj₀, hinj₀, himg₀⟩ :=
    exists_sheets hcovO hy W.isOpen hyW hO
  obtain ⟨U, hUBs, hyU, hUU₀⟩ := hbasis y hy ⟨U₀, hU₀⟩ hyU₀
  refine ⟨U, hUBs, hyU, fun z hz => (hU₀W (hUU₀ hz)).1, fun y' hy' => ?_⟩
  have hUsub : (U : Set Y) ⊆ U₀ := hUU₀
  have hfU : IsOpen (f ⁻¹' (U : Set Y)) := U.isOpen.preimage f.hom.continuous
  -- the sheet of `V₀` through a point over `U`
  have hsheet : ∀ x : Fib f y', ∃ x₀, x.1 ∈ V₀ x₀ := fun x =>
    hcov₀ x.1 (by rw [x.2]; exact hUsub hy')
  choose s hs using hsheet
  -- two points over `y'` in one sheet coincide
  have huniq : ∀ a b : Fib f y', s a = s b → a = b := fun a b hab =>
    Subtype.ext (hinj₀ (s a) (hs a) (hab ▸ hs b) (a.2.trans b.2.symm))
  let V : Fib f y' → Opens X := fun x => ⟨V₀ (s x) ∩ f ⁻¹' U, (hV₀o _).inter hfU⟩
  have hxV : ∀ x, x.1 ∈ V x := fun x => ⟨hs x, by change f x.1 ∈ U; rw [x.2]; exact hy'⟩
  have hVU : ∀ x, V x ≤ (Opens.map f).obj U := fun x _ hz => hz.2
  have hcov : ∀ z ∈ (Opens.map f).obj U, ∃ x, z ∈ V x := by
    intro z hz
    have hz' : f z ∈ (U : Set Y) := hz
    obtain ⟨x₀, hx₀⟩ := hcov₀ z (hUsub hz')
    have hy'₀ : y' ∈ f '' V₀ x₀ := by rw [himg₀]; exact hUsub hy'
    obtain ⟨w, hw, hwy⟩ := hy'₀
    let xx : Fib f y' := ⟨w, hwy⟩
    have hsx : s xx = x₀ := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj₀ _ _ hne) (hs xx) hw
    exact ⟨xx, by rw [hsx]; exact hx₀, hz'⟩
  have hdisj : ∀ a b, a ≠ b → Disjoint (V a : Set X) (V b) := fun a b hab =>
    ((hdisj₀ _ _ fun h => hab (huniq a b h)).mono Set.inter_subset_left Set.inter_subset_left)
  have hbij : ∀ x, Function.Bijective (F.presheaf.germ (V x) x.1 (hxV x)) := by
    intro x
    refine hF U hUBs (V x) (fun z hz => hz.2) ((hinj₀ (s x)).mono Set.inter_subset_left) ?_ x.1 (hxV x)
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hu
      have hu₀ : u ∈ f '' V₀ (s x) := by rw [himg₀]; exact hUsub hu
      obtain ⟨w, hw, rfl⟩ := hu₀
      exact ⟨w, ⟨hw, hu⟩, rfl⟩
  exact push_germ_bijective f F hf U y' hy' V hxV hVU hcov hdisj hbij

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
