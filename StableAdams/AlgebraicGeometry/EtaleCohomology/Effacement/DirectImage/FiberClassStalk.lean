/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.Grp.FilteredColimits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stalk bijectivity of stratum comparisons from fibre classes

**`bijective_of_fibreClasses`**: the abstract form of the germ argument. Let `i : Z → Y` and let
`T : R_{i z} → G_z` be additive and compatible with germs through section maps
`φ_W : R(W) → G(i⁻¹ W)`. Suppose both sheaves carry fibre classes in a common group `E`:
* `f_R` on `R`, where vanishing classes have vanishing germs and every class occurs (for `σ_*` of a
  curve family, at every base point);
* `f_G` on `G`, compatible with restriction and with `φ`, and injective on arbitrarily small neighbourhoods of `z`
  (Serre fibre bijectivity on contractible sheets).

Then `T` is bijective. Injectivity uses only the first two properties; surjectivity uses injectivity of `f_G` on small
neighbourhoods.

The statement makes no reference to `{δ = 0}`, so the same argument applies to iterated strata `W`. For those, the
inputs are the fibre classes of the family restricted over `W` and the Serre property over sheets.
-/
noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {Y Z : TopCat.{0}} (i : Z ⟶ Y) (R : TopCat.Presheaf AddCommGrpCat.{0} Y)
  (G : TopCat.Presheaf AddCommGrpCat.{0} Z) (z : Z) (E : Type) [AddCommGroup E]

/-- **Stalk bijectivity from fibre classes.** Let `T : R_{i z} → G_z` be additive and compatible with germs through
section maps `φ_W : R(W) → G(i⁻¹ W)`. Suppose both sides carry fibre classes in a common group `E`:
`f_R` on `R` (vanishing classes give vanishing germs, every class occurs) and `f_G` on `G` (compatible with
restriction and with `φ`, and injective on arbitrarily small neighbourhoods of `z`). Then `T` is bijective. -/
theorem bijective_of_fibreClasses (T : R.stalk (i z) →+ G.stalk z)
    (φ : ∀ W : Opens Y, R.obj (op W) →+ G.obj (op ((Opens.map i).obj W)))
    (hT : ∀ (W : Opens Y) (hW : i z ∈ W) (s : R.obj (op W)),
      T (R.germ W (i z) hW s) = G.germ ((Opens.map i).obj W) z hW (φ W s))
    (fR : ∀ (W : Opens Y), i z ∈ W → R.obj (op W) →+ E)
    (fG : ∀ (V : Opens Z), z ∈ V → G.obj (op V) →+ E)
    (fG_res : ∀ {V' V : Opens Z} (h : V' ≤ V) (hz : z ∈ V') (u : G.obj (op V)),
      fG V' hz (G.map (homOfLE h).op u) = fG V (h hz) u)
    (fG_φ : ∀ (W : Opens Y) (hW : i z ∈ W) (s : R.obj (op W)), fG ((Opens.map i).obj W) hW (φ W s) = fR W hW s)
    (hR0 : ∀ (W : Opens Y) (hW : i z ∈ W) (s : R.obj (op W)), fR W hW s = 0 → R.germ W (i z) hW s = 0)
    (hRsurj : ∀ e : E, ∃ (W : Opens Y) (hW : i z ∈ W) (s : R.obj (op W)), fR W hW s = e)
    (hGinj : ∀ V : Opens Z, z ∈ V → ∃ V' : Opens Z, ∃ hz : z ∈ V', V' ≤ V ∧ Function.Injective (fG V' hz)) :
    Function.Bijective T := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq R t
    rw [hT] at ht
    have ht' : G.germ ((Opens.map i).obj W) z hW (φ W s) = G.germ ((Opens.map i).obj W) z hW 0 := by
      rw [map_zero]; exact ht
    obtain ⟨V0, hzV0, i0, j0, e0⟩ := TopCat.Presheaf.germ_eq G z hW hW _ _ ht'
    rw [map_zero] at e0
    apply hR0
    rw [← fG_φ, ← fG_res (leOfHom i0) hzV0]
    change fG V0 hzV0 (G.map i0.op (φ W s)) = 0
    rw [e0, map_zero]
  · intro g
    obtain ⟨U, hzU, u, rfl⟩ := TopCat.Presheaf.exists_germ_eq G g
    obtain ⟨W, hW, s, hs⟩ := hRsurj (fG U hzU u)
    obtain ⟨V', hzV', hV', hinj⟩ := hGinj (U ⊓ (Opens.map i).obj W) ⟨hzU, hW⟩
    have hVU : V' ≤ U := hV'.trans inf_le_left
    have hVW : V' ≤ (Opens.map i).obj W := hV'.trans inf_le_right
    have heq : G.map (homOfLE hVW).op (φ W s) = G.map (homOfLE hVU).op u := by
      apply hinj
      exact (fG_res hVW hzV' _).trans ((fG_φ W hW s).trans (hs.trans (fG_res hVU hzV' u).symm))
    refine ⟨R.germ W (i z) hW s, ?_⟩
    rw [hT, ← TopCat.Presheaf.germ_res_apply G (homOfLE hVW) z hzV', heq,
      TopCat.Presheaf.germ_res_apply G (homOfLE hVU) z hzV' u]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
