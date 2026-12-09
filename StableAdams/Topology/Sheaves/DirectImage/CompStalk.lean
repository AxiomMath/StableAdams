module

public import StableAdams.Topology.Sheaves.DirectImage.OpenEmbedding
import StableAdams.Topology.Sheaves.DirectImage.ClosedEmbedding
import StableAdams.Topology.Sheaves.DirectImage.Comp
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher direct images of a composite, pointwise

If `f : X ⟶ Y` has vanishing higher direct images on an abelian
sheaf `F` (all degrees), then for any `g : Y ⟶ Z` and any point `z`, the stalk at `z` of `R^{n+1} (f ≫ g)_* F`
vanishes iff that of `R^{n+1} g_* (f_* F)` does: the natural Leray equivalence identifies the two
presheaves of classes. In particular, for a closed embedding `i`, the higher direct images of `i_* G` along `g`
are those of `G` along `i ≫ g`.

* **`extLocVanishAt_comp_iff`**, **`extLocVanish_comp_iff`**;
* **`closed_extLocVanish_comp_iff`**.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- **Pointwise composition law for higher direct images.** -/
theorem extLocVanishAt_comp_iff (hf : ∀ n, ExtLocVanish f F n) (n : ℕ) (z : Z) :
    ExtLocVanishAt (f ≫ g) F n z ↔ ExtLocVanishAt g ((pushF f).obj F) n z := by
  constructor
  · intro h V hz c
    obtain ⟨W, hWV, hzW, hc⟩ := h V hz (pushExtEquiv' f F hf ((Opens.map g).obj V) n c)
    refine ⟨W, hWV, hzW, (pushExtEquiv' f F hf ((Opens.map g).obj W) n).injective ?_⟩
    rw [pushExtEquiv'_natural, map_zero]
    exact hc
  · intro h V hz c
    let c' := (pushExtEquiv' f F hf ((Opens.map g).obj V) n).symm c
    obtain ⟨W, hWV, hzW, hc'⟩ := h V hz c'
    refine ⟨W, hWV, hzW, ?_⟩
    have := pushExtEquiv'_natural f F hf ((Opens.map g).monotone hWV) n c'
    have hcc : pushExtEquiv' f F hf ((Opens.map g).obj V) n c' = c := AddEquiv.apply_symm_apply _ _
    rw [hc', map_zero, hcc] at this
    exact this.symm

/-- **Composition law for higher direct images.** -/
theorem extLocVanish_comp_iff (hf : ∀ n, ExtLocVanish f F n) (n : ℕ) :
    ExtLocVanish (f ≫ g) F n ↔ ExtLocVanish g ((pushF f).obj F) n := by
  rw [extLocVanish_iff_forall_at, extLocVanish_iff_forall_at]
  exact forall_congr' fun z => extLocVanishAt_comp_iff f g F hf n z

variable {W : TopCat.{u}} (i : W ⟶ Y) (hi : Topology.IsClosedEmbedding i)
  (G : Sheaf (Opens.grothendieckTopology W) AddCommGrpCat.{u})

include hi in
/-- **Higher direct images of a sheaf supported on a closed subspace.** -/
theorem closed_extLocVanish_comp_iff (n : ℕ) :
    ExtLocVanish (i ≫ g) G n ↔ ExtLocVanish g ((pushF i).obj G) n :=
  extLocVanish_comp_iff i g G (fun m => extLocVanish_of_isClosedEmbedding i hi G m) n

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
