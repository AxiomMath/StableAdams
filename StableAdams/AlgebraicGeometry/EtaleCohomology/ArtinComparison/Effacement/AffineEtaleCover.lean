module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.QuasiAffine
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Killable classes on affine schemes die on affine étale surjections

**`killable_affine`**: on an affine `Z`, a killable class dies on an affine étale surjection
(finitely many affine opens of the killing cover already surject, by quasi-compactness and openness
of étale maps).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {p : ℕ} [Fact p.Prime]

/-- **Killing covers of affine schemes can be taken affine.** -/
theorem killable_affine {Z : Over SpecC} [IsAffine Z.left] {n : ℕ}
    {c : ConstCoh.H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj Z)) n} (h : Killable p Z n c) :
    ∃ (W : Over SpecC) (g : W ⟶ Z), IsAffine W.left ∧ Etale g.left ∧ Surjective g.left ∧
      ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map g)) n c = 0 := by
  classical
  obtain ⟨W, g, hge, hgs, hc⟩ := h
  let 𝒰 := W.left.affineCover
  have hopen : ∀ i, IsOpen (Set.range (𝒰.f i ≫ g.left)) := fun i =>
    (𝒰.f i ≫ g.left).isOpenMap.isOpen_range
  have hcov : (Set.univ : Set Z.left) ⊆ ⋃ i, Set.range (𝒰.f i ≫ g.left) := fun z _ => by
    obtain ⟨w, rfl⟩ := hgs.surj z
    obtain ⟨x, hx⟩ := 𝒰.covers w
    exact Set.mem_iUnion.2 ⟨𝒰.idx w, x, by rw [Scheme.Hom.comp_apply, hx]⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  let ι := {i // i ∈ F}
  let X : ι → Scheme.{0} := fun i => 𝒰.X i.1
  let WW : Over SpecC := Over.mk (Sigma.desc fun i : ι => 𝒰.f i.1 ≫ W.hom)
  let H : WW ⟶ W := Over.homMk (Sigma.desc fun i : ι => 𝒰.f i.1) (by
    apply Sigma.hom_ext; intro i
    simp [WW])
  refine ⟨WW, H ≫ g, ?_, ?_, ?_, ?_⟩
  · change IsAffine (∐ X); infer_instance
  · change Etale (H.left ≫ g.left)
    have : Etale H.left := by
      have : IsZariskiLocalAtSource @Etale :=
        HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
      exact IsZariskiLocalAtSource.sigmaDesc fun i => inferInstance
    infer_instance
  · change Surjective (H.left ≫ g.left)
    constructor
    intro z
    obtain ⟨i, hi, x, hx⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ z))
    refine ⟨Sigma.ι X ⟨i, hi⟩ x, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    change (Sigma.ι X ⟨i, hi⟩ ≫ Sigma.desc (fun i : ι => 𝒰.f i.1) ≫ g.left) x = z
    rw [Sigma.ι_desc_assoc]
    exact hx
  · rw [Functor.map_comp, Functor.map_comp, ConstCoh.Hmap_comp_apply, hc, map_zero]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
