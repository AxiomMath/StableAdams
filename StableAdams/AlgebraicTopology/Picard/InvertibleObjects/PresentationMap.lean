module

public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibration
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.InvertibleMaps

noncomputable section
universe u
variable {E D : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (q : D ⟶ CoCart.NFin.{u})
  (hp : leftFibrations p) (hq : leftFibrations q)
  (g : D ⟶ E) (hg : g ≫ p = q)

abbrev fibreMap (n : ℕ) := CommaRect.fibMap q (CoCart.pt n) g hg

theorem fibreMap_ι (n : ℕ) :
    fibreMap p q g hg n ≫ (CommaRect.Eb p (CoCart.pt n)).ι =
      (CommaRect.Eb q (CoCart.pt n)).ι ≫ g := rfl

include hp in
theorem lifted_map {m n : ℕ} (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
    (x : InvertibleComponents.vertex q m) (y : InvertibleComponents.vertex q n)
    (h : InvertibleComponents.Lifted q f x y) :
    InvertibleComponents.Lifted p f
      ((fibreMap p q g hg m).app _ x) ((fibreMap p q g hg n).app _ y) := by
  obtain ⟨e, he, hx, hy, _⟩ := h
  refine ⟨e ≫ g, ?_, ?_, ?_, CoCart.leftFibration_isCoCartesian p hp _⟩
  · rw [Category.assoc, hg, he]
  · rw [← Category.assoc, hx, Category.assoc, ← fibreMap_ι,
      ← Category.assoc, SSet.yonedaEquiv_symm_comp]
  · rw [← Category.assoc, hy, Category.assoc, ← fibreMap_ι,
      ← Category.assoc, SSet.yonedaEquiv_symm_comp]

theorem component_natural {m n : ℕ}
    (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
    (a : (CommaRect.Eb q (CoCart.pt m) : SSet.{u}).π₀) :
    InvertibleComponents.act p hp f (mapπ₀ (fibreMap p q g hg m) a) =
      mapπ₀ (fibreMap p q g hg n) (InvertibleComponents.act q hq f a) := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, hxy⟩ := InvertibleComponents.lifted_exists q hq f x
  have h := InvertibleComponents.lifted_component p hp f _ _
    (lifted_map p q hp g hg f x y hxy)
  change InvertibleComponents.act p hp f (π₀.mk ((fibreMap p q g hg m).app _ x)) =
    mapπ₀ (fibreMap p q g hg n) (InvertibleComponents.act q hq f (π₀.mk x))
  rw [show InvertibleComponents.act q hq f (π₀.mk x) = π₀.mk y from
    InvertibleComponents.lifted_component q hq f x y hxy]
  exact h

theorem tensor_map (x y z : InvertibleComponents.vertex q 1)
    (h : InvertibleComponents.Tensor q hq x y z) :
    InvertibleComponents.Tensor p hp ((fibreMap p q g hg 1).app _ x)
      ((fibreMap p q g hg 1).app _ y) ((fibreMap p q g hg 1).app _ z) := by
  obtain ⟨w, hx, hy, hz⟩ := h
  refine ⟨(fibreMap p q g hg 2).app _ w, ?_, ?_, lifted_map p q hp g hg _ w z hz⟩
  · exact (component_natural p q hp hq g hg (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 2 0) (π₀.mk w)).trans
      (congrArg (mapπ₀ (fibreMap p q g hg 1)) hx)
  · exact (component_natural p q hp hq g hg (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 2 1) (π₀.mk w)).trans
      (congrArg (mapπ₀ (fibreMap p q g hg 1)) hy)

include hp in
theorem unit_map (x : InvertibleComponents.vertex q 1)
    (h : InvertibleComponents.Unit q x) :
    InvertibleComponents.Unit p ((fibreMap p q g hg 1).app _ x) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨(fibreMap p q g hg 0).app _ z, lifted_map p q hp g hg _ z x hz⟩

end
end StableAdams.PicardGammaSpace.InvertibleMaps
