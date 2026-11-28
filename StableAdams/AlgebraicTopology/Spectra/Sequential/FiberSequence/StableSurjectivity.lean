module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.FiniteMatchingObject
import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
import StableAdams.AlgebraicTopology.GammaSpace.PathCone.PointedKanCospanFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.SerreFibrationSurjectivity
import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.RealizedFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped unitInterval Topology Topology.Homotopy Simplicial
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum

noncomputable section
universe u

namespace StableAdams.FiberQuotientStableEquivalence

theorem spectrum_level_quotient_surjective {P E T Q B : Spectrum.{u}}
    (i : P ⟶ E) (t : P ⟶ T) (p : E ⟶ B) (b : T ⟶ B)
    (j : E ⟶ Q) (c : T ⟶ Q) (r : Q ⟶ B)
    (h : IsPullback i t p b) (hT : IsTerminal T) (hp : Spectrum.IsLevelFibration p)
    (hw : i ≫ j = t ≫ c) (he : j ≫ r = p) (n s : ℕ) :
    Function.Surjective (levelHom r n s) := by
  let L := Spectrum.level n ⋙ PtSSet.toSSet
  have : PreservesLimit (cospan p b) L := by dsimp [L]; infer_instance
  have : PreservesLimit (Functor.empty Spectrum.{u}) L := by dsimp [L]; infer_instance
  have hL : IsPullback (L.map i) (L.map t) (L.map p) (L.map b) := h.map L
  have hTL : IsTerminal (L.obj T) := hT.isTerminalObj L _
  haveI : Fibration (L.map p) := (SSet.modelCategoryQuillen.fibration_iff _).mpr (hp n)
  have hi : Set.range (realMap i n).f = fiber (realMap p n).f (B.rb n) := by
    have hr := realized_pullback_range (L.map i) (L.map t) (L.map p) (L.map b) hL hTL (T.rb n)
    change Set.range (realMap i n).f =
      fiber (realMap p n).f ((realMap b n).f (T.rb n)) at hr
    have hb : (realMap b n).f (T.rb n) = B.rb n := (realMap b n).map_pt
    simpa only [hb] using hr
  have hwL : L.map i ≫ L.map j = L.map t ≫ L.map c := by
    rw [← L.map_comp, ← L.map_comp, hw]
  have hc : ∀ x ∈ fiber (realMap p n).f (B.rb n), (realMap j n).f x = Q.rb n := by
    rw [← hi]
    have hc' := realized_collapse_const (L.map i) (L.map t) (L.map j) (L.map c) hTL hwL (T.rb n)
    change ∀ x ∈ Set.range (realMap i n).f,
      (realMap j n).f x = (realMap c n).f (T.rb n) at hc'
    have hb : (realMap c n).f (T.rb n) = Q.rb n := (realMap c n).map_pt
    simpa only [hb] using hc'
  have heL : (realMap r n).f.comp (realMap j n).f = (realMap p n).f := by
    have hl : L.map j ≫ L.map r = L.map p := by
      rw [← L.map_comp, he]
    have ht : SSet.toTop.map (L.map j) ≫ SSet.toTop.map (L.map r) = SSet.toTop.map (L.map p) := by
      rw [← SSet.toTop.map_comp, hl]
    exact congrArg TopCat.Hom.hom ht
  have hs := fibration_factor_surjective (realMap p n).f (B.rb n)
    ⟨E.rb n, (realMap p n).map_pt⟩
    (StableAdams.GammaSpaceHomotopyTheory.FiniteMatchingRealization.realization_serre (L.map p))
    (realMap j n).f (Q.rb n) (realMap r n).f hc (realMap r n).map_pt heL (s + 1)
  exact hs

theorem stableHomotopyGroupMap_surjective_of_levelHom {E B : Spectrum.{u}} (r : E ⟶ B)
    (hr : ∀ n s, Function.Surjective (levelHom r n s)) (q : ℤ) :
    Function.Surjective (stableHomotopyGroupMap r q) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  intro x
  obtain ⟨k, x, rfl⟩ := Concrete.colimit_exists_rep (B.stableDiagram q) x
  obtain ⟨y, hy⟩ := hr (stableN0 q + k) (stableS0 q + k) (Additive.toMul x)
  refine ⟨colimit.ι (E.stableDiagram q) k (Additive.ofMul y), ?_⟩
  have hm := ConcreteCategory.congr_hom (ι_colimMap (stableDiagramMap r q) k) (Additive.ofMul y)
  change stableHomotopyGroupMap r q (colimit.ι (E.stableDiagram q) k (Additive.ofMul y)) =
    colimit.ι (B.stableDiagram q) k (Additive.ofMul (levelHom r _ _ y)) at hm
  rw [hm, hy]
  rfl

theorem sequential_quotient_surjective {P E T Q B : Spectrum.{u}}
    (i : P ⟶ E) (t : P ⟶ T) (p : E ⟶ B) (b : T ⟶ B)
    (j : E ⟶ Q) (c : T ⟶ Q) (r : Q ⟶ B)
    (h : IsPullback i t p b) (hT : IsTerminal T) (hp : Spectrum.IsLevelFibration p)
    (hw : i ≫ j = t ≫ c) (he : j ≫ r = p) (q : ℤ) :
    Function.Surjective (stableHomotopyGroupMap r q) :=
  stableHomotopyGroupMap_surjective_of_levelHom r
    (spectrum_level_quotient_surjective i t p b j c r h hT hp hw he) q

end StableAdams.FiberQuotientStableEquivalence
