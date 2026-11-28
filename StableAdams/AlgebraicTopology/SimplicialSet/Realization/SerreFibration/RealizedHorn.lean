module

public import StableAdams.Topology.Homotopy.SerreFibration.HornRetraction
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Points
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized horn inclusions against Serre fibrations

The realized horn `|Λ[n+1, i]| → |Δ[n+1]|` is a closed embedding whose image corresponds to the
topological horn `hornSet n i` under `stdSimplexHomeo`. Hence, if the realization `|p|` of a map of
simplicial sets is a Serre fibration, it has the right lifting property against realized horn
inclusions, and `Sing |p|` is a Kan fibration.
Ownership: gamma-spectra helper, namespace `StableAdams.GammaSpaceHomotopyTheory.Serre`.
-/

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.FiniteRealization StableAdams.GammaSpaceHomotopyTheory.ChainCoupling

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.Serre

/-- The image of the realized horn inclusion is the topological horn. -/
theorem range_toTop_horn (n : ℕ) (i : Fin (n + 2)) :
    Set.range (SSet.toTop.map (SSet.horn.{u} (n + 1) i).ι) =
      stdSimplexHomeo.{u} (n + 1) '' hornSet n i := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨m, s, w, rfl⟩ := exists_simplex x
    rw [toTop_ι_simplex]
    refine ⟨_, ?_, rfl⟩
    obtain ⟨j, hj, hjr⟩ := (SSet.mem_horn_iff_notMem_range s.1 i).1 s.2
    exact ⟨j, hj, map_apply_eq_zero _ fun k hk => hjr ⟨k, hk⟩⟩
  · rintro ⟨μ, ⟨j, hj, h0⟩, rfl⟩
    have hmem : supp.{u} μ ∈ (SSet.horn.{u} (n + 1) i).obj _ := by
      refine (SSet.mem_horn_iff_notMem_range _ i).2 ⟨j, hj, ?_⟩
      rintro ⟨k, hk⟩
      have hpos := gEnum_pos μ k
      have hk' : gEnum μ k = j := hk
      rw [hk', h0] at hpos
      exact lt_irrefl _ hpos
    let s : ((SSet.horn.{u} (n + 1) i : SSet.Subcomplex _) : SSet.{u}) _⦋gDim μ⦌ :=
      ⟨supp μ, hmem⟩
    refine ⟨simplex s (gWeights μ), (toTop_ι_simplex _ s (gWeights μ)).trans ?_⟩
    congr 1
    unfold bary
    change stdSimplex.map (SSet.stdSimplex.objEquiv (supp μ)).toOrderHom (gWeights μ) = μ
    rw [supp, Equiv.apply_symm_apply]
    exact map_gEnum_gWeights μ

/-- (S7) If `|p|` is a Serre fibration, it lifts against realized horn inclusions. -/
theorem hasLiftingProperty_toTop_horn {E B : SSet.{u}} (p : E ⟶ B)
    (hq : IsSerre (SSet.toTop.map p).hom) (n : ℕ) (i : Fin (n + 2)) :
    HasLiftingProperty (SSet.toTop.map Λ[n + 1, i].ι) (SSet.toTop.map p) := by
  set ι := SSet.toTop.map Λ[n + 1, i].ι with hιdef
  have hemb : Topology.IsEmbedding ι :=
    (ClosedMono.isClosedEmbedding_toTop_map (Λ[n + 1, i].ι)).isEmbedding
  let θ := hemb.toHomeomorph
  have hR : HasRLPSet (Set.range ι) (SSet.toTop.map p).hom := by
    refine HasRLPSet.of_homeomorph (stdSimplexHomeo.{u} (n + 1)).symm (fun z => ?_)
      (hq.hasRLPSet_hornSet n i)
    rw [hιdef, range_toTop_horn]
    constructor
    · intro h; exact ⟨_, h, by simp⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  refine ⟨fun {f b} sq => ?_⟩
  have hw : ∀ x, (SSet.toTop.map p) (f x) = b (ι x) := fun x =>
    ConcreteCategory.congr_hom sq.w x
  obtain ⟨l, hl, hpl⟩ := hR (f.hom.comp (θ.symm : C(Set.range ι, _))) b.hom (fun s => by
    obtain ⟨_, x, rfl⟩ := s
    have : θ.symm ⟨ι x, ⟨x, rfl⟩⟩ = x := θ.symm_apply_eq.2 (Subtype.ext (by simp [θ]))
    simp [this, hw])
  refine ⟨⟨{ l := TopCat.ofHom l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext x
    have := hl ⟨ι x, ⟨x, rfl⟩⟩
    have h2 : θ.symm ⟨ι x, ⟨x, rfl⟩⟩ = x := θ.symm_apply_eq.2 (Subtype.ext (by simp [θ]))
    simp only [ContinuousMap.comp_apply] at this
    change l (ι x) = f x
    rw [this]
    exact congrArg (fun y => f y) h2
  · ext x
    exact ConcreteCategory.congr_hom (congrArg TopCat.ofHom hpl) x

open SSet.modelCategoryQuillen in
/-- If `|p|` is a Serre fibration, then `Sing |p|` is a Kan fibration. -/
theorem fibration_toSSet_toTop_of_isSerre {E B : SSet.{u}} (p : E ⟶ B)
    (hq : IsSerre (SSet.toTop.map p).hom) :
    HomotopicalAlgebra.Fibration (TopCat.toSSet.map (SSet.toTop.map p)) := by
  rw [fibration_iff]
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  exact (sSetTopAdj.hasLiftingProperty_iff _ _).1 (hasLiftingProperty_toTop_horn p hq n i)

end StableAdams.GammaSpaceHomotopyTheory.Serre
