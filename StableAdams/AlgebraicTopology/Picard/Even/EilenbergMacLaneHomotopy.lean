module

public import StableAdams.AlgebraicTopology.Picard.Even.RankMap
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Separation.CompletelyRegular
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Constant
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.OmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.Level
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open scoped Topology.Homotopy

noncomputable section
universe u

namespace StableAdams.EvenPicardSpectrum

theorem omega_level_high_subsingleton (E : Spectrum.{u}) (hE : E.IsOmegaSpectrum)
    (h0 : ∀ k : ℕ, Subsingleton (HomotopyGroup (Fin (k + 1))
      (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0))) :
    ∀ n k : ℕ, Subsingleton (HomotopyGroup (Fin (k + n + 1))
      (SSet.toTop.obj (toSSet.obj (E.E n))) (E.rb n)) := by
  intro n
  induction n with
  | zero => intro k; simpa using h0 k
  | succ n ih =>
    intro k
    have hsub := ih k
    have hs := (RelativeCategoryHammocks.bijective_suspMap hE n (k + n)).2
    refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    exact congrArg _ (hsub.elim x y)

theorem omega_stable_positive_zero (E : Spectrum.{u}) (hE : E.IsOmegaSpectrum)
    (h0 : ∀ k : ℕ, Subsingleton (HomotopyGroup (Fin (k + 1))
      (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0))) (q : ℤ) (hq : 0 < q) :
    IsZero (E.stableHomotopyGroup q) := by
  have hz : ∀ k, IsZero ((E.stableDiagram q).obj k) := by
    intro k
    have hidx : stableS0 q + k + 2 = (stableS0 q + 2 - stableN0 q - 1) + (stableN0 q + k) + 1 := by
      unfold stableS0 stableN0
      omega
    have hp := omega_level_high_subsingleton E hE h0 (stableN0 q + k)
      (stableS0 q + 2 - stableN0 q - 1)
    rw [← hidx] at hp
    have ha : Subsingleton (Additive (HomotopyGroup (Fin (stableS0 q + k + 2))
      (SSet.toTop.obj (toSSet.obj (E.E (stableN0 q + k)))) (E.rb (stableN0 q + k)))) := hp
    exact @AddCommGrpCat.isZero_of_subsingleton _ ha
  rw [IsZero.iff_id_eq_zero]
  exact colimit.hom_ext fun k => (hz k).eq_of_src _ _

theorem hm_nabla_zero_discrete (G : Type u) [CommGroup G] :
    DiscreteTopology (SSet.toTop.obj (toSSet.obj ((nablaFunctor.obj (GrouplikeOmegaSpectrum.HM G)).E 0))) := by
  haveI : DiscreteTopology (SSet.toTop.obj ((GrouplikeOmegaSpectrum.HM G).level 1)) :=
    constantRealization_discrete _
  exact (TopCat.homeoOfIso (SSet.toTop.mapIso
    (toSSet.mapIso (GrouplikeOmegaSpectrum.HM G).nablaZeroIso))).isEmbedding.discreteTopology

theorem hm_nabla_nonzero_zero (G : Type u) [CommGroup G] (q : ℤ) (hq : q ≠ 0) :
    IsZero ((nablaFunctor.obj (GrouplikeOmegaSpectrum.HM G)).stableHomotopyGroup q) := by
  rcases lt_or_gt_of_ne hq with h | h
  · exact StableAdams.ConnectiveComplexKTheory.GammaConnectivity.isZero_stableHomotopyGroup_nabla_universe _ q h
  · haveI := hm_nabla_zero_discrete G
    exact omega_stable_positive_zero _ (GrouplikeOmegaSpectrum.nabla_isOmegaSpectrum_of_grouplike
      (GrouplikeOmegaSpectrum.hm_isSpecial G) (GrouplikeOmegaSpectrum.hm_isGrouplike G))
      (fun k => homotopyGroup_discrete _ k) q h

theorem hm_replacement_nonzero_zero (G : Type u) [CommGroup G] (q : ℤ) (hq : q ≠ 0) :
    IsZero ((Spectrum.qFunctor.obj (nablaFunctor.obj (GrouplikeOmegaSpectrum.HM G))).stableHomotopyGroup q) := by
  let := OmegaSpectrumReplacement.omega_spectrum_replacement.2.2 (nablaFunctor.obj (GrouplikeOmegaSpectrum.HM G)) q
  exact (hm_nabla_nonzero_zero G q hq).of_iso
    (asIso (stableHomotopyGroupMap (qUnitNat.app (nablaFunctor.obj (GrouplikeOmegaSpectrum.HM G))) q)).symm

theorem rankSpectrumTarget_nonzero_zero (q : ℤ) (hq : q ≠ 0) :
    IsZero (rankSpectrumTarget.stableHomotopyGroup q) :=
  hm_replacement_nonzero_zero RankGroup q hq

end StableAdams.EvenPicardSpectrum
