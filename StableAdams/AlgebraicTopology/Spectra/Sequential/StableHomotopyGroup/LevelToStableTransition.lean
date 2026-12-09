module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.DegreeCast
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open scoped Topology.Homotopy Simplicial

namespace StableAdams.LevelToStableHomotopyGroup

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum

universe u
noncomputable section

theorem orderedDegree_succ (n m : ℕ) :
    orderedDegree (n + 1) (m + 1) = orderedDegree n m := by
  simp only [orderedDegree]
  omega

theorem tailIndex_succ (n m : ℕ) :
    tailIndex (n + 1) (m + 1) = tailIndex n m + 1 := by
  simp only [tailIndex]
  omega

theorem degreeEquiv_stageLeg (E : Spectrum.{u}) {q r : ℤ} (h : q = r)
    (k n s : ℕ) (hn : stableN0 q + k = n) (hs : stableS0 q + k = s)
    (hn' : stableN0 r + k = n) (hs' : stableS0 r + k = s)
    (a : Additive (HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n))) :
    degreeEquiv E h (stageLeg E q k n s hn hs a) =
      stageLeg E r k n s hn' hs' a := by
  subst r
  rfl

theorem stageLeg_succ (E : Spectrum.{u}) (q : ℤ) (k n s : ℕ)
    (hn : stableN0 q + k = n) (hs : stableS0 q + k = s)
    (a : HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    stageLeg E q (k + 1) (n + 1) (s + 1) (by omega) (by omega)
        (Additive.ofMul (E.suspMap n (s + 2) a)) =
      stageLeg E q k n s hn hs (Additive.ofMul a) := by
  subst n
  subst s
  exact StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.ιS_succ q E k a

theorem levelToOrdered_susp (E : Spectrum.{u}) (n m : ℕ)
    (a : HomotopyGroup (Fin m) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    degreeEquiv E (orderedDegree_succ n m)
        (levelToOrdered E (n + 1) (m + 1) (E.suspMap n m a)) =
      levelToOrdered E n m a := by
  have hn : stableN0 (orderedDegree n m) + tailIndex (n + 1) (m + 1) = (n + 1) + 2 := by
    rw [tailIndex_succ]
    have := tail_level n m
    omega
  have hs : stableS0 (orderedDegree n m) + tailIndex (n + 1) (m + 1) = m + 1 := by
    rw [tailIndex_succ]
    have := tail_offset n m
    omega
  unfold levelToOrdered tailLeg
  rw [degreeEquiv_stageLeg E (orderedDegree_succ n m) _ _ _ _ _ hn hs]
  have h := stageLeg_succ E (orderedDegree n m) (tailIndex n m) (n + 2) m
    (tail_level n m) (tail_offset n m) (twoSusp E n m a)
  simpa only [tailIndex_succ, twoSusp, Function.comp_apply, Nat.add_assoc] using h

end
end StableAdams.LevelToStableHomotopyGroup
