module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open scoped Topology.Homotopy Simplicial

namespace StableAdams.LevelToStableHomotopyGroup

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks

universe u
noncomputable section

def orderedDegree (n m : ℕ) : ℤ := (m : ℤ) - n

def tailIndex (n m : ℕ) : ℕ := min (n + 2) m

theorem tail_level (n m : ℕ) :
    stableN0 (orderedDegree n m) + tailIndex n m = n + 2 := by
  simp only [stableN0, orderedDegree, tailIndex]
  omega

theorem tail_offset (n m : ℕ) :
    stableS0 (orderedDegree n m) + tailIndex n m = m := by
  simp only [stableS0, stableN0, orderedDegree, tailIndex]
  omega

def stageCast (E : Spectrum.{u}) (q : ℤ) (k n s : ℕ)
    (hn : stableN0 q + k = n) (hs : stableS0 q + k = s) :
    Additive (HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) ≃+
      (E.stableDiagram q).obj k := by
  subst n
  subst s
  exact AddEquiv.refl _

theorem stageCast_natural {E F : Spectrum.{u}} (f : E ⟶ F)
    (q : ℤ) (k n s : ℕ) (hn : stableN0 q + k = n) (hs : stableS0 q + k = s)
    (a : HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    stageCast F q k n s hn hs (Additive.ofMul (lev f n (s + 2) a)) =
      (stableDiagramMap f q).app k (stageCast E q k n s hn hs (Additive.ofMul a)) := by
  subst n
  subst s
  rfl

def stageLeg (E : Spectrum.{u}) (q : ℤ) (k n s : ℕ)
    (hn : stableN0 q + k = n) (hs : stableS0 q + k = s) :
    Additive (HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) →+
      E.stableHomotopyGroup q :=
  (colimit.ι (E.stableDiagram q) k).hom.comp (stageCast E q k n s hn hs).toAddMonoidHom

theorem stageLeg_bijective {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum)
    (q : ℤ) (k n s : ℕ) (hn : stableN0 q + k = n) (hs : stableS0 q + k = s) :
    Function.Bijective (stageLeg E q k n s hn hs) :=
  (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.bijective_colimit_ι_of_isOmegaSpectrum hE q k).comp
    (stageCast E q k n s hn hs).bijective

theorem stageLeg_natural {E F : Spectrum.{u}} (f : E ⟶ F)
    (q : ℤ) (k n s : ℕ) (hn : stableN0 q + k = n) (hs : stableS0 q + k = s)
    (a : HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    stableHomotopyGroupMap f q (stageLeg E q k n s hn hs (Additive.ofMul a)) =
      stageLeg F q k n s hn hs (Additive.ofMul (lev f n (s + 2) a)) := by
  change stableHomotopyGroupMap f q (colimit.ι (E.stableDiagram q) k
    (stageCast E q k n s hn hs (Additive.ofMul a))) =
    colimit.ι (F.stableDiagram q) k
      (stageCast F q k n s hn hs (Additive.ofMul (lev f n (s + 2) a)))
  rw [stageCast_natural]
  exact ConcreteCategory.congr_hom (ι_colimMap (stableDiagramMap f q) k)
    (stageCast E q k n s hn hs (Additive.ofMul a))

def tailLeg (E : Spectrum.{u}) (n m : ℕ) :
    Additive (HomotopyGroup (Fin (m + 2)) (|PtSSet.toSSet.obj (E.E (n + 2))|) (E.rb (n + 2))) →+
      E.stableHomotopyGroup (orderedDegree n m) :=
  stageLeg E (orderedDegree n m) (tailIndex n m) (n + 2) m
    (tail_level n m) (tail_offset n m)

theorem tailLeg_bijective {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum) (n m : ℕ) :
    Function.Bijective (tailLeg E n m) :=
  stageLeg_bijective hE _ _ _ _ _ _

theorem tailLeg_natural {E F : Spectrum.{u}} (f : E ⟶ F) (n m : ℕ)
    (a : HomotopyGroup (Fin (m + 2)) (|PtSSet.toSSet.obj (E.E (n + 2))|) (E.rb (n + 2))) :
    stableHomotopyGroupMap f (orderedDegree n m) (tailLeg E n m (Additive.ofMul a)) =
      tailLeg F n m (Additive.ofMul (lev f (n + 2) (m + 2) a)) :=
  stageLeg_natural f _ _ _ _ _ _ a

end
end StableAdams.LevelToStableHomotopyGroup
