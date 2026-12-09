module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.LevelFibrationLowDegrees
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.FiberExactSequence
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories.RankLocal (exact_injective_of_subsingleton exact_surjective_of_subsingleton)

noncomputable section
universe u

namespace StableAdams.EvenPicardSpectrum.Positive

lemma isLevelFibration_of_isPullback {P X Y D : Spectrum.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {a : X ⟶ D}
    {b : Y ⟶ D} (h : IsPullback fst snd a b) (ha : IsLevelFibration a) : IsLevelFibration snd := fun n => by
  have : PreservesLimitsOfSize.{0, 0} toSSet.{u} := plusAdj.rightAdjoint_preservesLimits
  exact MorphismProperty.of_isPullback (h.map (level n ⋙ toSSet)) (ha n)

lemma sub_of_isZero {X : Spectrum.{u}} {q : ℤ} (h : IsZero (X.stableHomotopyGroup q)) :
    Subsingleton (X.stableHomotopyGroup q) :=
  (AddCommGrpCat.isZero_iff_subsingleton).1 h

lemma exists_fibre {X D : Spectrum.{u}} (a : X ⟶ D) : ∃ (G : Spectrum.{u}) (i : G ⟶ X), IsPullback i (toZero G) a (fromZero D) := by
  have e : pullback.snd a (fromZero D) = Spectrum.toZero _ := isTerminalZero.hom_ext _ _
  exact ⟨_, _, e ▸ IsPullback.of_hasPullback a (fromZero D)⟩

section FibrePullback

variable {P X Y D : Spectrum.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {a : X ⟶ D} {b : Y ⟶ D}
  (hpb : IsPullback fst snd a b)

def fibSnd {G : Spectrum.{u}} {i : G ⟶ X} (hG : IsPullback i (toZero G) a (fromZero D)) : G ⟶ P :=
  hpb.lift i (toZero G ≫ fromZero Y) (by rw [hG.w, Category.assoc, isZero_zero.eq_of_src (fromZero Y ≫ b)])

lemma fibSnd_fst {G : Spectrum.{u}} {i : G ⟶ X} (hG : IsPullback i (toZero G) a (fromZero D)) :
    fibSnd hpb hG ≫ fst = i :=
  hpb.lift_fst _ _ _

theorem fibSnd_isPullback {G : Spectrum.{u}} {i : G ⟶ X} (hG : IsPullback i (toZero G) a (fromZero D)) :
    IsPullback (fibSnd hpb hG) (toZero G) snd (fromZero Y) := by
  refine IsPullback.of_right ?_ (hpb.lift_snd _ _ _) hpb
  rw [fibSnd_fst, isZero_zero.eq_of_src (fromZero Y ≫ b) (fromZero D)]
  exact hG

end FibrePullback

section Generic

variable {F E B : Spectrum.{u}} (p : E ⟶ B) (hp : IsLevelFibration p) (i : F ⟶ E)
  (hpb : IsPullback i (toZero F) p (fromZero B))

include hp hpb in
theorem fibIncl_bij (q : ℤ) (h0 : Subsingleton (B.stableHomotopyGroup q))
    (h1 : Subsingleton (B.stableHomotopyGroup (q + 1))) : Function.Bijective (stableHomotopyGroupMap i q) := by
  constructor
  · have ex3 := fib_exact₃ p hp i hpb (q + 1)
    have h : Function.Injective (stableHomotopyGroupMap i (q + 1 - 1)) :=
      exact_injective_of_subsingleton (g := (stableHomotopyGroupMap i (q + 1 - 1)).hom) ex3
        (fun y => by rw [Subsingleton.elim y 0, map_zero])
    rwa [add_sub_cancel_right] at h
  · exact exact_surjective_of_subsingleton (fib_exact₁ p hp i hpb q)

end Generic

section Pullback

variable {P X Y D : Spectrum.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {a : X ⟶ D} {b : Y ⟶ D}
  (hpb : IsPullback fst snd a b) (ha : IsLevelFibration a)
  (hD : ∀ q ≠ 0, Subsingleton (D.stableHomotopyGroup q)) (hY : ∀ q ≠ 0, Subsingleton (Y.stableHomotopyGroup q))

include hpb ha hD hY in
theorem pb_pos (q : ℤ) (hq : 1 ≤ q) : Function.Bijective (stableHomotopyGroupMap fst q) := by
  obtain ⟨G, i, hG⟩ := exists_fibre a
  have hj := fibSnd_isPullback hpb hG
  have hsnd := isLevelFibration_of_isPullback hpb ha
  have hi := fibIncl_bij a ha i hG q (hD q (by omega)) (hD (q + 1) (by omega))
  have hjb := fibIncl_bij snd hsnd _ hj q (hY q (by omega)) (hY (q + 1) (by omega))
  have hc : ⇑(stableHomotopyGroupMap fst q) ∘ ⇑(stableHomotopyGroupMap (fibSnd hpb hG) q) = ⇑(stableHomotopyGroupMap i q) := by
    funext x
    rw [Function.comp_apply, ← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, fibSnd_fst]
  rw [← hc] at hi
  exact (Function.Bijective.of_comp_iff _ hjb).1 hi

end Pullback


end StableAdams.EvenPicardSpectrum.Positive
