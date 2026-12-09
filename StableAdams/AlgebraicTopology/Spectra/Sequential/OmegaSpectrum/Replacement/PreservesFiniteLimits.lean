module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesPullback
import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Q` preserves finite limits

`Q` sends the terminal (zero) spectrum to a terminal spectrum (`isTerminal_qZero`: the realization
of a degreewise-singleton simplicial set is a point, loops and singular complexes of a point are
points, and so are sequential colimits of points), and pullbacks to pullbacks
(`Spectrum.isPullback_qMapHom`). Hence `qFunctor` preserves all finite limits: the canonical
comparison `Q (lim D) → lim (Q D)` is an isomorphism of spectra for every finite diagram `D`,
including the empty diagram.
-/

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

open PtSSet PtTop RealizationPiZero CellForm CompactFactor

/-! ### Points -/

lemma subsingleton_real (X : PtSSet.{u}) (hX : ∀ K, Subsingleton (X.obj K)) :
    Subsingleton |toSSet.obj X| := by
  have key : ∀ z : |toSSet.obj X|, z = simplex (K := toSSet.obj X) (X.obj (op ⦋0⦌)).point default := by
    intro z
    obtain ⟨k, y, w, hw, rfl⟩ := exists_canon_point z
    cases k with
    | zero =>
      have hy : y.1 = (X.obj (op ⦋0⦌)).point := Subsingleton.elim (h := hX _) _ _
      rw [hy, show w = default from Subsingleton.elim _ _]
    | succ k =>
      exfalso
      have hy : y.1 = (toSSet.obj X).σ 0 ((toSSet.obj X).δ 0 y.1) := Subsingleton.elim (h := hX _) _ _
      have := y.2
      rw [hy] at this
      exact this (SSet.σ_mem_degenerate _ _ _)
  exact ⟨fun a b => (key a).trans (key b).symm⟩

lemma subsingleton_loop (Y : PtTop.{u}) [Subsingleton Y.X] : Subsingleton (loop Y).X :=
  ⟨fun _ _ => Path.ext (funext fun _ => Subsingleton.elim _ _)⟩

lemma subsingleton_iterLoop (i : ℕ) : ∀ (Y : PtTop.{u}) [Subsingleton Y.X],
    Subsingleton ((iterLoopFunctor i).obj Y).X := by
  induction i with
  | zero => intro Y _; exact inferInstanceAs (Subsingleton Y.X)
  | succ i ih =>
    intro Y _
    have := subsingleton_loop Y
    exact ih (loop Y)

lemma subsingleton_sing (Y : PtTop.{u}) [Subsingleton Y.X] (K : SimplexCategoryᵒᵖ) :
    Subsingleton ((sing Y).obj K) :=
  ⟨fun _ _ => (Y.X.toSSetObjEquiv K).injective (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

lemma subsingleton_colimit (F : ℕ ⥤ PtSSet.{u}) (h : ∀ i K, Subsingleton ((F.obj i).obj K))
    (K : SimplexCategoryᵒᵖ) : Subsingleton ((colimit F).obj K) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨i, a', rfl⟩ := cι_surj K F a
  obtain ⟨j, b', rfl⟩ := cι_surj K F b
  rw [← cι_tr K F (le_max_left i j) a', ← cι_tr K F (le_max_right i j) b',
    Subsingleton.elim (h := h _ K) (tr K F (le_max_left i j) a') (tr K F (le_max_right i j) b')]

namespace Spectrum

/-- A spectrum whose levels are degreewise singletons is terminal. -/
noncomputable def isTerminalOfSubsingleton (E : Spectrum.{u}) (h : ∀ n K, Subsingleton ((E.E n).obj K)) :
    IsTerminal E :=
  IsTerminal.ofIso isTerminalZero
    { hom := fromZero E
      inv := toZero E
      hom_inv_id := toZero_ext _ |>.trans (toZero_ext _).symm
      inv_hom_id := hom_ext fun n => NatTrans.ext <| funext fun K =>
        Pointed.Hom.ext <| funext fun _ => Subsingleton.elim (h := h n K) _ _ }

/-- **`Q` of the zero spectrum is terminal.** -/
noncomputable def isTerminal_qZero : IsTerminal (qSpectrum zero.{u}) := by
  refine isTerminalOfSubsingleton _ fun n K => ?_
  refine subsingleton_colimit _ (fun i K => ?_) K
  have : Subsingleton (zero.{u}.realPt (n + i)).X :=
    subsingleton_real _ fun K => inferInstanceAs (Subsingleton (pt.{u}.obj K))
  have := subsingleton_iterLoop i (zero.{u}.realPt (n + i))
  exact subsingleton_sing _ K

instance qFunctor_preservesTerminal : PreservesLimit (Functor.empty.{0} Spectrum.{u}) qFunctor :=
  preservesLimit_of_preserves_limit_cone isTerminalZero
    ((isLimitMapConeEmptyConeEquiv qFunctor _).symm isTerminal_qZero)

instance qFunctor_preservesPullback {X Y Z : Spectrum.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    PreservesLimit (cospan f g) qFunctor :=
  preservesLimit_of_preserves_limit_cone (pullbackIsPullback f g)
    ((isLimitMapConePullbackConeEquiv qFunctor pullback.condition).symm
      (isPullback_qMapHom (IsPullback.of_hasPullback f g)).isLimit)

instance qFunctor_preservesPullbacks : PreservesLimitsOfShape WalkingCospan qFunctor.{u} :=
  ⟨fun {K} => preservesLimit_of_iso_diagram qFunctor (diagramIsoCospan K).symm⟩

instance : PreservesLimitsOfShape (Discrete.{0} PEmpty) qFunctor.{u} :=
  preservesLimitsOfShape_pempty_of_preservesTerminal qFunctor

/-- **`Q` preserves finite limits.** -/
instance qFunctor_preservesFiniteLimits : PreservesFiniteLimits qFunctor.{u} :=
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks qFunctor

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
