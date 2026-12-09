module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the sequential stable homotopy groups

`π_q^{seq}` is a functor (`stableHomotopyGroupMap_id`, `stableHomotopyGroupMap_comp`), stable weak equivalences contain the
identities and are closed under composition and two-out-of-three, and every level weak
equivalence is a stable weak equivalence (`isStableWeakEquivalence_of_isLevelWeakEquivalence`).
-/

open CategoryTheory Limits Opposite Simplicial Topology
open scoped Topology.Homotopy unitInterval

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

section Based

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {N : Type*}

lemma basedHomotopyGroupMap_comp (g : C(Y, Z)) (f : C(X, Y)) {x : X} {y : Y} {z : Z}
    (hf : f x = y) (hg : g y = z) :
    basedHomotopyGroupMap (N := N) (g.comp f) (show g (f x) = z by rw [hf, hg]) =
      basedHomotopyGroupMap g hg ∘ basedHomotopyGroupMap f hf := by
  funext a
  induction a using Quotient.inductionOn with | h p => rfl

lemma basedHomotopyGroupMap_congr {f f' : C(X, Y)} (h : f = f') {x : X} {y : Y} (hf : f x = y)
    (hf' : f' x = y) : basedHomotopyGroupMap (N := N) f hf = basedHomotopyGroupMap f' hf' := by
  subst h
  rfl

lemma basedHomotopyGroupMap_eq_self (g : C(X, X)) (h : ∀ z, g z = z) {x : X} (hg : g x = x)
    (a : HomotopyGroup N X x) : basedHomotopyGroupMap g hg a = a := by
  induction a using Quotient.inductionOn with | h p => ?_
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  ext t
  exact h _

lemma basedHomotopyGroupMap_eq_comp (k : C(X, Z)) (g : C(Y, Z)) (f : C(X, Y))
    (H : ∀ z, k z = g (f z)) {x : X} {y : Y} {z : Z} (hk : k x = z) (hf : f x = y) (hg : g y = z)
    (a : HomotopyGroup N X x) :
    basedHomotopyGroupMap k hk a = basedHomotopyGroupMap g hg (basedHomotopyGroupMap f hf a) := by
  induction a using Quotient.inductionOn with | h p => ?_
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  ext t
  exact H _

lemma bijective_basedHomotopyGroupMap (g : C(X, Y)) {x : X} {y : Y} (hg : g x = y)
    (h : Function.Bijective (homotopyGroupMap N g x)) :
    Function.Bijective (basedHomotopyGroupMap (N := N) g hg) := by
  subst hg
  convert h using 1
  funext a
  induction a using Quotient.inductionOn with | h p => rfl

end Based

namespace Spectrum

open RealizationPiZero ProdSimplex PtSSet PtTop

variable {E E' E'' : Spectrum.{u}}

lemma levelHom_id (n s : ℕ) : levelHom (𝟙 E) n s = MonoidHom.id _ := by
  ext a
  exact basedHomotopyGroupMap_eq_self (realMap (𝟙 E) n).f
    (fun z => congrArg (fun φ : E.realPt n ⟶ E.realPt n => φ.f z) (realMap_id n)) _ a

lemma levelHom_comp (f : E ⟶ E') (g : E' ⟶ E'') (n s : ℕ) :
    levelHom (f ≫ g) n s = (levelHom g n s).comp (levelHom f n s) := by
  ext a
  exact basedHomotopyGroupMap_eq_comp (realMap (f ≫ g) n).f (realMap g n).f (realMap f n).f
    (fun z => congrArg (fun φ : E.realPt n ⟶ E''.realPt n => φ.f z) (realMap_comp f g n)) _
    (realMap f n).map_pt (realMap g n).map_pt a

lemma stableDiagramMap_id (q : ℤ) : stableDiagramMap (𝟙 E) q = 𝟙 _ := by
  ext k : 2
  apply AddCommGrpCat.hom_ext
  ext a
  exact DFunLike.congr_fun (levelHom_id (E := E) (stableN0 q + k) (stableS0 q + k)) (Additive.toMul a)

lemma stableDiagramMap_comp (f : E ⟶ E') (g : E' ⟶ E'') (q : ℤ) :
    stableDiagramMap (f ≫ g) q = stableDiagramMap f q ≫ stableDiagramMap g q := by
  ext k : 2
  apply AddCommGrpCat.hom_ext
  ext a
  exact DFunLike.congr_fun (levelHom_comp f g (stableN0 q + k) (stableS0 q + k)) (Additive.toMul a)

lemma stableHomotopyGroupMap_id (q : ℤ) : stableHomotopyGroupMap (𝟙 E) q = 𝟙 _ := by
  change colimMap (stableDiagramMap (𝟙 E) q) = 𝟙 (colimit (E.stableDiagram q))
  rw [stableDiagramMap_id]
  exact (colim : (ℕ ⥤ AddCommGrpCat.{u}) ⥤ _).map_id _

lemma stableHomotopyGroupMap_comp (f : E ⟶ E') (g : E' ⟶ E'') (q : ℤ) :
    stableHomotopyGroupMap (f ≫ g) q = stableHomotopyGroupMap f q ≫ stableHomotopyGroupMap g q := by
  change colimMap (stableDiagramMap (f ≫ g) q) =
    colimMap (stableDiagramMap f q) ≫ colimMap (stableDiagramMap g q)
  rw [stableDiagramMap_comp]
  exact (colim : (ℕ ⥤ AddCommGrpCat.{u}) ⥤ _).map_comp _ _

/-- `π_q^{seq}` as a functor. -/
noncomputable def stableFunctor (q : ℤ) : Spectrum.{u} ⥤ AddCommGrpCat.{u} where
  obj E := E.stableHomotopyGroup q
  map f := stableHomotopyGroupMap f q
  map_id _ := stableHomotopyGroupMap_id q
  map_comp f g := stableHomotopyGroupMap_comp f g q

lemma isStableWeakEquivalence_id (E : Spectrum.{u}) : IsStableWeakEquivalence (𝟙 E) :=
  fun q => by rw [stableHomotopyGroupMap_id]; infer_instance

lemma IsStableWeakEquivalence.comp {f : E ⟶ E'} {g : E' ⟶ E''} (hf : IsStableWeakEquivalence f)
    (hg : IsStableWeakEquivalence g) : IsStableWeakEquivalence (f ≫ g) := fun q => by
  have := hf q
  have := hg q
  rw [stableHomotopyGroupMap_comp]
  infer_instance

lemma IsStableWeakEquivalence.of_comp_left {f : E ⟶ E'} {g : E' ⟶ E''}
    (hg : IsStableWeakEquivalence g) (hfg : IsStableWeakEquivalence (f ≫ g)) :
    IsStableWeakEquivalence f := fun q => by
  have := hg q
  have := hfg q
  rw [stableHomotopyGroupMap_comp] at this
  exact IsIso.of_isIso_comp_right _ (stableHomotopyGroupMap g q)

lemma IsStableWeakEquivalence.of_comp_right {f : E ⟶ E'} {g : E' ⟶ E''}
    (hf : IsStableWeakEquivalence f) (hfg : IsStableWeakEquivalence (f ≫ g)) :
    IsStableWeakEquivalence g := fun q => by
  have := hf q
  have := hfg q
  rw [stableHomotopyGroupMap_comp] at this
  exact IsIso.of_isIso_comp_left (stableHomotopyGroupMap f q) _

/-- **Level weak equivalences are stable weak equivalences.** -/
theorem isStableWeakEquivalence_of_isLevelWeakEquivalence {f : E ⟶ E'}
    (hf : IsLevelWeakEquivalence f) : IsStableWeakEquivalence f := by
  intro q
  have hk : ∀ k, IsIso ((stableDiagramMap f q).app k) := by
    intro k
    rw [ConcreteCategory.isIso_iff_bijective]
    have hb := bijective_basedHomotopyGroupMap (N := Fin (stableS0 q + k + 2))
      (realMap f (stableN0 q + k)).f (realMap f (stableN0 q + k)).map_pt
      ((hf (stableN0 q + k)).2 _ _)
    exact (Additive.ofMul.bijective.comp hb).comp Additive.toMul.bijective
  have : IsIso (stableDiagramMap f q) := NatIso.isIso_of_isIso_app _
  exact (inferInstance : IsIso (colimMap (stableDiagramMap f q)))

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
