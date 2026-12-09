module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.PathFactorization
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.PathFactorizationProperties
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A trivial path factorization gives a `J`-inverse

If `p : P_f → Y` is a trivial Kan fibration, a section `s` (lift of `∅ ↪ Y`) gives `g = r s : Y → X`, and
the `J`-homotopies `L : s p ≃ 1` over `Y` and `K : i r ≃ 1` over `X` (lifts of
`P_f × {0,1} ↪ P_f × J`) give `A = p K (s × 1) : g f ≃ 1_Y` and `B = r L (i × 1) : f g ≃ 1_X`
(diagrammatic composition), with `f = i p` the original map.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace PfProps

open SSet FunComplex QCat StableAdams.GammaSpaceHomotopyTheory KQ

/-- **Lifting a `J`-homotopy**: maps `a, b : Z → P` with `a q = b q` are `J`-homotopic over `B` when
`q` lifts against monomorphisms. -/
theorem jHomotopy_lift {Z P B : SSet.{u}} (q : P ⟶ B) (hq : (monomorphisms SSet.{u}).rlp q) (a b : Z ⟶ P)
    (hab : a ≫ q = b ≫ q) : ∃ H : JHomotopy a b, H.H ≫ q = fst _ _ ≫ a ≫ q := by
  have w₁ : StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdryDesc a b ≫ q = (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdry Z).ι ≫ fst _ _ ≫ a ≫ q := by
    ext U z
    change q.app U ((StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdryDesc a b).app U z) = q.app U (a.app U z.1.1)
    rw [StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdryDesc_app]
    split_ifs
    · rfl
    · exact (congrArg (fun F => F.app U z.1.1) hab).symm
  have : HasLiftingProperty (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdry Z).ι q := hq _ (monomorphisms.infer_property _)
  let sq₁ : CommSq (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdryDesc a b) (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdry Z).ι q (fst _ _ ≫ a ≫ q) := ⟨w₁⟩
  obtain ⟨e₀, e₁⟩ := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.cylBdryDesc_ι _ _ sq₁.lift sq₁.fac_left
  have := mono_whiskerLeft Z Core.ΔJ.{u}
  have : HasLiftingProperty (Z ◁ Core.ΔJ.{u}) q := hq _ (monomorphisms.infer_property _)
  let sq₂ : CommSq sq₁.lift (Z ◁ Core.ΔJ.{u}) q (fst _ _ ≫ a ≫ q) :=
    ⟨by rw [sq₁.fac_right, whiskerLeft_fst_assoc]⟩
  have hv : ∀ i : Fin 2, lift (𝟙 Z) (SSet.const (jVertex i)) =
      lift (𝟙 Z) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm i : (Δ[1] : SSet.{u}) _⦋0⦌)) ≫
        (Z ◁ Core.ΔJ.{u}) := by
    intro i
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [lift_snd, Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd, ΔJ_vertex]
  refine ⟨⟨sq₂.lift, ?_, ?_⟩, sq₂.fac_right⟩
  · rw [hv 0, Category.assoc, sq₂.fac_left]; exact e₀
  · rw [hv 1, Category.assoc, sq₂.fac_left]; exact e₁

lemma lift_const_whisker {Z Z' : SSet.{u}} (s : Z ⟶ Z') (j : J.{u} _⦋0⦌) :
    lift (𝟙 Z) (SSet.const j) ≫ (s ▷ J.{u}) = s ≫ lift (𝟙 Z') (SSet.const j) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp, Category.assoc, lift_fst,
      Category.comp_id]
  · rw [Category.assoc, whiskerRight_snd, lift_snd, Category.assoc, lift_snd, comp_const]

/-- **A trivial path factorization gives an actual `J`-inverse.** -/
theorem trivial_path_factorization_j_inverse {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (hp : SSet.modelCategoryQuillen.J.rlp (pp f) ∧ SSetW.IsWeakEquivalence (pp f)) :
    ∃ g : Y ⟶ X, Nonempty (JHomotopy (g ≫ f) (𝟙 Y)) ∧ Nonempty (JHomotopy (f ≫ g) (𝟙 X)) ∧
      pi f ≫ pp f = f := by
  have hpm : (monomorphisms SSet.{u}).rlp (pp f) := rlp_mono_of_trivialFibration _ hp.1 hp.2
  -- a section
  have : HasLiftingProperty (⊥ : Y.Subcomplex).ι (pp f) := hpm _ (monomorphisms.infer_property _)
  let sq : CommSq (Subcomplex.isInitialBot.to (Pf f)) (⊥ : Y.Subcomplex).ι (pp f) (𝟙 Y) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let s := sq.lift
  have hs : s ≫ pp f = 𝟙 Y := sq.fac_right
  obtain ⟨hri, hpi, -, -⟩ := identities f
  -- the two `J`-homotopies
  obtain ⟨L, -⟩ := jHomotopy_lift (pp f) hpm (pp f ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  obtain ⟨K, -⟩ := jHomotopy_ir f
  refine ⟨s ≫ pr f, ⟨⟨(s ▷ J.{u}) ≫ K.H ≫ pp f, ?_, ?_⟩⟩, ⟨⟨(pi f ▷ J.{u}) ≫ L.H ≫ pr f, ?_, ?_⟩⟩, hpi⟩
  · rw [← Category.assoc, lift_const_whisker, Category.assoc, ← Category.assoc _ K.H, K.h₀, Category.assoc,
      Category.assoc, hpi]
  · rw [← Category.assoc, lift_const_whisker, Category.assoc, ← Category.assoc _ K.H, K.h₁, Category.id_comp, hs]
  · rw [← Category.assoc, lift_const_whisker, Category.assoc, ← Category.assoc _ L.H, L.h₀, Category.assoc,
      ← Category.assoc (pi f), hpi]
  · rw [← Category.assoc, lift_const_whisker, Category.assoc, ← Category.assoc _ L.H, L.h₁, Category.id_comp, hri]

end PfProps

end StableAdams.SectionedFibrationClassification
