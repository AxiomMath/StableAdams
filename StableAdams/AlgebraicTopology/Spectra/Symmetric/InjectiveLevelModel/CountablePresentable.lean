module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.CountableSequence
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Presentability of functors and modules; countable spectra

* `functor_isCardinalPresentable`: for a small category `C` with fewer than `κ` arrows and a
  category `V` with colimits of the relevant shapes, a functor `G : C ⥤ V` all of whose values are
  `κ`-presentable is `κ`-presentable.
* `mod_isCardinalPresentable`: a module `M` over a monoid `A` such that `M.X` and `A ⊗ M.X` are
  `κ`-presentable, and the forgetful functor preserves `κ`-filtered colimits, is `κ`-presentable.

Then: every countable symmetric spectrum (countably many simplices across all degrees and levels)
is `μ`-presentable for every regular `μ > ℵ₀`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Opposite Simplicial Cardinal

namespace StableAdams.SectionedFibrationClassification.SymSp

section functor

variable {C : Type w} [SmallCategory C] {V : Type u} [Category.{w} V] (κ : Cardinal.{w})
  [Fact κ.IsRegular] [HasColimitsOfSize.{w, w} V]

/-- A functor with `κ`-presentable values on a category with `< κ` arrows is `κ`-presentable. -/
theorem functor_isCardinalPresentable (hC : HasCardinalLT (Arrow C) κ) (G : C ⥤ V)
    [∀ x, IsCardinalPresentable (G.obj x) κ] : IsCardinalPresentable G κ := by
  have hO : HasCardinalLT C κ := hC.of_injective (fun x => Arrow.mk (𝟙 x))
    (fun x y h => congrArg (fun f : Arrow C => f.left) h)
  refine IsCardinalPresentable.mk fun J _ _ F c hc => ?_
  have := isFiltered_of_isCardinalFiltered J κ
  have hx : ∀ x : C, IsColimit (((evaluation C V).obj x).mapCocone c) :=
    fun x => isColimitOfPreserves _ hc
  refine ⟨fun g => ?_, fun j f₁ f₂ hf => ?_⟩
  · have h1 : ∀ x : C, ∃ (j : J) (f : G.obj x ⟶ (F.obj j).obj x), f ≫ (c.ι.app j).app x = g.app x :=
      fun x => IsCardinalPresentable.exists_hom_of_isColimit κ (hx x) (g.app x)
    choose j f hf using h1
    let j₀ := IsCardinalFiltered.max j hO
    let a : ∀ x, j x ⟶ j₀ := IsCardinalFiltered.toMax j hO
    let f' : ∀ x, G.obj x ⟶ (F.obj j₀).obj x := fun x => f x ≫ (F.map (a x)).app x
    have hf' : ∀ x, f' x ≫ (c.ι.app j₀).app x = g.app x := fun x => by
      simp only [f', Category.assoc, ← NatTrans.comp_app, c.w]
      exact hf x
    have h2 : ∀ φ : Arrow C, ∃ (j' : J) (u : j₀ ⟶ j'),
        (G.map φ.hom ≫ f' φ.right) ≫ (F.map u).app φ.right =
          (f' φ.left ≫ (F.obj j₀).map φ.hom) ≫ (F.map u).app φ.right := by
      intro φ
      refine IsCardinalPresentable.exists_eq_of_isColimit' κ (hx φ.right) _ _ ?_
      change (G.map φ.hom ≫ f' φ.right) ≫ (c.ι.app j₀).app φ.right =
        (f' φ.left ≫ (F.obj j₀).map φ.hom) ≫ (c.ι.app j₀).app φ.right
      rw [Category.assoc, hf', Category.assoc]
      erw [(c.ι.app j₀).naturality φ.hom]
      rw [← Category.assoc, hf', g.naturality]
      rfl
    choose j' u hu using h2
    obtain ⟨m, b, b₀, hb⟩ := IsCardinalFiltered.wideSpan u hC
    refine ⟨m, { app x := f' x ≫ (F.map b₀).app x, naturality x y φ := ?_ }, ?_⟩
    · have e := hu (Arrow.mk φ)
      have e2 : (G.map φ ≫ f' y) ≫ (F.map b₀).app y =
          (f' x ≫ (F.obj j₀).map φ) ≫ (F.map b₀).app y := by
        rw [← hb (Arrow.mk φ), F.map_comp, NatTrans.comp_app, ← Category.assoc,
          ← Category.assoc (f' x ≫ _)]
        exact congrArg (· ≫ (F.map (b (Arrow.mk φ))).app y) e
      rw [← Category.assoc, e2, Category.assoc, NatTrans.naturality, ← Category.assoc]
    · ext x
      change (f' x ≫ (F.map b₀).app x) ≫ (c.ι.app m).app x = g.app x
      rw [Category.assoc, ← NatTrans.comp_app, c.w]
      exact hf' x
  · have h1 : ∀ x : C, ∃ (j' : J) (u : j ⟶ j'),
        f₁.app x ≫ (F.map u).app x = f₂.app x ≫ (F.map u).app x := fun x =>
      IsCardinalPresentable.exists_eq_of_isColimit' κ (hx x) _ _
        (by simpa using congr_app hf x)
    choose j' u hu using h1
    obtain ⟨m, b, b₀, hb⟩ := IsCardinalFiltered.wideSpan u hO
    refine ⟨m, b₀, ?_⟩
    ext x
    simp only [NatTrans.comp_app, ← hb x, F.map_comp, ← Category.assoc, hu x]

end functor

section module

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]
  (κ : Cardinal.{v}) [Fact κ.IsRegular]

/-- A module is `κ`-presentable when its underlying object and the source of its action are, and
the forgetful functor preserves `κ`-filtered colimits. -/
theorem mod_isCardinalPresentable
    (hforget : ∀ (J : Type v) [SmallCategory J] [IsCardinalFiltered J κ],
      PreservesColimitsOfShape J (Mod.forget (D := C) A))
    (M : Mod C A) [IsCardinalPresentable M.X κ] [IsCardinalPresentable (A ⊗ M.X) κ] :
    IsCardinalPresentable M κ := by
  refine IsCardinalPresentable.mk fun J _ _ F c hc => ?_
  have := hforget J
  have hc' := isColimitOfPreserves (Mod.forget A) hc
  refine ⟨fun g => ?_, fun j f₁ f₂ hf => ?_⟩
  · obtain ⟨j, f0, hf0⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc' g.hom
    obtain ⟨f, rfl⟩ : ∃ f : M.X ⟶ (F.obj j).X, f = f0 := ⟨_, rfl⟩
    have hf : f ≫ (c.ι.app j).hom = g.hom := hf0
    have e : (ModLim.sm A M.X ≫ f) ≫ (c.ι.app j).hom =
        (A ◁ f ≫ ModLim.sm A (F.obj j).X) ≫ (c.ι.app j).hom := by
      have hι : ModLim.sm A (F.obj j).X ≫ (c.ι.app j).hom =
          A ◁ (c.ι.app j).hom ≫ ModLim.sm A c.pt.X := ModLim.hom_sm A (c.ι.app j)
      rw [Category.assoc, hf, ModLim.hom_sm A g, Category.assoc, hι,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hf]
    obtain ⟨j', u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc' _ _ e
    have hu' : (ModLim.sm A M.X ≫ f) ≫ (F.map u).hom =
        (A ◁ f ≫ ModLim.sm A (F.obj j).X) ≫ (F.map u).hom := hu
    refine ⟨j', ModLim.homMk A (f ≫ (F.map u).hom) ?_, ?_⟩
    · rw [← Category.assoc, hu', Category.assoc, ModLim.hom_sm A (F.map u),
        ← MonoidalCategory.whiskerLeft_comp_assoc]
    · apply Mod.hom_ext
      change (f ≫ (F.map u).hom) ≫ (c.ι.app j').hom = g.hom
      rw [Category.assoc, ← Mod.comp_hom', c.w u]
      exact hf
  · have e : f₁.hom ≫ (c.ι.app j).hom = f₂.hom ≫ (c.ι.app j).hom := by
      rw [← Mod.comp_hom', ← Mod.comp_hom', hf]
    obtain ⟨j', u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc' f₁.hom f₂.hom e
    exact ⟨j', u, Mod.hom_ext _ _ hu⟩

end module

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- A countable spectrum: countably many simplices across all degrees and levels. -/
def IsCountableSpectrum (E : SymmetricSpectrum) : Prop :=
  Countable (Σ (m : ℕ) (d : ℕ), (E.X.functor.obj (FiniteBijection.mk m)).right _⦋d⦌)

theorem IsCountableSpectrum.seqCount {E : SymmetricSpectrum} (h : IsCountableSpectrum E) :
    SeqCount E.X := by
  have : Countable (Σ (m : ℕ) (d : ℕ), (E.X.functor.obj (FiniteBijection.mk m)).right _⦋d⦌) := h
  intro b n
  obtain ⟨d⟩ := n
  induction d using SimplexCategory.rec with
  | _ d =>
    exact Function.Injective.countable (f := fun x : (E.X.functor.obj b).right _⦋d⦌ =>
      (⟨b.len, d, x⟩ : Σ (m : ℕ) (d : ℕ), (E.X.functor.obj (FiniteBijection.mk m)).right _⦋d⦌))
      fun x y hxy => by simpa using hxy

variable (μ : Cardinal.{0}) [Fact μ.IsRegular] (hμ : ℵ₀ < μ)

include hμ in
theorem seqCount_isCardinalPresentable {X : SymmetricSequence.{0}} (hX : SeqCount X) :
    IsCardinalPresentable X μ := by
  have : ∀ b, IsCardinalPresentable (X.functor.obj b) μ :=
    fun b => pcount_isCardinalPresentable μ hμ _ (hX b)
  have hC : HasCardinalLT (Arrow FiniteBijection) μ := by
    have : Countable (Arrow FiniteBijection) :=
      Function.Injective.countable (f := fun φ : Arrow FiniteBijection =>
        (⟨φ.left, φ.right, φ.hom⟩ : Σ (a : FiniteBijection) (b : FiniteBijection), a ⟶ b))
        fun φ ψ h => by
          obtain ⟨a, b, f⟩ := φ
          obtain ⟨a', b', f'⟩ := ψ
          simp only [Sigma.mk.injEq] at h
          obtain ⟨rfl, h⟩ := h
          obtain ⟨rfl, h⟩ := (Sigma.mk.inj_iff.1 (eq_of_heq h))
          cases eq_of_heq h
          rfl
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact lt_of_le_of_lt Cardinal.mk_le_aleph0 hμ
  have := functor_isCardinalPresentable μ hC X.functor
  exact (isCardinalPresentable_iff_of_isEquivalence X μ
    (DayFunctor.equiv FiniteBijection PointedSSet.{0}).functor).1 this

include hμ in
/-- **Countable spectra are `μ`-presentable for every regular `μ > ℵ₀`.** -/
theorem countableSpectrum_isCardinalPresentable (E : SymmetricSpectrum)
    (hE : IsCountableSpectrum E) : IsCardinalPresentable E μ := by
  have : IsCardinalPresentable E.X μ := seqCount_isCardinalPresentable μ hμ hE.seqCount
  have : IsCardinalPresentable (SymmetricSequence.sphere ⊗ E.X) μ :=
    seqCount_isCardinalPresentable μ hμ (sphere_seqCount.tensor hE.seqCount)
  exact mod_isCardinalPresentable SymmetricSequence.sphere μ (fun J _ _ =>
    preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape _) E

end StableAdams.SectionedFibrationClassification.SymSp
