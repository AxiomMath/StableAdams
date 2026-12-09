module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.PushoutExcision
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The quotient comparison of pairs is a relative homology isomorphism

* `isIso_homologyMap_τ₂_succ`, `mono_homologyMap_τ₂` (generic): for a map of short exact sequences
  of `ℕ`-graded chain complexes inducing homology isomorphisms on the outer terms, the middle term
  induces an isomorphism on homology in every positive degree and a monomorphism in every degree
  (four lemmas on the long exact sequences, Mathlib `HomologySequence.composableArrows₅`);
* `isIso_ptToInfty`: the vertex `Δ[0] ⟶ Sing {∞}` is an isomorphism of simplicial sets, hence a
  homology isomorphism (`isIso_homologyMap_qfRel_left`);
* **`isIso_homologyMap_qfRel_rel`**: for a block with a positive-rank index, the quotient comparison
  of pairs `qfRel : (QF, Δ[0]) ⟶ (Sing Y, Sing {∞})` induces isomorphisms on the homology of the
  chain complexes of the pairs in every degree, with any coefficients in an abelian category with
  coproducts.
-/

open CategoryTheory Limits Opposite Topology OnePoint Simplicial StableAdams.ConnectiveComplexKTheory ComposableArrows

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

universe v u

section Generic

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S₁ S₂ : ShortComplex (ChainComplex C ℕ)} (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)

include hS₁ hS₂

open HomologicalComplex HomologicalComplex.HomologySequence in
/-- The middle term is mono on homology in every degree. -/
theorem mono_homologyMap_τ₂ (j : ℕ) (h₁ : ∀ k, IsIso (homologyMap φ.τ₁ k)) (h₃ : ∀ k, IsIso (homologyMap φ.τ₃ k)) :
    Mono (homologyMap φ.τ₂ j) := by
  have hij : (ComplexShape.down ℕ).Rel (j + 1) j := by simp
  apply Abelian.mono_of_epi_of_mono_of_mono
    ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ (j + 1) j hij))
  · exact (composableArrows₅_exact hS₁ (j + 1) j hij).δ₀.δ₀
  · exact (composableArrows₅_exact hS₂ (j + 1) j hij).δ₀.δ₀
  · have := h₃ (j + 1)
    change Epi (homologyMap φ.τ₃ (j + 1))
    infer_instance
  · have := h₁ j
    change Mono (homologyMap φ.τ₁ j)
    infer_instance
  · have := h₃ j
    change Mono (homologyMap φ.τ₃ j)
    infer_instance

open HomologicalComplex HomologicalComplex.HomologySequence in
/-- **The middle term is an isomorphism on homology in every positive degree.** -/
theorem isIso_homologyMap_τ₂_succ (j : ℕ) (h₁ : ∀ k, IsIso (homologyMap φ.τ₁ k))
    (h₃ : ∀ k, IsIso (homologyMap φ.τ₃ k)) : IsIso (homologyMap φ.τ₂ (j + 1)) := by
  have hm := mono_homologyMap_τ₂ φ hS₁ hS₂ (j + 1) h₁ h₃
  have hij : (ComplexShape.down ℕ).Rel (j + 1) j := by simp
  have he : Epi (homologyMap φ.τ₂ (j + 1)) := by
    apply Abelian.epi_of_epi_of_epi_of_mono
      ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ (j + 1) j hij))
    · exact (composableArrows₅_exact hS₁ (j + 1) j hij).δlast.δlast
    · exact (composableArrows₅_exact hS₂ (j + 1) j hij).δlast.δlast
    · have := h₁ (j + 1)
      change Epi (homologyMap φ.τ₁ (j + 1))
      infer_instance
    · have := h₃ (j + 1)
      change Epi (homologyMap φ.τ₃ (j + 1))
      infer_instance
    · have := h₁ j
      change Mono (homologyMap φ.τ₁ j)
      infer_instance
  exact isIso_of_mono_of_epi _

end Generic

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

instance subsingleton_singInfty (m : SimplexCategoryᵒᵖ) :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of ({∞} : Set (SmashY I A)))).obj m) := by
  refine ⟨fun a b => (TopCat.toSSetObjEquiv _ _).injective ?_⟩
  refine ContinuousMap.ext fun s => ?_
  exact Subtype.ext ((TopCat.toSSetObjEquiv _ _ a s).2.trans (TopCat.toSSetObjEquiv _ _ b s).2.symm)

/-- **The vertex `Δ[0] ⟶ Sing {∞}` is an isomorphism.** -/
instance isIso_ptToInfty : IsIso (ptToInfty I A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  constructor
  · intro a b _
    exact Subsingleton.elim a b
  · intro y
    obtain ⟨x⟩ : Nonempty (Δ[0].obj m) := ⟨SSet.stdSimplex.const 0 0 m⟩
    exact ⟨x, Subsingleton.elim _ _⟩

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem isIso_homologyMap_qfRel_left (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap (ptToInfty I A) R) k) := by
  change IsIso (HomologicalComplex.homologyMap (((SSet.chainComplexFunctor C).obj R).map (ptToInfty I A)) k)
  infer_instance

theorem isIso_homologyMap_qfRel_rel [Nonempty (PosIdx I A)] (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap (SSetPair.chainComplexMap (qfRel I A) R) k) :=
  isIso_homologyMap_qfRel I A R k

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
