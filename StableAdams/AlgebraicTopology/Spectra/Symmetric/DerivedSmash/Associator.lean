module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.NatTransDescent
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.WeakEquivalenceClass
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.UniversalProperty
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.FirstVariableSection
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.Uniqueness
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.FullyFaithfulBoundaryLift
public import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedCurry
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J`-homotopies of maps into functor quasicategories

* `jVertex_casesJ`: the vertices of `J` are `jVertex 0` and `jVertex 1`;
* `uncurry_jHom`: uncurrying respects `J`-homotopies;
* **`jHom_of_restrict_fun`**: maps `g, g' : K ⟶ Fun(L, E)` out of the localization `L = LL W` into
  a quasicategory `E` are determined up to `J`-homotopy by their restriction along `ℓ`
  (`g ≫ ℓ^* ≃ g' ≫ ℓ^*` implies `g ≃ g'`);
* `RA3`: the relative functors on triples, for a `CofW` class `W`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
 StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

section Strict

variable {K X E E' P R G : SSet.{u}}

/-- The vertices of `J`. -/
lemma jVertex_casesJ (x : J.{u} _⦋0⦌) : x = jVertex 0 ∨ x = jVertex 1 := by
  have e : x = CategoryTheory.nerveEquiv.symm (CategoryTheory.nerveEquiv x) :=
    (Equiv.symm_apply_apply _ _).symm
  rcases h : CategoryTheory.nerveEquiv x with ⟨⟨i⟩⟩
  rw [h] at e
  fin_cases i
  · exact Or.inl e
  · exact Or.inr e

/-- **Uncurrying respects `J`-homotopies.** -/
lemma uncurry_jHom {a b : X ⟶ Fun K E} (H : JHomotopy a b) :
    Nonempty (JHomotopy (uncurryM a) (uncurryM b)) := by
  have key : ∀ i : Fin 2, lift (𝟙 (K ⊗ X)) (SSet.const (jVertex i)) ≫ (α_ K X J.{u}).hom =
      K ◁ lift (𝟙 X) (SSet.const (jVertex i)) := fun i => by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  refine ⟨⟨(α_ K X J.{u}).hom ≫ uncurryM H.H, ?_, ?_⟩⟩
  · rw [← Category.assoc, key 0, ← uncurry_comp, H.h₀]
  · rw [← Category.assoc, key 1, ← uncurry_comp, H.h₁]

end Strict

section Reflect

variable {A : Type (max u v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]

/-- **Maps into `Fun(L, E)` are determined by their restriction along `ℓ`**, up to `J`-homotopy. -/
theorem jHom_of_restrict_fun {K E : SSet.{max u v}} [E.Quasicategory] (g g' : K ⟶ Fun (LL W) E)
    (h : Nonempty (JHomotopy (g ≫ JInv.pre E (ell W)) (g' ≫ JInv.pre E (ell W)))) :
    Nonempty (JHomotopy g g') := by
  obtain ⟨H⟩ := h
  let M := markedFun (nerve A) (markN W) E
  have hv : ∀ x : (Fun (LL W) E) _⦋0⦌,
      IsMarked (nerve A) (markN W) E ((JInv.pre E (ell W)).app _ x) := fun x => by
    have := ((resL W E).app _ x).2 0
    rwa [vertexAt_zero] at this
  have hpt : ∀ (i : Fin 2) (k : K _⦋0⦌), H.H.app _ ((k, jVertex i) : (K ⊗ J.{max u v}) _⦋0⦌) =
      (lift (𝟙 K) (SSet.const (jVertex i)) ≫ H.H).app _ k := fun i k => by
    change H.H.app _ (k, jVertex i) = H.H.app _ (k, (SSet.const (jVertex i) : K ⟶ J.{max u v}).app _ k)
    rw [FFB.const_app_zero]
  let Hm : K ⊗ J.{max u v} ⟶ (M : SSet.{max u v}) := Subcomplex.lift H.H (by
    rintro Z _ ⟨σ, rfl⟩
    refine (lift_cond_iff (nerve A) (markN W) E H.H).2 ?_ Z σ
    rintro ⟨k, j⟩
    rcases jVertex_casesJ j with rfl | rfl
    · rw [hpt 0, H.h₀]; exact hv _
    · rw [hpt 1, H.h₁]; exact hv _)
  have hι : Hm ≫ M.ι = H.H := rfl
  let H' : JHomotopy (g ≫ resL W E) (g' ≫ resL W E) :=
    { H := Hm
      h₀ := (cancel_mono M.ι).1 (by rw [Category.assoc, hι, H.h₀]; rfl)
      h₁ := (cancel_mono M.ι).1 (by rw [Category.assoc, hι, H.h₁]; rfl) }
  obtain ⟨⟨Hi⟩, -⟩ := Classical.choose_spec (StableAdams.GammaSpaceHomotopyTheory.HammockNerveUniversalProperty.hammockUP W E)
  let inn := Classical.choose (StableAdams.GammaSpaceHomotopyTheory.HammockNerveUniversalProperty.hammockUP W E)
  have e1 : Nonempty (JHomotopy (g ≫ resL W E ≫ inn) g) :=
    ⟨jCast (CTest.JHomotopy.pre Hi g) rfl (Category.comp_id _)⟩
  have e2 : Nonempty (JHomotopy (g' ≫ resL W E ≫ inn) g') :=
    ⟨jCast (CTest.JHomotopy.pre Hi g') rfl (Category.comp_id _)⟩
  have e3 : Nonempty (JHomotopy (g ≫ resL W E ≫ inn) (g' ≫ resL W E ≫ inn)) :=
    ⟨jCast (CTest.JHomotopy.post H' inn) (Category.assoc _ _ _) (Category.assoc _ _ _)⟩
  exact jHom_trans (jHom_trans (jHom_symm e1) e3) e2

end Reflect

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

/-! ### Relative functors on triples -/

/-- The relative functors on triples. -/
abbrev RA3 := RelAll (W3W W) W

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
