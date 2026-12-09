module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-!
# Duality over a field, and homology equivalences

For a field `k`, the dual `Hom_k(-, k)` (`dualFunctor`) is an exact functor on `k`-vector spaces
which reflects isomorphisms (`dualFunctor_preservesHomology`, `dualFunctor_reflectsIsomorphisms`);
exactness holds because every short exact sequence of `k`-vector spaces splits
(`splittingOfField`).

`IsHomologyEquiv R f`: the continuous map `f` induces isomorphisms on the singular homology
`H_n(-; R)` of the baseline model `TopCat.toSSet` for every `n`.
-/

open CategoryTheory Limits Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare.CubeAttachment

section Duality

variable (k : Type u) [Field k]

/-- The dual functor `Hom_k(-, k)` on `k`-vector spaces. -/
noncomputable abbrev dualFunctor : (ModuleCat.{u} k)ᵒᵖ ⥤ ModuleCat.{u} k :=
  (linearYoneda k (ModuleCat.{u} k)).obj (ModuleCat.of k k)

/-- Every short exact sequence of `k`-vector spaces splits. -/
noncomputable def splittingOfField (S : ShortComplex (ModuleCat.{u} k)) (hS : S.ShortExact) :
    S.Splitting := by
  have hinj : Function.Injective S.f :=
    (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
  have ex := LinearMap.exists_leftInverse_of_injective S.f.hom (LinearMap.ker_eq_bot.2 hinj)
  let r : S.X₂ ⟶ S.X₁ := ModuleCat.ofHom ex.choose
  have hr : S.f ≫ r = 𝟙 _ := by
    ext x
    exact LinearMap.congr_fun ex.choose_spec x
  exact ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g

instance dualFunctor_additive : (dualFunctor k).Additive := inferInstance

/-- The dual functor is exact. -/
instance dualFunctor_preservesHomology : (dualFunctor k).PreservesHomology := by
  apply ((Functor.exact_tfae (dualFunctor k)).out 1 3).1
  intro S hS
  have hS' : S.unop.ShortExact := hS.unop
  have s := splittingOfField k S.unop hS'
  have s' : S.Splitting := s.op
  exact (s'.map (dualFunctor k)).shortExact

/-- The dual functor reflects isomorphisms. -/
instance dualFunctor_reflectsIsomorphisms : (dualFunctor k).ReflectsIsomorphisms := by
  refine ⟨fun {X Y} f hf => ?_⟩
  have hb : Function.Bijective ((dualFunctor k).map f) :=
    (ConcreteCategory.isIso_iff_bijective _).1 hf
  let eX : Module.Dual k X.unop ≃ (X.unop ⟶ ModuleCat.of k k) :=
    ⟨ModuleCat.ofHom, ModuleCat.Hom.hom, fun _ => rfl, fun _ => rfl⟩
  let eY : Module.Dual k Y.unop ≃ (Y.unop ⟶ ModuleCat.of k k) :=
    ⟨ModuleCat.ofHom, ModuleCat.Hom.hom, fun _ => rfl, fun _ => rfl⟩
  have hfun : ⇑((dualFunctor k).map f) = eY ∘ f.unop.hom.dualMap ∘ eX.symm := by
    funext φ
    rfl
  rw [hfun] at hb
  have hd : Function.Bijective f.unop.hom.dualMap := by
    convert (eY.symm.bijective.comp hb).comp eX.bijective using 1
    funext φ
    rfl
  suffices h : IsIso f.unop from (isIso_unop_iff f).1 h
  rw [ConcreteCategory.isIso_iff_bijective]
  exact LinearMap.dualMap_bijective_iff.1 hd

variable {K L : ChainComplex (ModuleCat.{u} k) ℕ} (φ : K ⟶ L) (n : ℕ)

end Duality

/-! ### Homology equivalences of spaces -/

section Spaces

variable (k : Type u) [Field k]

/-- **Homology equivalence** with coefficients `R` (an object of an abelian category with
coproducts): isomorphisms on singular homology `H_n(-; R)` for every `n`. -/
def IsHomologyEquiv {C : Type*} [Category C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  ∀ n : ℕ, IsIso (SSet.homologyMap (TopCat.toSSet.map f) R n)

end Spaces

end StableAdams.ArithmeticFractureSquare.CubeAttachment
