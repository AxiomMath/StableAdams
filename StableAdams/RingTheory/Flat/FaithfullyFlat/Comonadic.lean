module

public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

@[expose] public section

/-!
# Faithfully flat base change of commutative algebras is comonadic

For a faithfully flat ring map `f : A ⟶ A'` in `CommRingCat`,
the base-change functor `Under.pushout f : Under A ⥤ Under A'` (left adjoint to restriction `Under.map f`,
`Under.mapPushoutAdj`) preserves equalizers (flatness, `CommRingCat.Under.preservesFiniteLimits_of_flat`) and reflects
isomorphisms (faithful flatness), hence is comonadic by Beck's coreflexive comonadicity theorem: the comparison functor
from `Under A` to coalgebras of the base-change comonad is an equivalence (effective descent of algebras).
-/

universe u

open CategoryTheory Limits TensorProduct

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

variable {A A' : CommRingCat.{u}} (f : A ⟶ A')

/-- **Faithfully flat base change reflects isomorphisms.** -/
theorem pushout_reflectsIsomorphisms (hf : f.hom.FaithfullyFlat) : (Under.pushout f).ReflectsIsomorphisms := by
  let _ : Algebra A A' := f.hom.toAlgebra
  have : Module.FaithfullyFlat A A' := hf
  have e : Under.pushout f ≅ CommRingCat.tensorProd A A' := (CommRingCat.tensorProdIsoPushout A A').symm
  refine ⟨fun {X Y} φ hφ => ?_⟩
  have h1 : IsIso ((CommRingCat.tensorProd A A').map φ) := by
    have := (NatIso.isIso_map_iff e φ).1 hφ
    exact this
  have h2 : IsIso ((CommRingCat.tensorProd A A').map φ).right :=
    inferInstanceAs (IsIso ((Under.forget _).map ((CommRingCat.tensorProd A A').map φ)))
  have hb : Function.Bijective ((CommRingCat.tensorProd A A').map φ).right :=
    ConcreteCategory.bijective_of_isIso _
  have hb' : Function.Bijective (CommRingCat.toAlgHom φ).toLinearMap := by
    have : ((CommRingCat.tensorProd A A').map φ).right.hom.toFun =
        (LinearMap.lTensor A' (CommRingCat.toAlgHom φ).toLinearMap) := by
      ext x; rfl
    refine (Module.FaithfullyFlat.lTensor_bijective_iff_bijective A A'
      (CommRingCat.toAlgHom φ).toLinearMap).1 ?_
    rw [← this]; exact hb
  have : IsIso ((Under.forget A).map φ) := (ConcreteCategory.isIso_iff_bijective φ.right).2 hb'
  exact isIso_of_reflects_iso φ (Under.forget A)

/-- **Faithfully flat base change is comonadic.** -/
@[instance_reducible]
noncomputable def pushoutComonadic (hf : f.hom.FaithfullyFlat) : ComonadicLeftAdjoint (Under.pushout f) := by
  have := pushout_reflectsIsomorphisms f hf
  have : Comonad.PreservesLimitOfIsCoreflexivePair (Under.pushout f) := by
    have := CommRingCat.Under.preservesFiniteLimits_of_flat f hf.flat
    exact ⟨fun _ _ _ _ _ => inferInstance⟩
  exact Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms (Under.mapPushoutAdj f)

/-- **Effective descent of algebras**: the comparison functor to coalgebras is an equivalence. -/
theorem comparison_isEquivalence (hf : f.hom.FaithfullyFlat) :
    (Comonad.comparison (Under.mapPushoutAdj f)).IsEquivalence := by
  let _ := pushoutComonadic f hf
  exact (inferInstance : (Comonad.comparison (comonadicAdjunction (Under.pushout f))).IsEquivalence)

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
