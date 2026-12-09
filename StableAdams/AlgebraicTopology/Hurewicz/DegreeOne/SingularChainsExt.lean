module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Simplicial

namespace StableAdams.McDuffSegalGroupCompletion

attribute [local instance 0] ULift.module ULift.smulLeft

theorem lifted_singularChains_addMonoidHom_ext {X : TopCat.{1}} {n : ℕ}
    {V : Type 1} [AddCommGroup V]
    {f g : ((singularChains (ULift.{1} ℤ)).obj X).X n →+ V}
    (h : ∀ s, f (simplexChain s 1) = g (simplexChain s 1)) : f = g := by
  let lin (φ : ((singularChains (ULift.{1} ℤ)).obj X).X n →+ V) :
      ((singularChains (ULift.{1} ℤ)).obj X).X n →ₗ[ULift.{1} ℤ] V :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' a c := by
        have hs := @Int.cast_smul_eq_zsmul (ULift.{1} ℤ)
          (((singularChains (ULift.{1} ℤ)).obj X).X n) _ _
          (((singularChains (ULift.{1} ℤ)).obj X).X n).isModule a.down c
        exact (congrArg φ hs).trans (map_zsmul φ a.down c) }
  exact AddMonoidHom.ext fun c => LinearMap.congr_fun
    (singularChains_linearMap_ext (L := lin f) (L' := lin g) h) c

end StableAdams.McDuffSegalGroupCompletion
