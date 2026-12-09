module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian
import StableAdams.Topology.Sheaves.Cohomology.FlasqueAcyclic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local lifting along exact sequences of abelian sheaves, and sections of kernels

This file proves the converse of `exact_of_locally_exact` together with the
section description of kernel sheaves.

* **`locally_exact_of_exact`**: in an exact `F ⟶ G ⟶ H` of abelian sheaves on a space, a section of `G` killed by
  `G ⟶ H` lifts to `F` near every point;
* **`locally_surjective_of_epi`**: an epimorphism of abelian sheaves is locally surjective on sections;
* **`kernel_section_lift`**: a section killed by `g` is the image of a unique section of `kernel g`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat TopCat.Presheaf StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X : TopCat.{u}}

/-- **Exactness gives local lifts.** -/
theorem locally_exact_of_exact (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)) (hS : S.Exact)
    (U : Opens X) (s : S.X₂.obj.obj (op U)) (hs : S.g.hom.app (op U) s = 0) (x : X) (hx : x ∈ U) :
    ∃ (W : Opens X) (h : W ≤ U), x ∈ W ∧ ∃ t : S.X₁.obj.obj (op W),
      S.f.hom.app (op W) t = S.X₂.obj.map (homOfLE h).op s := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact] at hS
  have hx' := hS x
  rw [ShortComplex.ab_exact_iff] at hx'
  have hg : (stalkFunctor AddCommGrpCat x).map S.g.hom (germ S.X₂.obj U x hx s) = 0 := by
    rw [stalkFunctor_map_germ_apply, hs]; exact map_zero _
  obtain ⟨τ, hτ⟩ := hx' _ hg
  obtain ⟨W₁, hxW₁, t₁, rfl⟩ := exists_germ_eq S.X₁.obj τ
  change (stalkFunctor AddCommGrpCat x).map S.f.hom (germ S.X₁.obj W₁ x hxW₁ t₁) = _ at hτ
  rw [stalkFunctor_map_germ_apply] at hτ
  obtain ⟨W, hxW, i₁, iU, e⟩ := germ_eq S.X₂.obj x hxW₁ hx _ _ hτ
  refine ⟨W, leOfHom iU, hxW, S.X₁.obj.map i₁.op t₁, ?_⟩
  have := congrArg (fun φ => φ t₁) (congrArg ConcreteCategory.hom (S.f.hom.naturality i₁.op))
  simp only [ConcreteCategory.comp_apply] at this
  rw [this, e]
  rfl

/-- **Epimorphisms of abelian sheaves are locally surjective.** -/
theorem locally_surjective_of_epi {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (φ : F ⟶ G) [Epi φ]
    (U : Opens X)
    (s : G.obj.obj (op U)) (x : X) (hx : x ∈ U) :
    ∃ (W : Opens X) (h : W ≤ U), x ∈ W ∧ ∃ t : F.obj.obj (op W), φ.hom.app (op W) t = G.obj.map (homOfLE h).op s :=
  locally_exact_of_exact (ShortComplex.mk (C := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) φ
      (0 : G ⟶ G) comp_zero)
    ((ShortComplex.exact_iff_epi _ rfl).2 ‹Epi φ›) U s rfl x hx

/-- **Sections of a kernel sheaf**: a section killed by `g` lifts uniquely to `kernel g`. -/
theorem kernel_section_lift {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (g : F ⟶ G) (U : Opens X)
    (s : F.obj.obj (op U)) (hs : g.hom.app (op U) s = 0) :
    ∃ t : (kernel g).obj.obj (op U), (kernel.ι g).hom.app (op U) t = s := by
  let a := (secEquiv U F).symm s
  have ha : a ≫ g = 0 := by
    apply (secEquiv U G).injective
    rw [secEquiv_comp, AddEquiv.apply_symm_apply, hs, map_zero]
  refine ⟨secEquiv U _ (kernel.lift g a ha), ?_⟩
  rw [← secEquiv_comp, kernel.lift_ι, AddEquiv.apply_symm_apply]

/-- Injectivity of the kernel inclusion on sections. -/
theorem kernel_ι_app_injective {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (g : F ⟶ G)
    (U : Opens X) : Function.Injective ((kernel.ι g).hom.app (op U)) := by
  intro t t' h
  apply (secEquiv U _).symm.injective
  apply (cancel_mono (kernel.ι g)).1
  apply (secEquiv U F).injective
  rw [secEquiv_comp, secEquiv_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h]

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
