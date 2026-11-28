/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.LocalSystem.IsoFramesTrivialization
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.ConstantSheaf.ContinuousMapDiscreteGroup
import StableAdams.Topology.Sheaves.ExtensionByZero.Stalk
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local systems survive extension by zero away from the closed part

* `secG`, `sections_kernel_exact`, `sections_kernel_injective` (generic): sections of a kernel of sheaves are the
  kernel of the sections.
* `subsingleton_push_sections`: sections of `i_* G` over an open missing `range i` vanish (`TopCat.Sheaf`
  sections over `⊥`).
* **`jShriek_germ_bijective`**: if the germ maps of `H` are bijective on an open `V` disjoint from `Z`, so are those
  of `j_! j^* H = ker(H ⟶ i_* i^* H)`.

With `cokernel_germ_bijective` this gives the local-system property of the frame-embedding cokernel on
the contractible opens of `{δ ≠ 0}`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- The sections functor over `V`. -/
abbrev secG {X : TopCat.{0}} (V : Opens X) : OSh X ⥤ AddCommGrpCat.{0} :=
  sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙ (evaluation _ AddCommGrpCat.{0}).obj (op V)

variable {X : TopCat.{0}} {A B : OSh X} (f : A ⟶ B) (V : Opens X)

/-- **Sections of a kernel are the kernel of sections.** -/
lemma sections_kernel_exact : Function.Exact ((secG V).map (kernel.ι f)) ((secG V).map f) := by
  have hl := isLimitForkMapOfIsLimit' (secG V) (kernel.condition f) (kernelIsKernel f)
  have hS := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk ((secG V).map (kernel.ι f)) ((secG V).map f)
    (by rw [← Functor.map_comp, kernel.condition, Functor.map_zero])) hl
  exact (ShortComplex.ab_exact_iff_function_exact _).1 hS

lemma sections_kernel_injective : Function.Injective ((secG V).map (kernel.ι f)) := by
  have hl := isLimitForkMapOfIsLimit' (secG V) (kernel.condition f) (kernelIsKernel f)
  have : Mono ((secG V).map (kernel.ι f)) := Fork.IsLimit.mono hl
  exact (AddCommGrpCat.mono_iff_injective _).1 this

/-- **Sections of `i_* G` over an open missing `range i` vanish.** -/
lemma subsingleton_push_sections {Z : TopCat.{0}} (i : Z ⟶ X) (G : OSh Z) (hV : ∀ y ∈ V, y ∉ Set.range i) :
    Subsingleton (ToType (((oPush i).obj G).obj.obj (op V))) := by
  have hb : (Opens.map i).obj V = ⊥ := by
    ext z
    exact ⟨fun hz => (hV (i z) hz ⟨z, rfl⟩).elim, fun h => h.elim⟩
  have ht := TopCat.Sheaf.isTerminalOfEqEmpty (G : TopCat.Sheaf AddCommGrpCat.{0} Z) hb
  exact (AddCommGrpCat.isZero_iff_subsingleton).1 ht.isZero

/-- **Germ maps of a kernel are bijective on an open over which the target has no sections**, where those of the
source are. -/
theorem kernel_germ_bijective {H B : OSh X} (f : H ⟶ B) (hB : Subsingleton (ToType ((secG V).obj B)))
    (hH : ∀ (y : X) (hy : y ∈ V), Function.Bijective (TopCat.Presheaf.germ H.obj V y hy)) (y : X) (hy : y ∈ V) :
    Function.Bijective (TopCat.Presheaf.germ (kernel f).obj V y hy) := by
  have hnat : ∀ s, (stalkG y).map (kernel.ι f) (TopCat.Presheaf.germ (kernel f).obj V y hy s) =
      TopCat.Presheaf.germ H.obj V y hy ((kernel.ι f).hom.app (op V) s) := fun s =>
    TopCat.Presheaf.stalkFunctor_map_germ_apply V y hy (kernel.ι f).hom s
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    apply sections_kernel_injective f V
    rw [map_zero]
    apply (hH y hy).1
    rw [map_zero]
    change TopCat.Presheaf.germ H.obj V y hy ((kernel.ι f).hom.app (op V) s) = 0
    rw [← hnat, hs]
    exact map_zero _
  · intro t
    obtain ⟨r, hr⟩ := (hH y hy).2 ((stalkG y).map (kernel.ι f) t)
    obtain ⟨s, hsr⟩ := (sections_kernel_exact f V r).1 (@Subsingleton.elim _ hB _ _)
    refine ⟨s, stalk_kernel_injective f y ?_⟩
    rw [hnat]
    change TopCat.Presheaf.germ H.obj V y hy ((secG V).map (kernel.ι f) s) = _
    rw [hsr, hr]

/-- **The germ maps of `j_! j^* H` are bijective on opens disjoint from `Z` where those of `H` are.** -/
theorem jShriek_germ_bijective {Z : TopCat.{0}} (i : Z ⟶ X) (H : OSh X) (hV : ∀ y ∈ V, y ∉ Set.range i)
    (hH : ∀ (y : X) (hy : y ∈ V), Function.Bijective (TopCat.Presheaf.germ H.obj V y hy)) (y : X) (hy : y ∈ V) :
    Function.Bijective (TopCat.Presheaf.germ (kernel (cUnit i H)).obj V y hy) :=
  kernel_germ_bijective V (cUnit i H) (subsingleton_push_sections V i ((oPull i).obj H) hV) hH y hy

/-- **Germ bijectivity passes along an isomorphism of sheaves.** -/
theorem germ_bijective_of_iso {A B : OSh X} (e : A ≅ B) (y : X) (hy : y ∈ V)
    (hB : Function.Bijective (TopCat.Presheaf.germ B.obj V y hy)) :
    Function.Bijective (TopCat.Presheaf.germ A.obj V y hy) := by
  have hsq : ∀ s, (stalkG y).map e.hom (TopCat.Presheaf.germ A.obj V y hy s) =
      TopCat.Presheaf.germ B.obj V y hy (e.hom.hom.app (op V) s) := fun s =>
    TopCat.Presheaf.stalkFunctor_map_germ_apply V y hy e.hom.hom s
  have b1 : Function.Bijective ((stalkG y).map e.hom) := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    exact inferInstance
  have b2 : Function.Bijective (e.hom.hom.app (op V)) := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    exact inferInstance
  have hc : (stalkG y).map e.hom ∘ TopCat.Presheaf.germ A.obj V y hy =
      TopCat.Presheaf.germ B.obj V y hy ∘ e.hom.hom.app (op V) := funext hsq
  have h := hB.comp b2
  rw [← hc] at h
  exact (Function.Bijective.of_comp_iff' b1 _).1 h

/-- **Germ maps of `C(-, G)` are bijective on preconnected opens** (`G` discrete). -/
theorem contG_germ_bijective (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [DiscreteTopology G] (hV : IsPreconnected (V : Set X)) (y : X) (hy : y ∈ V) :
    Function.Bijective (TopCat.Presheaf.germ (contGSh X G).obj V y hy) := by
  have hc : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hV
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    have h0 : TopCat.Presheaf.germ (contGSh X G).obj V y hy s =
        TopCat.Presheaf.germ (contGSh X G).obj V y hy 0 := hs.trans (map_zero _).symm
    obtain ⟨W, hyW, iU, iV, e⟩ := TopCat.Presheaf.germ_eq (contGSh X G).obj y hy hy s 0 h0
    let f : C((V : Opens X), G) := s
    have hsy : f ⟨y, hy⟩ = 0 := by
      have := congrArg (fun g : C((W : Opens X), G) => g ⟨y, hyW⟩) e
      exact this
    have hf : f = 0 := by
      ext z
      rw [PreconnectedSpace.constant hc f.continuous (x := z) (y := ⟨y, hy⟩), hsy]
      rfl
    exact hf
  · intro t
    obtain ⟨W, hyW, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq (contGSh X G).obj t
    let f : C((W : Opens X), G) := r
    let c : G := f ⟨y, hyW⟩
    let N : Opens X := ⟨Subtype.val '' (f ⁻¹' {c}),
      W.isOpen.isOpenMap_subtype_val _ ((isOpen_discrete _).preimage f.continuous)⟩
    have hyN : y ∈ N := ⟨⟨y, hyW⟩, rfl, rfl⟩
    have hNW : N ≤ W := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    refine ⟨(ContinuousMap.const _ c : C((V : Opens X), G)), ?_⟩
    refine TopCat.Presheaf.germ_ext (contGSh X G).obj (N ⊓ V) ⟨hyN, hy⟩ (homOfLE inf_le_right)
      (homOfLE (inf_le_left.trans hNW)) ?_
    change (ContinuousMap.compAddMonoidHom' _ (ContinuousMap.const _ c) : C(((N ⊓ V : Opens X)), G)) =
      ContinuousMap.compAddMonoidHom' _ f
    ext ⟨z, hzN, hzV⟩
    obtain ⟨z', hz', rfl⟩ := hzN
    exact hz'.symm

/-- **Germ maps of the constant sheaf are bijective on preconnected opens.** -/
theorem const_germ_bijective (G : AddCommGrpCat.{0}) (hV : IsPreconnected (V : Set X)) (y : X) (hy : y ∈ V) :
    Function.Bijective (TopCat.Presheaf.germ
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj G).obj V y hy) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact germ_bijective_of_iso V (constantSheafIsoContG X G) y hy (contG_germ_bijective V G hV y hy)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
