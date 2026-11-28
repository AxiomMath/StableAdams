module

public import StableAdams.AlgebraicTopology.Postnikov.Coskeleton.KanComplex
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coskeletal sections of the fibrant replacement

Fix the functorial (anodyne, Kan fibration) factorization of `K ⟶ ⊤` from the
Kan–Quillen structure. It gives a fibrant replacement `R K` (Kan) with an anodyne map
`iR K : K ⟶ R K`. The **`n`-th coskeletal section** is

  `coskSection n : SSet ⥤ Ho`, `K ↦ cosk n (tr n (R K))`.

Each `coskSection n K` is a Kan complex (`kanComplex_cosk_trunc`). The comparison
`coskEta n : toHo ⟶ coskSection n` is `K ⟶ R K ⟶ cosk n (tr n (R K))`. The `n`-truncation of the
second map is an isomorphism (`isIso_tr_unitC`).

`coskSection n` is a precisely defined coskeletal truncation of the fibrant replacement. Its
identification with the Postnikov section `P_{n-1}` (homotopy groups below `n` preserved, those
above killed) is classical but is **not** proved here.
-/

noncomputable section

universe u w₁ w₂

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace CoskTest

/-- `K ↦ (K ⟶ ⊤)`. -/
def toTermArrow : SSet.{u} ⥤ Arrow SSet.{u} where
  obj K := Arrow.mk (terminal.from K)
  map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _)

/-- The chosen functorial (anodyne, fibration) factorization. -/
abbrev facData : MorphismProperty.FunctorialFactorizationData
    anodyneExtensions.{u} (fibrations SSet.{u}) :=
  MorphismProperty.functorialFactorizationData _ _

/-- **The functorial fibrant replacement.** -/
abbrev fibR : SSet.{u} ⥤ SSet.{u} := toTermArrow ⋙ facData.Z

/-- The anodyne map `K ⟶ R K`. -/
def iR : 𝟭 SSet.{u} ⟶ fibR where
  app K := facData.i.app (toTermArrow.obj K)
  naturality K L f := facData.i.naturality (toTermArrow.map f)

lemma iR_anodyne (K : SSet.{u}) : anodyneExtensions (iR.app K) :=
  facData.hi (toTermArrow.obj K)

lemma iR_weq (K : SSet.{u}) : SSetW.IsWeakEquivalence (iR.app K) :=
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences _ (iR_anodyne K)

instance kanComplex_fibR (K : SSet.{u}) : KanComplex (fibR.obj K) := by
  refine (HomotopicalAlgebra.isFibrant_iff _).2 ?_
  rw [show terminal.from (fibR.obj K) = facData.p.app (toTermArrow.obj K) ≫ 𝟙 _ from
    terminal.hom_ext _ _, Category.comp_id]
  exact (fibration_iff _).2 (facData.hp (toTermArrow.obj K))

/-- **The `n`-th coskeletal section** `K ↦ cosk n (tr n (R K))`, in `Ho`. -/
abbrev coskSection (n : ℕ) : SSet.{u} ⥤ Ho.{u} :=
  fibR ⋙ SimplicialObject.truncation n ⋙ coskT n ⋙ toHo

instance kanComplex_coskSection (n : ℕ) (K : SSet.{u}) :
    KanComplex ((coskT n).obj ((SimplicialObject.truncation n).obj (fibR.obj K))) :=
  kanComplex_cosk_trunc _ n

/-- The comparison `toHo ⟶ coskSection n`. -/
def coskEta (n : ℕ) : toHo.{u} ⟶ coskSection n where
  app K := toHo.map (iR.app K ≫ unitC (fibR.obj K) n)
  naturality K L f := by
    change toHo.map f ≫ toHo.map (iR.app L ≫ unitC (fibR.obj L) n) =
      toHo.map (iR.app K ≫ unitC (fibR.obj K) n) ≫
        toHo.map ((coskT n).map ((SimplicialObject.truncation n).map (fibR.map f)))
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    have h1 := iR.naturality f
    have h2 := (adj n).unit.naturality (fibR.map f)
    simp only [Functor.id_map, Functor.comp_map] at h1 h2
    rw [reassoc_of% h1]
    exact congrArg (iR.app K ≫ ·) h2

variable {n : ℕ}

lemma isIso_tr_unitC (W : SSet.{u}) :
    IsIso ((SimplicialObject.truncation n).map (unitC W n)) := by
  have e := (adj n).left_triangle_components W
  have : IsIso ((SimplicialObject.truncation n).map (unitC W n) ≫
      (adj n).counit.app ((SimplicialObject.truncation n).obj W)) := by
    rw [e]; infer_instance
  exact IsIso.of_isIso_comp_right _ ((adj n).counit.app ((SimplicialObject.truncation n).obj W))

end CoskTest

open CoskTest

variable {Ω : Type u} [Field Ω] (X : AlgebraicGeometry.Scheme.{u})

end StableAdams.EtaleHomotopyType
