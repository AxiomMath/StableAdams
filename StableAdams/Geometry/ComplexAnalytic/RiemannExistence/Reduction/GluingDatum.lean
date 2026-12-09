module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Pullbacks
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Coproducts
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.ExistsUniqueHom
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.IsoOfHomeomorph
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The algebraic gluing datum of an algebraized pulled-back covering

Let `π : X ⟶ Z` be finite with `Z` affine of finite type over `ℂ`, and let `f : E → Pt Z`. Write
`EX = {(e, x) | f e = π x}` for the pullback of `E` to `Pt X`. Let `v : V ⟶ X` be finite étale with
`α : Pt V ≃ₜ EX` over `Pt X`, and put `R = X ×_Z X`.

* `ptCongr`, `pbPtHomeo`: `Pt (V ×_X R) ≃ₜ {(a, r) | v a = pᵢ r}` for the scheme
  `pullback v pᵢ`, the object `(pb pᵢ).obj V` of the descent-data formalism.
* `canTop`: the canonical topological gluing `(a, (x₁, x₂)) ↦ (α⁻¹ (e(α a), x₂), (x₁, x₂))`, a
  homeomorphism over `Pt R`.
* **`existsUnique_glueIso`**: it is the point map of a unique isomorphism
  `θ : V ×_{X,p₁} R ≅ V ×_{X,p₂} R` over `R` (`existsUnique_iso_of_homeomorph`). This is the algebraic
  gluing datum required by finite-surjective descent.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- Points for equal structure maps. -/
def ptCongr {A : Scheme.{0}} {s s' : A ⟶ SpecC} (h : s = s') : Pt s ≃ₜ Pt s' :=
  Pt.homeomorphOfIso (Iso.refl A) (by rw [Iso.refl_hom, Category.id_comp, h])

section pb

variable {X V R : Over SpecC} (v : V ⟶ X) (p : R ⟶ X)

/-- The structure map of `V ×_X R`. -/
abbrev pbStr : pullback v.left p.left ⟶ SpecC := pullback.snd v.left p.left ≫ R.hom

lemma pbStr_eq : pbStr v p = pullback.fst v.left p.left ≫ v.left ≫ X.hom := by
  rw [pbStr, ← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w v]

/-- The point set of `V ×_X R`. -/
abbrev PbSet : Type := {q : Pt V.hom × Pt R.hom // ptFunctor.map v q.1 = ptFunctor.map p q.2}

/-- **Points of `V ×_X R`.** -/
def pbPtHomeo : Pt (pbStr v p) ≃ₜ PbSet v p :=
  (ptCongr (pbStr_eq v p)).trans ((fibPtHomeomorph X.hom v.left p.left).trans
    (((ptCongr (Over.w v)).prodCongr (ptCongr (Over.w p))).subtype fun q => by
      constructor
      · intro h
        apply Subtype.ext
        change (q.1.1 ≫ 𝟙 _) ≫ v.left = (q.2.1 ≫ 𝟙 _) ≫ p.left
        simpa using h
      · intro h
        have h' := congrArg Subtype.val h
        change (q.1.1 ≫ 𝟙 _) ≫ v.left = (q.2.1 ≫ 𝟙 _) ≫ p.left at h'
        simpa using h'))

lemma pbPtHomeo_fst (y : Pt (pbStr v p)) : ((pbPtHomeo v p y).1.1).1 = y.1 ≫ pullback.fst _ _ := by
  change (((y.1 ≫ 𝟙 _) ≫ pullback.fst v.left p.left) ≫ 𝟙 _) = _
  simp

lemma pbPtHomeo_snd (y : Pt (pbStr v p)) : ((pbPtHomeo v p y).1.2).1 = y.1 ≫ pullback.snd _ _ := by
  change (((y.1 ≫ 𝟙 _) ≫ pullback.snd v.left p.left) ≫ 𝟙 _) = _
  simp

/-- `V ×_X R` as an object over `R`. -/
def pbOver : Over SpecC := Over.mk (pbStr v p)

/-- Its projection to `R`. -/
def pbProj : pbOver v p ⟶ R := Over.homMk (pullback.snd v.left p.left) rfl

lemma pbProj_pt (y : ptFunctor.obj (pbOver v p)) :
    ptFunctor.map (pbProj v p) y = (pbPtHomeo v p y).1.2 := by
  apply Subtype.ext
  show y.1 ≫ pullback.snd v.left p.left = _
  exact (pbPtHomeo_snd v p y).symm

end pb

section glue

variable {Z X V : Over SpecC} (π : X ⟶ Z)

/-- `R = X ×_Z X` over `ℂ`. -/
abbrev RR : Over SpecC := Over.mk (pullback.fst π.left π.left ≫ π.left ≫ Z.hom)

/-- `p₁ : R ⟶ X`. -/
def rp₁ : RR π ⟶ X := Over.homMk (pullback.fst π.left π.left) (by
  change pullback.fst π.left π.left ≫ X.hom = _
  rw [← Over.w π]; rfl)

/-- `p₂ : R ⟶ X`. -/
def rp₂ : RR π ⟶ X := Over.homMk (pullback.snd π.left π.left) (by
  change pullback.snd π.left π.left ≫ X.hom = _
  rw [← Over.w π, ← Category.assoc, ← pullback.condition, Category.assoc]; rfl)

lemma pr_comm (r : ptFunctor.obj (RR π)) :
    ptFunctor.map π (ptFunctor.map (rp₁ π) r) = ptFunctor.map π (ptFunctor.map (rp₂ π) r) := by
  rcases r with ⟨r, hr⟩
  apply Subtype.ext
  change (r ≫ pullback.fst π.left π.left) ≫ π.left = (r ≫ pullback.snd π.left π.left) ≫ π.left
  rw [Category.assoc, Category.assoc, pullback.condition]

variable {E : Type} [TopologicalSpace E] (f : E → Pt Z.hom)

/-- The pulled-back covering `EX = {(e, x) | f e = π x}`. -/
abbrev EX : Type := {q : E × Pt X.hom // f q.1 = ptFunctor.map π q.2}

variable (v : V ⟶ X) (α : Pt V.hom ≃ₜ EX π f) (hα : ∀ a, (α a).1.2 = ptFunctor.map v a)

/-- The topological gluing between two projections with equal image in `Pt Z`. -/
def canFun (p p' : RR π ⟶ X)
    (hpp : ∀ r, ptFunctor.map π (ptFunctor.map p r) = ptFunctor.map π (ptFunctor.map p' r))
    (q : PbSet v p) : PbSet v p' :=
  ⟨(α.symm ⟨((α q.1.1).1.1, ptFunctor.map p' q.1.2),
      (α q.1.1).2.trans ((congrArg (fun y => ptFunctor.map π y) (hα q.1.1)).trans
        ((congrArg (fun y => ptFunctor.map π y) q.2).trans (hpp q.1.2)))⟩, q.1.2), by
    change ptFunctor.map v (α.symm _) = _
    rw [← hα, Homeomorph.apply_symm_apply]⟩

include hα in
lemma canFun_canFun (p p' : RR π ⟶ X) (hpp hp'p) (q : PbSet v p) :
    canFun π f v α hα p' p hp'p (canFun π f v α hα p p' hpp q) = q := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change α.symm ⟨((α (α.symm _)).1.1, _), _⟩ = q.1.1
  apply α.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change (α (α.symm _)).1.1 = (α q.1.1).1.1
    rw [Homeomorph.apply_symm_apply]
  · change ptFunctor.map p q.1.2 = (α q.1.1).1.2
    rw [hα, q.2]

lemma continuous_canFun (p p' : RR π ⟶ X) (hpp) : Continuous (canFun π f v α hα p p' hpp) := by
  refine Continuous.subtype_mk (Continuous.prodMk (α.symm.continuous.comp ?_)
    (continuous_snd.comp continuous_subtype_val)) _
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact continuous_fst.comp (continuous_subtype_val.comp (α.continuous.comp
      (continuous_fst.comp continuous_subtype_val)))
  · exact (ptFunctor.map p').hom.continuous.comp (continuous_snd.comp continuous_subtype_val)

/-- **Characterization of the gluing**: `canFun q` is the unique point over the same `r` whose
`E`-component is that of `q`. -/
lemma canFun_eq_iff (p p' : RR π ⟶ X) (hpp) (q : PbSet v p) (q' : PbSet v p') (hq' : q'.1.2 = q.1.2) :
    canFun π f v α hα p p' hpp q = q' ↔ (α q'.1.1).1.1 = (α q.1.1).1.1 := by
  constructor
  · rintro rfl
    change (α (α.symm _)).1.1 = _
    rw [Homeomorph.apply_symm_apply]
  · intro h
    apply Subtype.ext
    refine Prod.ext ?_ hq'.symm
    change α.symm _ = q'.1.1
    rw [Homeomorph.symm_apply_eq]
    apply Subtype.ext
    refine Prod.ext h.symm ?_
    change ptFunctor.map p' q.1.2 = (α q'.1.1).1.2
    rw [hα, q'.2, hq']

/-- **The cocycle identity on points**: gluing preserves the `E`-component. -/
lemma canFun_fst (p p' : RR π ⟶ X) (hpp) (q : PbSet v p) :
    (α (canFun π f v α hα p p' hpp q).1.1).1.1 = (α q.1.1).1.1 := by
  change (α (α.symm _)).1.1 = _
  rw [Homeomorph.apply_symm_apply]

/-- **The canonical topological gluing**, a homeomorphism over `Pt R`. -/
def canTop : PbSet v (rp₁ π) ≃ₜ PbSet v (rp₂ π) where
  toFun := canFun π f v α hα (rp₁ π) (rp₂ π) (pr_comm π)
  invFun := canFun π f v α hα (rp₂ π) (rp₁ π) fun r => (pr_comm π r).symm
  left_inv q := canFun_canFun π f v α hα _ _ _ _ q
  right_inv q := canFun_canFun π f v α hα _ _ _ _ q
  continuous_toFun := continuous_canFun π f v α hα _ _ _
  continuous_invFun := continuous_canFun π f v α hα _ _ _

lemma canTop_snd (q : PbSet v (rp₁ π)) : (canTop π f v α hα q).1.2 = q.1.2 := rfl

lemma canTop_fst (q : PbSet v (rp₁ π)) :
    (α (canTop π f v α hα q).1.1).1 = ((α q.1.1).1.1, ptFunctor.map (rp₂ π) q.1.2) := by
  change (α (α.symm _)).1 = _
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- The canonical gluing on the points of the schemes `pullback v pᵢ`. -/
def canPt : ptFunctor.obj (pbOver v (rp₁ π)) ≃ₜ ptFunctor.obj (pbOver v (rp₂ π)) :=
  ((pbPtHomeo v (rp₁ π)).trans (canTop π f v α hα)).trans (pbPtHomeo v (rp₂ π)).symm

lemma canPt_over (y : ptFunctor.obj (pbOver v (rp₁ π))) :
    ptFunctor.map (pbProj v (rp₂ π)) (canPt π f v α hα y) = ptFunctor.map (pbProj v (rp₁ π)) y := by
  rw [pbProj_pt, pbProj_pt]
  change ((pbPtHomeo v (rp₂ π)) ((pbPtHomeo v (rp₂ π)).symm _)).1.2 = _
  rw [Homeomorph.apply_symm_apply]
  rfl

variable [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsFinite π.left] [IsFinite v.left]
  [Etale v.left]

instance isAffine_RR : IsAffine (RR π).left := by
  have : IsAffine X.left := isAffine_of_isAffineHom π.left
  have : IsFinite (pullback.fst π.left π.left) := inferInstance
  have : IsAffineHom (pullback.fst π.left π.left) := inferInstance
  exact isAffine_of_isAffineHom (pullback.fst π.left π.left)

instance lft_RR : LocallyOfFiniteType (RR π).hom := by
  change LocallyOfFiniteType (pullback.fst π.left π.left ≫ π.left ≫ Z.hom)
  infer_instance

instance : IsFinite (pbProj v (rp₁ π)).left := inferInstanceAs (IsFinite (pullback.snd v.left _))
instance : Etale (pbProj v (rp₁ π)).left := inferInstanceAs (Etale (pullback.snd v.left _))
instance : IsFinite (pbProj v (rp₂ π)).left := inferInstanceAs (IsFinite (pullback.snd v.left _))
instance : Etale (pbProj v (rp₂ π)).left := inferInstanceAs (Etale (pullback.snd v.left _))

/-- **The algebraic gluing datum**: the canonical topological gluing is the point map of a unique
isomorphism `θ : V ×_{X,p₁} R ≅ V ×_{X,p₂} R` over `R`. -/
theorem existsUnique_glueIso :
    ∃! θ : pbOver v (rp₁ π) ≅ pbOver v (rp₂ π), θ.hom ≫ pbProj v (rp₂ π) = pbProj v (rp₁ π) ∧
      ∀ y, ptFunctor.map θ.hom y = canPt π f v α hα y :=
  existsUnique_iso_of_homeomorph (pbProj v (rp₁ π)) (pbProj v (rp₂ π)) (canPt π f v α hα)
    (canPt_over π f v α hα)

end glue

end Artin

end StableAdams.EtaleHomotopyType
