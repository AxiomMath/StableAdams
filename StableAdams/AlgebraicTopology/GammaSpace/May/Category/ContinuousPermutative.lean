module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Topology
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Tensor
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.InternalNerve
import StableAdams.Topology.Algebra.Monoid.UnitsTopology

@[expose] public section

/-!
# `𝒜(A)` as a continuous internal permutative category

For a continuous permutative category `𝒜` and a finite pointed set `(A, a₀)`, the total-arrow
space of May's category is the k-ified subspace of `Ob 𝒜(A) × Ob 𝒜(A) × ∏_S Mor 𝒜` cut out by
source, target and naturality: an arrow keeps both endpoint families together with its
components. With the object topology of `MayTop`, the permutative category `mayPermCat` is a
continuous internal permutative category.
-/

open CategoryTheory MonoidalCategory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

open RigidSubset

variable {P : ContPermCat.{u}} {A : Type} [DecidableEq A] {a₀ : A}

variable (P A a₀) in
/-- Total arrows of May's category with their topology. -/
def MayArrTop : Type u := MayArr P.toPermCat A a₀

/-- Source, target and component coordinates of a total arrow. -/
def arrCoords (f : MayArrTop P A a₀) :
    MayTop P A a₀ × MayTop P A a₀ × (RigidSubset A a₀ → P.Mor) :=
  ((show MayArr P.toPermCat A a₀ from f).src, (show MayArr P.toPermCat A a₀ from f).tgt,
    fun S => (show MayArr P.toPermCat A a₀ from f).cv S)

lemma arrCoords_injective : Function.Injective (arrCoords (P := P) (A := A) (a₀ := a₀)) := by
  intro f g h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
  exact MayArr.ext_cv h₁ h₂ fun S => congrFun h₃ S

noncomputable instance : TopologicalSpace (MayArrTop P A a₀) :=
  @compactlyGenerated.{u} (MayArrTop P A a₀) (induced arrCoords inferInstance)

instance : UCompactlyGeneratedSpace.{u} (MayArrTop P A a₀) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (MayArrTop P A a₀) (induced arrCoords inferInstance)

/-- The total-arrow space is weak Hausdorff. -/
theorem isWeakHausdorff_mayArrTop [Fintype A] : IsWeakHausdorff (MayArrTop P A a₀) := by
  have hprod : IsWeakHausdorff (MayTop P A a₀ × MayTop P A a₀ × (RigidSubset A a₀ → P.Mor)) :=
    isWeakHausdorff_mayTop.prod (isWeakHausdorff_mayTop.prod (isWeakHausdorff_pi₀ _ fun _ => P.whMor))
  exact @IsWeakHausdorff.kification (MayArrTop P A a₀) (induced arrCoords inferInstance)
    (ContArrowCat.isWeakHausdorff_induced (X := MayArrTop P A a₀) hprod arrCoords
      arrCoords_injective)

lemma continuous_arrCoords : Continuous (arrCoords (P := P) (A := A) (a₀ := a₀)) :=
  @Continuous.comp (MayArrTop P A a₀) (MayArrTop P A a₀) _ _ (induced arrCoords inferInstance) _ _ _
    continuous_induced_dom
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (MayArrTop P A a₀) (induced arrCoords inferInstance))

lemma continuous_arrSrc :
    Continuous fun f : MayArrTop P A a₀ =>
      (show MayTop P A a₀ from (show MayArr P.toPermCat A a₀ from f).src) :=
  continuous_fst.comp continuous_arrCoords

lemma continuous_arrTgt :
    Continuous fun f : MayArrTop P A a₀ =>
      (show MayTop P A a₀ from (show MayArr P.toPermCat A a₀ from f).tgt) :=
  continuous_fst.comp (continuous_snd.comp continuous_arrCoords)

lemma continuous_cv (S : RigidSubset A a₀) :
    Continuous fun f : MayArrTop P A a₀ => (show MayArr P.toPermCat A a₀ from f).cv S :=
  (continuous_apply S).comp (continuous_snd.comp (continuous_snd.comp continuous_arrCoords))

/-- Maps from a compactly generated space into the total-arrow space are tested on the source,
target and component coordinates. -/
lemma continuous_toMayArrTop {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (g : T → MayArrTop P A a₀)
    (hs : Continuous fun t => (show MayTop P A a₀ from (show MayArr P.toPermCat A a₀ from g t).src))
    (ht : Continuous fun t => (show MayTop P A a₀ from (show MayArr P.toPermCat A a₀ from g t).tgt))
    (hc : ∀ S, Continuous fun t => (show MayArr P.toPermCat A a₀ from g t).cv S) :
    Continuous g :=
  (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (MayArrTop P A a₀) _
    (induced arrCoords inferInstance) _ g).1
    (continuous_induced_rng.2 (hs.prodMk (ht.prodMk (continuous_pi hc))))

/-! ### Continuity of the structure maps -/

/-- The tensor of May objects is continuous on families. -/
lemma continuous_tensor_fam {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {g h : T → MayTop P A a₀} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun t => (show MayTop P A a₀ from MayObj.tensor (P := P.toPermCat)
      (show MayObj P.toPermCat A a₀ from g t) (show MayObj P.toPermCat A a₀ from h t)) := by
  refine continuous_toMayTop _ (fun S => ContPermCat.continuous_tensorOb_fam
    ((continuous_ob S).comp hg) ((continuous_ob S).comp hh)) (fun S T' hST => ?_)
  refine (continuous_congr fun t => (MayObj.tensor_cmpVal (P := P.toPermCat) (g t) (h t) S T'
    hST).symm).mp ?_
  exact ContPermCat.continuous_comp_fam (ContPermCat.continuous_tensorMor_fam
    ((continuous_cmpVal S T' hST).comp hg) ((continuous_cmpVal S T' hST).comp hh))
    (ContPermCat.continuous_tensorMor_fam (ContPermCat.continuous_ident_fam
      ((continuous_ob S).comp hg)) (ContPermCat.continuous_tensorMor_fam
        (ContPermCat.continuous_sym_fam ((continuous_ob T').comp hg) ((continuous_ob S).comp hh))
        (ContPermCat.continuous_ident_fam ((continuous_ob T').comp hh)))) _

theorem continuous_mayTensorOb :
    Continuous fun p : KSpace (MayTop P A a₀ × MayTop P A a₀) =>
      (show MayTop P A a₀ from MayObj.tensor (P := P.toPermCat)
        (show MayObj P.toPermCat A a₀ from (show MayTop P A a₀ × MayTop P A a₀ from p).1)
        (show MayObj P.toPermCat A a₀ from (show MayTop P A a₀ × MayTop P A a₀ from p).2)) :=
  continuous_tensor_fam (continuous_fst.comp continuous_kspace_val)
    (continuous_snd.comp continuous_kspace_val)

theorem continuous_mayIdent :
    Continuous fun a : MayTop P A a₀ =>
      (show MayArrTop P A a₀ from MayArr.ident (show MayObj P.toPermCat A a₀ from a)) :=
  continuous_toMayArrTop _ continuous_id continuous_id fun S =>
    ContPermCat.continuous_ident_fam (continuous_ob S)

theorem continuous_mayComp :
    Continuous fun p : KSpace {p : MayArrTop P A a₀ × MayArrTop P A a₀ //
        (show MayArr P.toPermCat A a₀ from p.1).tgt = (show MayArr P.toPermCat A a₀ from p.2).src} =>
      (show MayArrTop P A a₀ from MayArr.comp (show MayArr P.toPermCat A a₀ from p.1.1)
        (show MayArr P.toPermCat A a₀ from p.1.2) p.2) := by
  have h₁ := continuous_fst.comp (continuous_subtype_val.comp (continuous_kspace_val (Y :=
    {p : MayArrTop P A a₀ × MayArrTop P A a₀ //
      (show MayArr P.toPermCat A a₀ from p.1).tgt = (show MayArr P.toPermCat A a₀ from p.2).src})))
  have h₂ := continuous_snd.comp (continuous_subtype_val.comp (continuous_kspace_val (Y :=
    {p : MayArrTop P A a₀ × MayArrTop P A a₀ //
      (show MayArr P.toPermCat A a₀ from p.1).tgt = (show MayArr P.toPermCat A a₀ from p.2).src})))
  refine continuous_toMayArrTop _ ?_ ?_ fun S => ?_
  · exact (continuous_arrSrc.comp h₁).congr fun _ => rfl
  · exact (continuous_arrTgt.comp h₂).congr fun _ => rfl
  · refine (continuous_congr fun p => (MayArr.cv_comp _ _ _ S).symm).mp ?_
    exact ContPermCat.continuous_comp_fam ((continuous_cv S).comp h₁) ((continuous_cv S).comp h₂) _

theorem continuous_mayTensorMor :
    Continuous fun p : KSpace (MayArrTop P A a₀ × MayArrTop P A a₀) =>
      (show MayArrTop P A a₀ from MayArr.tensorMor
        (show MayArr P.toPermCat A a₀ from (show MayArrTop P A a₀ × MayArrTop P A a₀ from p).1)
        (show MayArr P.toPermCat A a₀ from (show MayArrTop P A a₀ × MayArrTop P A a₀ from p).2)) := by
  have h₁ := continuous_fst.comp (continuous_kspace_val (Y := MayArrTop P A a₀ × MayArrTop P A a₀))
  have h₂ := continuous_snd.comp (continuous_kspace_val (Y := MayArrTop P A a₀ × MayArrTop P A a₀))
  refine continuous_toMayArrTop _ ?_ ?_ fun S => ?_
  · exact (continuous_tensor_fam (continuous_arrSrc.comp h₁) (continuous_arrSrc.comp h₂)).congr
      fun _ => rfl
  · exact (continuous_tensor_fam (continuous_arrTgt.comp h₁) (continuous_arrTgt.comp h₂)).congr
      fun _ => rfl
  · exact (ContPermCat.continuous_tensorMor_fam ((continuous_cv S).comp h₁)
      ((continuous_cv S).comp h₂)).congr fun _ => rfl

theorem continuous_maySym :
    Continuous fun p : KSpace (MayTop P A a₀ × MayTop P A a₀) =>
      (show MayArrTop P A a₀ from MayArr.sym
        (show MayObj P.toPermCat A a₀ from (show MayTop P A a₀ × MayTop P A a₀ from p).1)
        (show MayObj P.toPermCat A a₀ from (show MayTop P A a₀ × MayTop P A a₀ from p).2)) := by
  have h₁ := continuous_fst.comp (continuous_kspace_val (Y := MayTop P A a₀ × MayTop P A a₀))
  have h₂ := continuous_snd.comp (continuous_kspace_val (Y := MayTop P A a₀ × MayTop P A a₀))
  refine continuous_toMayArrTop _ ?_ ?_ fun S => ?_
  · exact (continuous_tensor_fam h₁ h₂).congr fun _ => rfl
  · exact (continuous_tensor_fam h₂ h₁).congr fun _ => rfl
  · exact (ContPermCat.continuous_sym_fam ((continuous_ob S).comp h₁)
      ((continuous_ob S).comp h₂)).congr fun _ => rfl

/-! ### Comparison with k-products -/

variable (P A a₀) in
/-- **`𝒜(A)` is a continuous internal permutative category**, with the object topology of
`MayTop` and the total-arrow topology retaining both endpoint families. -/
noncomputable def mayContPermCat [Fintype A] : ContPermCat.{u} where
  toPermCat := mayPermCat P.toPermCat A a₀
  topOb := (inferInstance : TopologicalSpace (MayTop P A a₀))
  topMor := (inferInstance : TopologicalSpace (MayArrTop P A a₀))
  cgOb := (inferInstance : UCompactlyGeneratedSpace.{u} (MayTop P A a₀))
  cgMor := (inferInstance : UCompactlyGeneratedSpace.{u} (MayArrTop P A a₀))
  whOb := isWeakHausdorff_mayTop
  whMor := isWeakHausdorff_mayArrTop
  continuous_src := continuous_arrSrc
  continuous_tgt := continuous_arrTgt
  continuous_ident := continuous_mayIdent
  continuous_comp := continuous_mayComp
  continuous_tensorOb := continuous_mayTensorOb
  continuous_tensorMor := continuous_mayTensorMor
  continuous_sym := continuous_maySym

end StableAdams.SectionedFibrationClassification
