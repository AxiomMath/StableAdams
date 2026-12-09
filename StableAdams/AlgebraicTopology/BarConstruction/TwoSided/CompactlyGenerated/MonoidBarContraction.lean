module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.Basic
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.SingularNerve
public import Aesop.BuiltinRules
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Singular contraction of the regular monoid bars

For a continuous right action of a monoid `G` on a k-space `F`, the bar `B(F, G, G)` is the nerve
of the two-sided category of `F` and `G` acting on itself by left multiplication. The augmentation
`(v, g₁, …, g_q, h) ↦ v g₁ ⋯ g_q h` is induced by the continuous functor to the discrete category
on `F`, `(v, h) ↦ v h`; its section is `v ↦ (v, 1)`, the composite on `F` is the identity, and the
arrows `(v, h, 1) : (v, h) → (v h, 1)` form a continuous transformation from the identity to the
composite on the bar, whence a simplicial homotopy on singular nerves. The singular nerve of the
discrete category on `F` is `Sing F`. Dually `B(H, H, *) → *` contracts via `(1, h, *) : (1, *) → (h, *)`.
No inverses, nondegenerate unit or proper realization are used.

(WH-free copy for k-spaces: weak Hausdorffness is not assumed.)
-/

open CategoryTheory Simplicial TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

namespace KBar

universe u

/-! ### Discrete internal categories -/

lemma compactlyGenerated_le (Z : Type u) [t : TopologicalSpace Z] : compactlyGenerated.{u} Z ≤ t := by
  simp only [compactlyGenerated, ← continuous_iff_coinduced_le, continuous_sigma_iff, Sigma.forall]
  exact fun S f ↦ f.2

/-- The discrete internal category on a CGWH space (only identity arrows). -/
def discCat (F : Type u) [TopologicalSpace F] (cg : UCompactlyGeneratedSpace.{u} F) : KArrowCat.{u} where
  Ob := F
  Mor := F
  src := id
  tgt := id
  ident := id
  comp f _ _ := f
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ h := h
  ident_comp _ := rfl
  comp_ident _ := rfl
  assoc _ _ _ _ _ := rfl
  topOb := inferInstance
  topMor := inferInstance
  cgOb := cg
  cgMor := cg
  continuous_src := continuous_id
  continuous_tgt := continuous_id
  continuous_ident := continuous_id
  continuous_comp := continuous_le_dom (compactlyGenerated_le _)
    (continuous_fst.comp continuous_subtype_val)

namespace discCat

variable {F : Type u} [TopologicalSpace F] (cg : UCompactlyGeneratedSpace.{u} F)

lemma obj_eq {n : ℕ} (S : (discCat F cg).Level n) : ∀ i : Fin (n + 1), S.obj i = S.obj 0 := by
  refine Fin.induction rfl (fun j ih => ?_)
  have hs := ((S.map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq
  have ht := ((S.map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq
  change _ = S.obj _ at hs
  change _ = S.obj _ at ht
  rw [← ih]
  exact ht.symm.trans hs |>.trans (congrArg S.obj (Fin.ext rfl))

/-- `N_n` of the discrete category is the space itself. -/
noncomputable def levelHomeo (n : ℕ) : (discCat F cg).Level n ≃ₜ F where
  toFun S := S.obj 0
  invFun v := (discCat F cg).constString v n
  left_inv S := by
    apply KArrowCat.coords_injective
    refine Prod.ext (funext fun i => (obj_eq cg S i).symm) (funext fun i => ?_)
    have hs := ((S.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq
    change (S.obj 0 : F) = _
    exact (obj_eq cg S _).symm.trans hs.symm
  right_inv _ := rfl
  continuous_toFun := KArrowCat.continuous_obj (A := discCat F cg) 0
  continuous_invFun := by
    rw [KArrowCat.continuous_toLevel_iff]
    exact (continuous_pi fun _ => continuous_id).prodMk (continuous_pi fun _ => continuous_id)

/-- The internal nerve of the discrete category is constant. -/
noncomputable def nerveIso :
    (discCat F cg).internalNerve ≅ (Functor.const _).obj (TopCat.of F) :=
  NatIso.ofComponents (fun Δ => TopCat.isoOfHomeo (levelHomeo cg Δ.unop.len)) (fun {Δ Δ'} θ => by
    ext S
    exact obj_eq cg S _)

/-- **`B_sing` of the discrete category on `F` is `Sing F`.** -/
noncomputable def singIso : (discCat F cg).singNerve ≅ TopCat.toSSet.obj (TopCat.of F) :=
  Functor.isoWhiskerLeft _ (Functor.uncurry.mapIso (Functor.isoWhiskerRight (nerveIso cg) TopCat.toSSet)) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) (fun {Δ Δ'} θ => by
      ext σ
      change (TopCat.toSSet.obj (TopCat.of F)).map θ ((TopCat.toSSet.map (𝟙 _)).app _ σ) = _
      rw [CategoryTheory.Functor.map_id]
      rfl)

end discCat

/-! ### The bar `B(F, G, G)` -/

namespace KRightAction

variable {F G : Type u} [TopologicalSpace F] [TopologicalSpace G] [Monoid G] (α : KRightAction F G)
  [UCompactlyGeneratedSpace.{u} F]

/-- `G` acting on itself by left multiplication. -/
def leftRegular : KLeftAction G G where
  act g h := g * h
  one_act := one_mul
  mul_act := mul_assoc
  continuous_act := α.continuous_mul

/-- **The bar `B(F, G, G)`** as the two-sided category. -/
abbrev regBar : KArrowCat.{u} := α.twoSidedCat α.leftRegular

/-- The discrete category on `F`. -/
abbrev discF (_β : KRightAction F G) : KArrowCat.{u} := discCat F inferInstance

omit [UCompactlyGeneratedSpace.{u} F] in
include α in
lemma continuous_mulPair :
    Continuous fun m : KSpace (F × (G × G)) => (show KSpace (F × G) from
      ((show F × (G × G) from m).1, (show F × (G × G) from m).2.1 * (show F × (G × G) from m).2.2)) := by
  have hm : Continuous fun m : KSpace (F × (G × G)) => (show F × (G × G) from m) := continuous_kspace_val
  have hGG : Continuous fun m : KSpace (F × (G × G)) => (show KSpace (G × G) from
      ((show F × (G × G) from m).2.1, (show F × (G × G) from m).2.2)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (G × G) _).1
      ((continuous_fst.comp (continuous_snd.comp hm)).prodMk (continuous_snd.comp (continuous_snd.comp hm)))
  exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (F × G) _).1
    ((continuous_fst.comp hm).prodMk (Continuous.comp α.continuous_mul hGG))

/-- **The augmentation functor** `(v, h) ↦ v h`. -/
def augFunctor : KArrowFunctor α.regBar α.discF where
  obMap o := α.act (show F × G from o).1 (show F × G from o).2
  morMap m := α.act (show F × (G × G) from m).1 ((show F × (G × G) from m).2.1 * (show F × (G × G) from m).2.2)
  continuous_obMap := α.continuous_act
  continuous_morMap := α.continuous_act.comp α.continuous_mulPair
  src_morMap _ := rfl
  tgt_morMap m := by
    change α.act (show F × (G × G) from m).1 ((show F × (G × G) from m).2.1 * (show F × (G × G) from m).2.2) =
      α.act (α.act (show F × (G × G) from m).1 (show F × (G × G) from m).2.1) (show F × (G × G) from m).2.2
    rw [α.act_mul]
  morMap_ident o := by
    change α.act (show F × G from o).1 (1 * (show F × G from o).2) = α.act (show F × G from o).1 (show F × G from o).2
    rw [one_mul]
  morMap_comp f g h := by
    have h2 := congrArg (fun o : F × G => o.2) h
    change (show G from (show F × (G × G) from f).2.2) = (show F × (G × G) from g).2.1 * (show F × (G × G) from g).2.2 at h2
    change α.act (show F × (G × G) from f).1 ((show F × (G × G) from f).2.1 * (show F × (G × G) from g).2.1 *
      (show F × (G × G) from g).2.2) = α.act (show F × (G × G) from f).1
        ((show F × (G × G) from f).2.1 * (show F × (G × G) from f).2.2)
    rw [mul_assoc, ← h2]

/-- **The section** `v ↦ (v, 1)`. -/
def secFunctor : KArrowFunctor α.discF α.regBar where
  obMap v := show F × G from (v, 1)
  morMap v := show F × (G × G) from (v, 1, 1)
  continuous_obMap := by
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff F (F × G) _).1 (continuous_id.prodMk continuous_const)
  continuous_morMap := by
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff F (F × (G × G)) _).1
      (continuous_id.prodMk continuous_const)
  src_morMap v := by
    change ((v, (1 : G) * 1) : F × G) = (v, 1)
    rw [one_mul]; rfl
  tgt_morMap v := by
    change ((α.act v 1, (1 : G)) : F × G) = (v, 1)
    exact Prod.ext (α.act_one _) rfl
  morMap_ident _ := rfl
  morMap_comp f g h := by
    change ((f, (1 : G), (1 : G)) : F × (G × G)) = (f, 1 * 1, 1)
    rw [one_mul]; rfl

lemma KArrowFunctor_ext {A B : KArrowCat.{u}} {Φ Ψ : KArrowFunctor A B} (h₁ : Φ.obMap = Ψ.obMap)
    (h₂ : Φ.morMap = Ψ.morMap) : Φ = Ψ := by
  cases Φ; cases Ψ; subst h₁ h₂; rfl

lemma sec_comp_aug : α.secFunctor.comp α.augFunctor = KArrowFunctor.id _ :=
  KArrowFunctor_ext (funext fun v => α.act_one v) (funext fun v =>
    (congrArg (α.act v) (one_mul (1 : G))).trans (α.act_one v))

/-- **The contracting transformation** `(v, h, 1) : (v, h) → (v h, 1)` from the identity of the bar
to section ∘ augmentation. -/
def contraction : KArrowFunctor.ContNatTrans (KArrowFunctor.id α.regBar)
    (α.augFunctor.comp α.secFunctor) where
  app o := show F × (G × G) from ((show F × G from o).1, (show F × G from o).2, 1)
  continuous_app := by
    have ho : Continuous fun o : KSpace (F × G) => (show F × G from o) := continuous_kspace_val
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (F × G)) (F × (G × G)) _).1
      ((continuous_fst.comp ho).prodMk ((continuous_snd.comp ho).prodMk continuous_const))
  src_app o := by
    change (((show F × G from o).1, (show F × G from o).2 * 1) : F × G) = o
    rw [mul_one]; rfl
  tgt_app _ := rfl
  naturality f := by
    change (((show F × (G × G) from f).1, (show F × (G × G) from f).2.1 * (show F × (G × G) from f).2.2,
      (1 : G)) : F × (G × G)) = ((show F × (G × G) from f).1,
        (show F × (G × G) from f).2.1 * (show F × (G × G) from f).2.2 * 1, 1)
    rw [mul_one]

/-- The augmentation `diag Sing B(F, G, G) → Sing F`, `(v, g₁, …, g_q, h) ↦ v g₁ ⋯ g_q h`. -/
noncomputable def barAug : α.regBar.singNerve ⟶ TopCat.toSSet.obj (TopCat.of F) :=
  α.augFunctor.singNerveMap ≫ (discCat.singIso (inferInstance : UCompactlyGeneratedSpace.{u} F)).hom

/-- The section `Sing F → diag Sing B(F, G, G)`. -/
noncomputable def barSec : TopCat.toSSet.obj (TopCat.of F) ⟶ α.regBar.singNerve :=
  (discCat.singIso (inferInstance : UCompactlyGeneratedSpace.{u} F)).inv ≫ α.secFunctor.singNerveMap

/-- **The augmentation `diag Sing B(F, G, G) → Sing F` is a simplicial homotopy equivalence** for a
k-space `F` (no weak Hausdorffness) and any monoid `G` acting continuously: the
section is a strict right inverse and the composite on the bar is simplicially homotopic to the
identity. No inverse elements, nondegenerate unit or proper realization are used. -/
theorem barAug_homotopyEquiv :
    α.barSec ≫ α.barAug = 𝟙 _ ∧ Nonempty (SSet.Homotopy (𝟙 α.regBar.singNerve) (α.barAug ≫ α.barSec)) := by
  refine ⟨?_, ?_⟩
  · change (discCat.singIso (inferInstance : UCompactlyGeneratedSpace.{u} F)).inv ≫ (α.secFunctor.singNerveMap ≫ α.augFunctor.singNerveMap) ≫
      (discCat.singIso (inferInstance : UCompactlyGeneratedSpace.{u} F)).hom = _
    rw [← KArrowFunctor.singNerveMap_comp, sec_comp_aug, KArrowFunctor.singNerveMap_id,
      Category.id_comp, Iso.inv_hom_id]
  · have H := α.contraction.singHomotopy
    rw [KArrowFunctor.singNerveMap_id, KArrowFunctor.singNerveMap_comp] at H
    have e : α.barAug ≫ α.barSec = α.augFunctor.singNerveMap ≫ α.secFunctor.singNerveMap := by
      simp only [barAug, barSec, Category.assoc, Iso.hom_inv_id_assoc]
    rw [e]
    exact ⟨H⟩

/-- On objects the augmentation is `(v, h) ↦ v h`. -/
lemma augFunctor_obMap (v : F) (h : G) :
    α.augFunctor.obMap (show F × G from (v, h)) = α.act v h := rfl

end KRightAction

/-! ### The bar `B(H, H, *)` -/

section Point

variable {H : Type u} [TopologicalSpace H] [Monoid H]

/-- `H` acting on itself by right multiplication. -/
def rightRegular (hmul : KContinuous₂ (fun a b : H => a * b)) : KRightAction H H where
  act a b := a * b
  act_one := mul_one
  act_mul a b c := (mul_assoc a b c).symm
  continuous_mul := hmul
  continuous_act := hmul


/-- The trivial left action on the point. -/
def pointAction (G : Type u) [TopologicalSpace G] [Monoid G] : KLeftAction G PUnit.{u + 1} where
  act _ y := y
  one_act _ := rfl
  mul_act _ _ _ := rfl
  continuous_act := continuous_snd.comp continuous_kspace_val

variable (hmul : KContinuous₂ (fun a b : H => a * b))

/-- **The bar `B(H, H, *)`.** -/
abbrev pointBar : KArrowCat.{u} := (rightRegular hmul).twoSidedCat (pointAction H)

/-- The discrete category on the point. -/
abbrev discPt : KArrowCat.{u} := discCat PUnit.{u + 1} inferInstance

/-- The augmentation to the point. -/
def ptAug : KArrowFunctor (pointBar hmul) discPt where
  obMap _ := PUnit.unit
  morMap _ := PUnit.unit
  continuous_obMap := continuous_const
  continuous_morMap := continuous_const
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- The section `* ↦ (1, *)`. -/
def ptSec : KArrowFunctor discPt (pointBar hmul) where
  obMap _ := show H × PUnit.{u + 1} from (1, PUnit.unit)
  morMap _ := show H × (H × PUnit.{u + 1}) from (1, 1, PUnit.unit)
  continuous_obMap := continuous_const
  continuous_morMap := continuous_const
  src_morMap _ := rfl
  tgt_morMap _ := by
    change (((1 : H) * 1, PUnit.unit) : H × PUnit.{u + 1}) = (1, PUnit.unit)
    rw [mul_one]
  morMap_ident _ := rfl
  morMap_comp _ _ _ := by
    change (((1 : H), (1 : H), PUnit.unit) : H × (H × PUnit.{u + 1})) = (1, 1 * 1, PUnit.unit)
    rw [mul_one]

lemma ptSec_comp_ptAug : (ptSec hmul).comp (ptAug hmul) = KArrowFunctor.id _ := rfl

/-- **The left extra degeneracy** `(1, h, *) : (1, *) → (h, *)`. -/
def ptContraction : KArrowFunctor.ContNatTrans ((ptAug hmul).comp (ptSec hmul))
    (KArrowFunctor.id (pointBar hmul)) where
  app o := show H × (H × PUnit.{u + 1}) from (1, (show H × PUnit.{u + 1} from o).1, PUnit.unit)
  continuous_app := by
    have ho : Continuous fun o : KSpace (H × PUnit.{u + 1}) => (show H × PUnit.{u + 1} from o) :=
      continuous_kspace_val
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (H × PUnit.{u + 1})) (H × (H × PUnit.{u + 1})) _).1
      (continuous_const.prodMk ((continuous_fst.comp ho).prodMk continuous_const))
  src_app _ := rfl
  tgt_app o := by
    change (((1 : H) * (show H × PUnit.{u + 1} from o).1, PUnit.unit) : H × PUnit.{u + 1}) = o
    rw [one_mul]; rfl
  naturality f := by
    change (((1 : H), (1 : H) * ((show H × (H × PUnit.{u + 1}) from f).1 * (show H × (H × PUnit.{u + 1}) from f).2.1),
      PUnit.unit) : H × (H × PUnit.{u + 1})) = (1, (show H × (H × PUnit.{u + 1}) from f).1 *
        (show H × (H × PUnit.{u + 1}) from f).2.1, PUnit.unit)
    rw [one_mul]

/-- The augmentation `diag Sing B(H, H, *) → * = Sing pt`. -/
noncomputable def ptBarAug : (pointBar hmul).singNerve ⟶ TopCat.toSSet.obj (TopCat.of PUnit.{u + 1}) :=
  (ptAug hmul).singNerveMap ≫ (discCat.singIso inferInstance).hom

/-- The section `* → diag Sing B(H, H, *)`. -/
noncomputable def ptBarSec : TopCat.toSSet.obj (TopCat.of PUnit.{u + 1}) ⟶ (pointBar hmul).singNerve :=
  (discCat.singIso inferInstance).inv ≫ (ptSec hmul).singNerveMap

/-- **The augmentation `diag Sing B(H, H, *) → *` is a simplicial homotopy equivalence** for any
topological monoid `H` (multiplication continuous on the k-ified product; no separation or compact
generation of `H` is assumed); no inverses or nondegenerate unit are used. -/
theorem ptBarAug_homotopyEquiv :
    ptBarSec hmul ≫ ptBarAug hmul = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (ptBarAug hmul ≫ ptBarSec hmul) (𝟙 (pointBar hmul).singNerve)) := by
  refine ⟨?_, ?_⟩
  · change (discCat.singIso _).inv ≫ ((ptSec hmul).singNerveMap ≫ (ptAug hmul).singNerveMap) ≫
      (discCat.singIso _).hom = _
    rw [← KArrowFunctor.singNerveMap_comp, ptSec_comp_ptAug, KArrowFunctor.singNerveMap_id,
      Category.id_comp, Iso.inv_hom_id]
  · have H' := (ptContraction hmul).singHomotopy
    rw [KArrowFunctor.singNerveMap_id, KArrowFunctor.singNerveMap_comp] at H'
    have e : ptBarAug hmul ≫ ptBarSec hmul =
        (ptAug hmul).singNerveMap ≫ (ptSec hmul).singNerveMap := by
      simp only [ptBarAug, ptBarSec, Category.assoc, Iso.hom_inv_id_assoc]
    rw [e]
    exact ⟨H'⟩

end Point

end KBar

end StableAdams.SectionedFibrationClassification

namespace StableAdams.SectionedFibrationClassification

universe u

open CategoryTheory KBar

/-- **Singular contraction of the regular monoid bars** (k-space generality): for a continuous right
action `α` of a monoid `G` (multiplication continuous on `k(G × G)`, action on `k(F × G)`) on a k-space
`F`, the augmentation `diag Sing B(F, G, G) → Sing F`, `(v, g₁, …, g_q, h) ↦ v g₁ ⋯ g_q h`, is a
simplicial homotopy equivalence; and for any topological monoid `H` the augmentation
`diag Sing B(H, H, *) → *` is a simplicial homotopy equivalence. No weak Hausdorffness, inverse
elements, nondegenerate unit or proper realization is used. -/
theorem singular_regular_monoid_bar_contraction_k :
    (∀ {F G : Type u} [TopologicalSpace F] [TopologicalSpace G] [Monoid G] [UCompactlyGeneratedSpace.{u} F]
      (α : KRightAction F G),
      α.barSec ≫ α.barAug = 𝟙 _ ∧ Nonempty (SSet.Homotopy (𝟙 α.regBar.singNerve) (α.barAug ≫ α.barSec))) ∧
    (∀ {H : Type u} [TopologicalSpace H] [Monoid H] (hmul : KContinuous₂ (fun a b : H => a * b)),
      ptBarSec hmul ≫ ptBarAug hmul = 𝟙 _ ∧
        Nonempty (SSet.Homotopy (ptBarAug hmul ≫ ptBarSec hmul) (𝟙 (pointBar hmul).singNerve))) :=
  ⟨fun α => α.barAug_homotopyEquiv, fun hmul => ptBarAug_homotopyEquiv hmul⟩

end StableAdams.SectionedFibrationClassification
