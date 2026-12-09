module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.InternalNerve
public import StableAdams.Topology.Algebra.Monoid.UnitsTopology
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Action categories and their nerves

For a continuous right action of a CGWH monoid `G` on a CGWH space `X`, the action category
has objects `X` and arrows `(x, g) : x → xg`, composed by multiplying labels. It is a category
internal to CGWH spaces, and its `n`-th nerve level is canonically homeomorphic to
`X ×_k Gⁿ`, with vertices `x, xg₁, xg₁g₂, …`.

(WH-free copy for k-spaces: weak Hausdorffness is not assumed.)
-/

open CategoryTheory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

namespace KBar

universe u

/-- A right action of a monoid. -/
structure RightAction (X G : Type u) [Monoid G] where
  act : X → G → X
  act_one : ∀ x, act x 1 = x
  act_mul : ∀ x g h, act x (g * h) = act (act x g) h

variable {X G : Type u} [TopologicalSpace X] [TopologicalSpace G] [Monoid G]

/-- Hypotheses making `X` with a right `G`-action into compactly generated action data:
multiplication and action are continuous on the `k`-ified products. No weak Hausdorff condition is
included. -/
structure KRightAction (X G : Type u) [TopologicalSpace X] [TopologicalSpace G] [Monoid G]
    extends RightAction X G where
  continuous_mul : KContinuous₂ (fun g h : G => g * h)
  continuous_act : Continuous fun p : KSpace (X × G) => act (show X × G from p).1 (show X × G from p).2

namespace KRightAction

variable (α : KRightAction X G)

section ActionCat

variable [UCompactlyGeneratedSpace.{u} X]

/-- The action category `X ⋊ G` as an internal category in CGWH spaces. -/
def actionCat : KArrowCat.{u} where
  Ob := X
  Mor := KSpace (X × G)
  src p := (show X × G from p).1
  tgt p := α.act (show X × G from p).1 (show X × G from p).2
  ident x := show X × G from (x, 1)
  comp f g _ := show X × G from ((show X × G from f).1, (show X × G from f).2 * (show X × G from g).2)
  src_ident _ := rfl
  tgt_ident x := α.act_one x
  src_comp _ _ _ := rfl
  tgt_comp f g h := by
    change α.act _ (_ * _) = _
    rw [α.act_mul]; exact congrArg (fun y => α.act y _) h
  ident_comp f := by
    change (((show X × G from f).1, 1 * (show X × G from f).2) : X × G) = f
    rw [one_mul]; rfl
  comp_ident f := by
    change (((show X × G from f).1, (show X × G from f).2 * 1) : X × G) = f
    rw [mul_one]; rfl
  assoc f g k _ _ := by
    change (((show X × G from f).1, _ * _ * _) : X × G) = ((show X × G from f).1, _ * (_ * _))
    rw [mul_assoc]
  topOb := inferInstance
  topMor := inferInstance
  cgOb := inferInstance
  cgMor := inferInstance
  continuous_src := continuous_fst.comp continuous_kspace_val
  continuous_tgt := α.continuous_act
  continuous_ident := by
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (X × G) _).1
      (continuous_id.prodMk continuous_const)
  continuous_comp := by
    let D := {p : KSpace (X × G) × KSpace (X × G) //
      α.act (show X × G from p.1).1 (show X × G from p.1).2 = (show X × G from p.2).1}
    change Continuous fun q : KSpace D => (show KSpace (X × G) from
      ((show X × G from (show D from q).1.1).1,
        (show X × G from (show D from q).1.1).2 * (show X × G from (show D from q).1.2).2))
    have hval : Continuous fun q : KSpace D => (show D from q) := continuous_kspace_val
    have hfst : Continuous fun q : KSpace D => (show X × G from (show D from q).1.1) :=
      continuous_kspace_val.comp ((continuous_fst.comp continuous_subtype_val).comp hval)
    have hsnd : Continuous fun q : KSpace D => (show X × G from (show D from q).1.2) :=
      continuous_kspace_val.comp ((continuous_snd.comp continuous_subtype_val).comp hval)
    have hGG : Continuous fun q : KSpace D => (show KSpace (G × G) from
        ((show X × G from (show D from q).1.1).2, (show X × G from (show D from q).1.2).2)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace D) (G × G) _).1
        ((continuous_snd.comp hfst).prodMk (continuous_snd.comp hsnd))
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace D) (X × G) _).1
      ((continuous_fst.comp hfst).prodMk (α.continuous_mul.comp hGG))

/-! ### Nerve levels of the action category -/

/-- Partial products `g₁ ⋯ gᵢ` of a label sequence. -/
def pprod {n : ℕ} (g : Fin n → G) (i : Fin (n + 1)) : G :=
  (List.ofFn fun j : Fin i => g ⟨j, by omega⟩).prod

lemma pprod_zero {n : ℕ} (g : Fin n → G) : pprod g 0 = 1 := by
  simp [pprod]

lemma pprod_succ {n : ℕ} (g : Fin n → G) (i : Fin n) :
    pprod g i.succ = pprod g i.castSucc * g i := by
  simp only [pprod, Fin.val_succ, Fin.val_castSucc]
  rw [List.ofFn_succ', List.prod_concat]
  rfl

/-- The vertices `x, xg₁, xg₁g₂, …` of the string attached to `(x, g)`. -/
def vertex {n : ℕ} (x : X) (g : Fin n → G) (i : Fin (n + 1)) : X := α.act x (pprod g i)

lemma act_vertex {n : ℕ} (x : X) (g : Fin n → G) (i : Fin n) :
    α.act (α.vertex x g i.castSucc) (g i) = α.vertex x g i.succ := by
  simp only [vertex, pprod_succ, α.act_mul]

/-- The arrow `(xg₁⋯gᵢ, gᵢ₊₁)`. -/
def toLevelArrow {n : ℕ} (p : X × (Fin n → G)) (i : Fin n) :
    @Quiver.Hom α.actionCat.Obj _ (α.vertex p.1 p.2 i.castSucc) (α.vertex p.1 p.2 i.succ) :=
  ⟨(show X × G from (α.vertex p.1 p.2 i.castSucc, p.2 i)), rfl, α.act_vertex _ _ i⟩

/-- The string of arrows `(x, g₁), (xg₁, g₂), …`. -/
noncomputable def toLevel {n : ℕ} (p : X × (Fin n → G)) : α.actionCat.Level n :=
  ComposableArrows.mkOfObjOfMapSucc (fun i => (α.vertex p.1 p.2 i : α.actionCat.Obj))
    (α.toLevelArrow p)

lemma toLevel_map'_succ {n : ℕ} (p : X × (Fin n → G)) (i : Fin n) :
    (((α.toLevel p).map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      show X × G from (α.vertex p.1 p.2 i.castSucc, p.2 i) :=
  congrArg (fun f => ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    (ComposableArrows.mkOfObjOfMapSucc_map_succ _ (α.toLevelArrow p) i i.2)

/-- The first vertex and the labels of a string. -/
def ofLevel {n : ℕ} (F : α.actionCat.Level n) : X × (Fin n → G) :=
  (F.obj 0, fun i => (show X × G from ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2)

lemma ofLevel_toLevel {n : ℕ} (p : X × (Fin n → G)) : α.ofLevel (α.toLevel p) = p := by
  obtain ⟨x, g⟩ := p
  refine Prod.ext ?_ (funext fun i => ?_)
  · change α.act x (pprod g 0) = x
    rw [pprod_zero, α.act_one]
  · change (show X × G from (((α.toLevel (x, g)).map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2 = g i
    rw [toLevel_map'_succ]

lemma src_arrow {n : ℕ} (F : α.actionCat.Level n) (i : Fin n) :
    (show X × G from ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).1 = F.obj i.castSucc :=
  ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq

lemma tgt_arrow {n : ℕ} (F : α.actionCat.Level n) (i : Fin n) :
    α.act (show X × G from ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).1
      (show X × G from ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2 = F.obj i.succ :=
  ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq

lemma vertex_ofLevel {n : ℕ} (F : α.actionCat.Level n) :
    ∀ i, α.vertex (α.ofLevel F).1 (α.ofLevel F).2 i = F.obj i := by
  refine Fin.induction ?_ (fun j ih => ?_)
  · change α.act _ (pprod _ 0) = _
    rw [pprod_zero, α.act_one]; rfl
  · rw [← α.act_vertex, ih, ← tgt_arrow, src_arrow]
    rfl

lemma toLevel_ofLevel {n : ℕ} (F : α.actionCat.Level n) : α.toLevel (α.ofLevel F) = F := by
  refine ComposableArrows.ext (fun i => show @Eq α.actionCat.Obj ((α.toLevel (α.ofLevel F)).obj i) (F.obj i)
    from α.vertex_ofLevel F i) (fun i hi => ArrowCat.hom_ext ?_)
  rw [ArrowCat.eqToHom_comp_comp_eqToHom_val, toLevel_map'_succ (i := ⟨i, hi⟩)]
  refine Prod.ext ?_ rfl
  change α.vertex _ _ (Fin.castSucc ⟨i, hi⟩) = _
  rw [α.vertex_ofLevel F, ← src_arrow α F ⟨i, hi⟩]

include α in
omit [UCompactlyGeneratedSpace.{u} X] in
lemma continuous_pprod {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T] {n : ℕ}
    {h : T → Fin n → G} (hh : Continuous h) : ∀ i : Fin (n + 1), Continuous fun t => pprod (h t) i := by
  refine Fin.induction ?_ (fun j ih => ?_)
  · simp only [pprod_zero]; exact continuous_const
  · simp only [pprod_succ]
    have hGG : Continuous fun t => (show KSpace (G × G) from (pprod (h t) j.castSucc, h t j)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (G × G) _).1
        (ih.prodMk ((continuous_apply j).comp hh))
    exact Continuous.comp α.continuous_mul hGG

omit [UCompactlyGeneratedSpace.{u} X] in
lemma continuous_vertex {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T] {n : ℕ}
    {x : T → X} {h : T → Fin n → G} (hx : Continuous x) (hh : Continuous h) (i : Fin (n + 1)) :
    Continuous fun t => α.vertex (x t) (h t) i := by
  have hXG : Continuous fun t => (show KSpace (X × G) from (x t, pprod (h t) i)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (X × G) _).1
      (hx.prodMk (α.continuous_pprod hh i))
  exact α.continuous_act.comp hXG

theorem continuous_toLevel {n : ℕ} :
    Continuous fun p : KSpace (X × (Fin n → G)) => α.toLevel (show X × (Fin n → G) from p) := by
  have hx : Continuous fun p : KSpace (X × (Fin n → G)) => (show X × (Fin n → G) from p).1 :=
    continuous_fst.comp continuous_kspace_val
  have hh : Continuous fun p : KSpace (X × (Fin n → G)) => (show X × (Fin n → G) from p).2 :=
    continuous_snd.comp continuous_kspace_val
  rw [KArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun i => α.continuous_vertex hx hh i).prodMk (continuous_pi fun i => ?_)
  have : (fun p : KSpace (X × (Fin n → G)) =>
      ((((α.toLevel (show X × (Fin n → G) from p)).map' i (i + 1)) : _ ⟶ _) : ArrowCat.Hom _ _ _).val) =
      fun p => show KSpace (X × G) from
        (α.vertex (show X × (Fin n → G) from p).1 (show X × (Fin n → G) from p).2 i.castSucc,
          (show X × (Fin n → G) from p).2 i) := by
    funext p; exact α.toLevel_map'_succ _ i
  change Continuous fun p : KSpace (X × (Fin n → G)) =>
      ((((α.toLevel (show X × (Fin n → G) from p)).map' i (i + 1)) : _ ⟶ _) : ArrowCat.Hom _ _ _).val
  rw [this]
  exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (X × G) _).1
    ((α.continuous_vertex hx hh _).prodMk ((continuous_apply i).comp hh))

theorem continuous_ofLevel {n : ℕ} :
    Continuous fun F : α.actionCat.Level n => (show KSpace (X × (Fin n → G)) from α.ofLevel F) := by
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (X × (Fin n → G)) _).1 ?_
  refine (KArrowCat.continuous_obj (A := α.actionCat) 0).prodMk (continuous_pi fun i => ?_)
  exact continuous_snd.comp (continuous_kspace_val.comp
    (KArrowCat.continuous_arr (A := α.actionCat) 1 _ _ _ rfl))

/-- **Action-category nerve.** The `n`-th level of the nerve of `X ⋊ G` is canonically
homeomorphic to `X ×_k Gⁿ`. -/
noncomputable def levelHomeomorph (n : ℕ) : α.actionCat.Level n ≃ₜ KSpace (X × (Fin n → G)) where
  toFun F := α.ofLevel F
  invFun p := α.toLevel p
  left_inv := α.toLevel_ofLevel
  right_inv := α.ofLevel_toLevel
  continuous_toFun := α.continuous_ofLevel
  continuous_invFun := α.continuous_toLevel

end ActionCat

end KRightAction

end KBar

end StableAdams.SectionedFibrationClassification
