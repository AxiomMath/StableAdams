module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.ActionNerve
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# The two-sided simplicial bar construction

For a continuous right action of `G` on `X` and a compatible continuous left action on `Y`, the
two-sided category has objects `X × Y` and arrows `(x, g, y) : (x, g y) → (x g, y)`, composed by
multiplying labels. It is a category internal to CGWH spaces, and its `n`-th nerve level is
canonically homeomorphic to `X ×_k Gⁿ ×_k Y`: the string of `(x, g₁, …, gₙ, y)` has vertices
`(x g₁ ⋯ gᵢ, g_{i+1} ⋯ gₙ y)`.

(WH-free copy for k-spaces: weak Hausdorffness is not assumed.)
-/

open CategoryTheory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

namespace KBar

universe u

/-- A continuous left action of a monoid on a CGWH space. -/
structure KLeftAction (G Y : Type u) [TopologicalSpace G] [TopologicalSpace Y] [Monoid G] where
  act : G → Y → Y
  one_act : ∀ y, act 1 y = y
  mul_act : ∀ g h y, act (g * h) y = act g (act h y)
  continuous_act : Continuous fun p : KSpace (G × Y) => act (show G × Y from p).1 (show G × Y from p).2

namespace KRightAction

variable {X G Y : Type u} [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [Monoid G]
  (α : KRightAction X G) (β : KLeftAction G Y)

/-- **The two-sided category**: objects `X × Y`, arrows `(x, g, y) : (x, g y) → (x g, y)`. -/
def twoSidedCat : KArrowCat.{u} where
  Ob := KSpace (X × Y)
  Mor := KSpace (X × (G × Y))
  src m := show X × Y from ((show X × (G × Y) from m).1,
    β.act (show X × (G × Y) from m).2.1 (show X × (G × Y) from m).2.2)
  tgt m := show X × Y from (α.act (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1,
    (show X × (G × Y) from m).2.2)
  ident o := show X × (G × Y) from ((show X × Y from o).1, 1, (show X × Y from o).2)
  comp f g _ := show X × (G × Y) from ((show X × (G × Y) from f).1,
    (show X × (G × Y) from f).2.1 * (show X × (G × Y) from g).2.1, (show X × (G × Y) from g).2.2)
  src_ident o := by
    change (((show X × Y from o).1, β.act 1 (show X × Y from o).2) : X × Y) = o
    rw [β.one_act]; rfl
  tgt_ident o := by
    change ((α.act (show X × Y from o).1 1, (show X × Y from o).2) : X × Y) = o
    rw [α.act_one]; rfl
  src_comp f g h := by
    have h2 := congrArg (fun o : X × Y => o.2) h
    change (((show X × (G × Y) from f).1, β.act (_ * _) _) : X × Y) = (_, β.act _ _)
    simp only at h2
    rw [β.mul_act, ← h2]
  tgt_comp f g h := by
    have h1 := congrArg (fun o : X × Y => o.1) h
    change ((α.act (show X × (G × Y) from f).1 (_ * _), _) : X × Y) = (α.act _ _, _)
    simp only at h1
    rw [α.act_mul, h1]
  ident_comp f := by
    change (((show X × (G × Y) from f).1, 1 * (show X × (G × Y) from f).2.1,
      (show X × (G × Y) from f).2.2) : X × (G × Y)) = f
    rw [one_mul]; rfl
  comp_ident f := by
    change (((show X × (G × Y) from f).1, (show X × (G × Y) from f).2.1 * 1,
      (show X × (G × Y) from f).2.2) : X × (G × Y)) = f
    rw [mul_one]; rfl
  assoc f g k _ _ := by
    change (((show X × (G × Y) from f).1, _ * _ * _, _) : X × (G × Y)) = (_, _ * (_ * _), _)
    rw [mul_assoc]
  topOb := inferInstance
  topMor := inferInstance
  cgOb := inferInstance
  cgMor := inferInstance
  continuous_src := by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (X × Y) _).1 ?_
    have hm : Continuous fun m : KSpace (X × (G × Y)) => (show X × (G × Y) from m) := continuous_kspace_val
    have hGY : Continuous fun m : KSpace (X × (G × Y)) => (show KSpace (G × Y) from
        ((show X × (G × Y) from m).2.1, (show X × (G × Y) from m).2.2)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (G × Y) _).1
        ((continuous_fst.comp (continuous_snd.comp hm)).prodMk (continuous_snd.comp (continuous_snd.comp hm)))
    exact (continuous_fst.comp hm).prodMk (β.continuous_act.comp hGY)
  continuous_tgt := by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (X × Y) _).1 ?_
    have hm : Continuous fun m : KSpace (X × (G × Y)) => (show X × (G × Y) from m) := continuous_kspace_val
    have hXG : Continuous fun m : KSpace (X × (G × Y)) => (show KSpace (X × G) from
        ((show X × (G × Y) from m).1, (show X × (G × Y) from m).2.1)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (X × G) _).1
        ((continuous_fst.comp hm).prodMk (continuous_fst.comp (continuous_snd.comp hm)))
    exact (α.continuous_act.comp hXG).prodMk (continuous_snd.comp (continuous_snd.comp hm))
  continuous_ident := by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (X × (G × Y)) _).1 ?_
    have ho : Continuous fun o : KSpace (X × Y) => (show X × Y from o) := continuous_kspace_val
    exact (continuous_fst.comp ho).prodMk (continuous_const.prodMk (continuous_snd.comp ho))
  continuous_comp := by
    let D := {p : KSpace (X × (G × Y)) × KSpace (X × (G × Y)) //
      (show X × Y from (α.act (show X × (G × Y) from p.1).1 (show X × (G × Y) from p.1).2.1,
        (show X × (G × Y) from p.1).2.2)) =
      ((show X × (G × Y) from p.2).1, β.act (show X × (G × Y) from p.2).2.1 (show X × (G × Y) from p.2).2.2)}
    change Continuous fun q : KSpace D => (show KSpace (X × (G × Y)) from
      ((show X × (G × Y) from (show D from q).1.1).1,
        (show X × (G × Y) from (show D from q).1.1).2.1 * (show X × (G × Y) from (show D from q).1.2).2.1,
        (show X × (G × Y) from (show D from q).1.2).2.2))
    have hval : Continuous fun q : KSpace D => (show D from q) := continuous_kspace_val
    have hfst : Continuous fun q : KSpace D => (show X × (G × Y) from (show D from q).1.1) :=
      continuous_kspace_val.comp ((continuous_fst.comp continuous_subtype_val).comp hval)
    have hsnd : Continuous fun q : KSpace D => (show X × (G × Y) from (show D from q).1.2) :=
      continuous_kspace_val.comp ((continuous_snd.comp continuous_subtype_val).comp hval)
    have hGG : Continuous fun q : KSpace D => (show KSpace (G × G) from
        ((show X × (G × Y) from (show D from q).1.1).2.1, (show X × (G × Y) from (show D from q).1.2).2.1)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace D) (G × G) _).1
        ((continuous_fst.comp (continuous_snd.comp hfst)).prodMk (continuous_fst.comp (continuous_snd.comp hsnd)))
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace D) (X × (G × Y)) _).1
      ((continuous_fst.comp hfst).prodMk ((α.continuous_mul.comp hGG).prodMk
        (continuous_snd.comp (continuous_snd.comp hsnd))))

/-! ### Levels of the two-sided bar -/

/-- Suffix products `g_{i+1} ⋯ gₙ`. -/
def spprod {n : ℕ} (g : Fin n → G) (i : Fin (n + 1)) : G :=
  (List.ofFn fun j : Fin (n - i) => g ⟨i + j, by omega⟩).prod

lemma spprod_last {n : ℕ} (g : Fin n → G) : spprod g (Fin.last n) = 1 := by
  simp [spprod]

lemma spprod_castSucc {n : ℕ} (g : Fin n → G) (i : Fin n) :
    spprod g i.castSucc = g i * spprod g i.succ := by
  unfold spprod
  have e : n - (i.castSucc : ℕ) = n - (i.succ : ℕ) + 1 := by
    change n - (i : ℕ) = n - ((i : ℕ) + 1) + 1; omega
  rw [List.ofFn_congr e, List.ofFn_succ, List.prod_cons]
  congr 1
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => congrArg g (Fin.ext ?_)))
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_cast]
  omega

/-- The vertices `(x g₁ ⋯ gᵢ, g_{i+1} ⋯ gₙ y)`. -/
def tvertex {n : ℕ} (x : X) (g : Fin n → G) (y : Y) (i : Fin (n + 1)) : X × Y :=
  (α.act x (pprod g i), β.act (spprod g i) y)

/-- The arrow `(x g₁ ⋯ gᵢ, g_{i+1}, g_{i+2} ⋯ gₙ y)`. -/
def toLevelArrow₂ {n : ℕ} (p : X × (Fin n → G) × Y) (i : Fin n) :
    @Quiver.Hom (α.twoSidedCat β).Obj _ (α.tvertex β p.1 p.2.1 p.2.2 i.castSucc : (α.twoSidedCat β).Obj)
      (α.tvertex β p.1 p.2.1 p.2.2 i.succ : (α.twoSidedCat β).Obj) :=
  ⟨show X × (G × Y) from (α.act p.1 (pprod p.2.1 i.castSucc), p.2.1 i, β.act (spprod p.2.1 i.succ) p.2.2),
    by
      change ((α.act p.1 (pprod p.2.1 i.castSucc), β.act (p.2.1 i) (β.act (spprod p.2.1 i.succ) p.2.2)) :
        X × Y) = (_, β.act (spprod p.2.1 i.castSucc) p.2.2)
      rw [spprod_castSucc, β.mul_act],
    by
      change ((α.act (α.act p.1 (pprod p.2.1 i.castSucc)) (p.2.1 i), β.act (spprod p.2.1 i.succ) p.2.2) :
        X × Y) = (α.act p.1 (pprod p.2.1 i.succ), _)
      rw [pprod_succ, α.act_mul]⟩

/-- The string attached to `(x, g, y)`. -/
noncomputable def toLevel₂ {n : ℕ} (p : X × (Fin n → G) × Y) : (α.twoSidedCat β).Level n :=
  ComposableArrows.mkOfObjOfMapSucc
    (fun i => (α.tvertex β p.1 p.2.1 p.2.2 i : (α.twoSidedCat β).Obj))
    (α.toLevelArrow₂ β p)

lemma toLevel₂_map'_succ {n : ℕ} (p : X × (Fin n → G) × Y) (i : Fin n) :
    (((α.toLevel₂ β p).map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      show X × (G × Y) from (α.act p.1 (pprod p.2.1 i.castSucc), p.2.1 i, β.act (spprod p.2.1 i.succ) p.2.2) := by
  unfold toLevel₂
  exact congrArg (fun f => ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    (ComposableArrows.mkOfObjOfMapSucc_map_succ _ (α.toLevelArrow₂ β p) i i.2)

/-- The coordinates `(x, g, y)` of a string. -/
def ofLevel₂ {n : ℕ} (F : (α.twoSidedCat β).Level n) : X × (Fin n → G) × Y :=
  ((show X × Y from F.obj 0).1,
    fun i => (show X × (G × Y) from ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2.1,
    (show X × Y from F.obj (Fin.last n)).2)

lemma ofLevel₂_toLevel₂ {n : ℕ} (p : X × (Fin n → G) × Y) : α.ofLevel₂ β (α.toLevel₂ β p) = p := by
  obtain ⟨x, g, y⟩ := p
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_)
  · change α.act x (pprod g 0) = x
    rw [pprod_zero, α.act_one]
  · change (show X × (G × Y) from (((α.toLevel₂ β (x, g, y)).map' i (i + 1) : _ ⟶ _) :
      ArrowCat.Hom _ _ _).val).2.1 = g i
    rw [toLevel₂_map'_succ]
  · change β.act (spprod g (Fin.last n)) y = y
    rw [spprod_last, β.one_act]

lemma src_arrow₂ {n : ℕ} (F : (α.twoSidedCat β).Level n) (i : Fin n) :
    (((show X × (G × Y) from ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).1,
      β.act (show X × (G × Y) from ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2.1
        (show X × (G × Y) from ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2.2) : X × Y) =
      show X × Y from F.obj i.castSucc :=
  ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq

lemma tgt_arrow₂ {n : ℕ} (F : (α.twoSidedCat β).Level n) (i : Fin n) :
    ((α.act (show X × (G × Y) from ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).1
        (show X × (G × Y) from ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2.1,
      (show X × (G × Y) from ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2.2) : X × Y) =
      show X × Y from F.obj i.succ :=
  ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq

lemma tvertex_ofLevel₂_fst {n : ℕ} (F : (α.twoSidedCat β).Level n) :
    ∀ i, (α.tvertex β (α.ofLevel₂ β F).1 (α.ofLevel₂ β F).2.1 (α.ofLevel₂ β F).2.2 i).1 =
      (show X × Y from F.obj i).1 := by
  refine Fin.induction ?_ (fun j ih => ?_)
  · change α.act _ (pprod _ 0) = _
    rw [pprod_zero, α.act_one]; rfl
  · change α.act _ (pprod _ j.succ) = _
    rw [pprod_succ, α.act_mul]
    have h1 := congrArg Prod.fst (α.src_arrow₂ β F j)
    have h2 := congrArg Prod.fst (α.tgt_arrow₂ β F j)
    simp only at h1 h2
    change α.act (α.act _ (pprod _ j.castSucc)) _ = _
    rw [show α.act (α.ofLevel₂ β F).1 (pprod (α.ofLevel₂ β F).2.1 j.castSucc) = _ from ih, ← h1]
    exact h2

lemma tvertex_ofLevel₂_snd {n : ℕ} (F : (α.twoSidedCat β).Level n) :
    ∀ i, (α.tvertex β (α.ofLevel₂ β F).1 (α.ofLevel₂ β F).2.1 (α.ofLevel₂ β F).2.2 i).2 =
      (show X × Y from F.obj i).2 := by
  refine Fin.reverseInduction ?_ (fun j ih => ?_)
  · change β.act (spprod _ (Fin.last n)) _ = _
    rw [spprod_last, β.one_act]; rfl
  · change β.act (spprod _ j.castSucc) _ = _
    rw [spprod_castSucc, β.mul_act]
    have h1 := congrArg Prod.snd (α.src_arrow₂ β F j)
    have h2 := congrArg Prod.snd (α.tgt_arrow₂ β F j)
    simp only at h1 h2
    change β.act _ (β.act (spprod _ j.succ) _) = _
    rw [show β.act (spprod (α.ofLevel₂ β F).2.1 j.succ) (α.ofLevel₂ β F).2.2 = _ from ih, ← h2]
    exact h1

lemma toLevel₂_ofLevel₂ {n : ℕ} (F : (α.twoSidedCat β).Level n) : α.toLevel₂ β (α.ofLevel₂ β F) = F := by
  refine ComposableArrows.ext (fun i => show @Eq (α.twoSidedCat β).Obj ((α.toLevel₂ β (α.ofLevel₂ β F)).obj i)
    (F.obj i) from Prod.ext (α.tvertex_ofLevel₂_fst β F i) (α.tvertex_ofLevel₂_snd β F i))
    (fun i hi => ArrowCat.hom_ext ?_)
  rw [ArrowCat.eqToHom_comp_comp_eqToHom_val, toLevel₂_map'_succ (i := ⟨i, hi⟩)]
  have h1 := congrArg Prod.fst (α.src_arrow₂ β F ⟨i, hi⟩)
  have h2 := congrArg Prod.snd (α.tgt_arrow₂ β F ⟨i, hi⟩)
  simp only at h1 h2
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · exact (α.tvertex_ofLevel₂_fst β F _).trans h1.symm
  · exact (α.tvertex_ofLevel₂_snd β F _).trans h2.symm

/-- The label of the arrow from vertex `i` to vertex `j` of a two-sided string. -/
def label₂ {n : ℕ} (F : (α.twoSidedCat β).Level n) (i j : Fin (n + 1)) (h : i ≤ j) : G :=
  (show X × (G × Y) from ((F.map (homOfLE h) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2.1

/-- **The bar operator formula for the two-sided bar**. -/
theorem ofLevel₂_levelMap {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (p : X × (Fin n → G) × Y) :
    α.ofLevel₂ β ((α.twoSidedCat β).levelMap θ (α.toLevel₂ β p)) =
      ((α.tvertex β p.1 p.2.1 p.2.2 (θ.toOrderHom 0)).1,
        fun k => α.label₂ β (α.toLevel₂ β p) (θ.toOrderHom k.castSucc) (θ.toOrderHom k.succ)
          (θ.toOrderHom.monotone (Fin.castSucc_le_succ k)),
        (α.tvertex β p.1 p.2.1 p.2.2 (θ.toOrderHom (Fin.last m))).2) := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  exact congrArg (fun φ => (show X × (G × Y) from ((((α.toLevel₂ β p).map φ) : _ ⟶ _) :
    ArrowCat.Hom _ _ _).val).2.1) (Subsingleton.elim _ _)

/-! ### Continuity and the level homeomorphism -/

include α in
lemma continuous_spprod {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T] {n : ℕ}
    {h : T → Fin n → G} (hh : Continuous h) : ∀ i : Fin (n + 1), Continuous fun t => spprod (h t) i := by
  refine Fin.reverseInduction ?_ (fun j ih => ?_)
  · simp only [spprod_last]; exact continuous_const
  · simp only [spprod_castSucc]
    have hGG : Continuous fun t => (show KSpace (G × G) from (h t j, spprod (h t) j.succ)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (G × G) _).1 (((continuous_apply j).comp hh).prodMk ih)
    exact Continuous.comp α.continuous_mul hGG

lemma continuous_tvertex {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T] {n : ℕ}
    {x : T → X} {h : T → Fin n → G} {y : T → Y} (hx : Continuous x) (hh : Continuous h) (hy : Continuous y)
    (i : Fin (n + 1)) : Continuous fun t => (show KSpace (X × Y) from α.tvertex β (x t) (h t) (y t) i) := by
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (X × Y) _).1 ?_
  refine (α.continuous_vertex hx hh i).prodMk ?_
  have hGY : Continuous fun t => (show KSpace (G × Y) from (spprod (h t) i, y t)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (G × Y) _).1 ((α.continuous_spprod hh i).prodMk hy)
  exact β.continuous_act.comp hGY

theorem continuous_toLevel₂ {n : ℕ} :
    Continuous fun p : KSpace (X × (Fin n → G) × Y) => α.toLevel₂ β (show X × (Fin n → G) × Y from p) := by
  have hp : Continuous fun p : KSpace (X × (Fin n → G) × Y) => (show X × (Fin n → G) × Y from p) :=
    continuous_kspace_val
  have hx := continuous_fst.comp hp
  have hh := continuous_fst.comp (continuous_snd.comp hp)
  have hy := continuous_snd.comp (continuous_snd.comp hp)
  rw [KArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun i => α.continuous_tvertex β hx hh hy i).prodMk (continuous_pi fun i => ?_)
  have : (fun p : KSpace (X × (Fin n → G) × Y) =>
      ((((α.toLevel₂ β (show X × (Fin n → G) × Y from p)).map' i (i + 1)) : _ ⟶ _) : ArrowCat.Hom _ _ _).val) =
      fun p => show KSpace (X × (G × Y)) from
        (α.act (show X × (Fin n → G) × Y from p).1 (pprod (show X × (Fin n → G) × Y from p).2.1 i.castSucc),
          (show X × (Fin n → G) × Y from p).2.1 i,
          β.act (spprod (show X × (Fin n → G) × Y from p).2.1 i.succ) (show X × (Fin n → G) × Y from p).2.2) := by
    funext p; exact α.toLevel₂_map'_succ β _ i
  change Continuous fun p : KSpace (X × (Fin n → G) × Y) =>
      ((((α.toLevel₂ β (show X × (Fin n → G) × Y from p)).map' i (i + 1)) : _ ⟶ _) : ArrowCat.Hom _ _ _).val
  rw [this]
  have hGY : Continuous fun p : KSpace (X × (Fin n → G) × Y) => (show KSpace (G × Y) from
      (spprod (show X × (Fin n → G) × Y from p).2.1 i.succ, (show X × (Fin n → G) × Y from p).2.2)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (G × Y) _).1 ((α.continuous_spprod hh _).prodMk hy)
  exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (X × (G × Y)) _).1
    ((α.continuous_vertex hx hh _).prodMk (((continuous_apply i).comp hh).prodMk (β.continuous_act.comp hGY)))

theorem continuous_ofLevel₂ {n : ℕ} :
    Continuous fun F : (α.twoSidedCat β).Level n =>
      (show KSpace (X × (Fin n → G) × Y) from α.ofLevel₂ β F) := by
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (X × (Fin n → G) × Y) _).1 ?_
  have h0 := KArrowCat.continuous_obj (A := α.twoSidedCat β) (n := n) 0
  have hl := KArrowCat.continuous_obj (A := α.twoSidedCat β) (n := n) (Fin.last n)
  refine (continuous_fst.comp (continuous_kspace_val.comp h0)).prodMk
    ((continuous_pi fun i => ?_).prodMk (continuous_snd.comp (continuous_kspace_val.comp hl)))
  exact continuous_fst.comp (continuous_snd.comp (continuous_kspace_val.comp
    (KArrowCat.continuous_arr (A := α.twoSidedCat β) 1 _ _ _ rfl)))

/-- **The two-sided bar**: the `n`-th level of the nerve of the two-sided category is canonically
homeomorphic to `X ×_k Gⁿ ×_k Y`. -/
noncomputable def levelHomeomorph₂ (n : ℕ) :
    (α.twoSidedCat β).Level n ≃ₜ KSpace (X × (Fin n → G) × Y) where
  toFun F := α.ofLevel₂ β F
  invFun p := α.toLevel₂ β p
  left_inv := α.toLevel₂_ofLevel₂ β
  right_inv := α.ofLevel₂_toLevel₂ β
  continuous_toFun := α.continuous_ofLevel₂ β
  continuous_invFun := α.continuous_toLevel₂ β

end KRightAction

end KBar

end StableAdams.SectionedFibrationClassification
