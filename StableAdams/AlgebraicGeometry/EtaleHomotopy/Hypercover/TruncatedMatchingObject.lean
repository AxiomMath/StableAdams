module

public import StableAdams.CategoryTheory.Sites.Hypercover.TruncatedByObjects
public import Mathlib.AlgebraicGeometry.Pullbacks
public import StableAdams.CategoryTheory.Sites.Hypercover.FromSimplicialObject
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Matching objects of truncated simplicial objects of `Sch/X`

For an `n`-truncated simplicial object `V` of `Sch/X`, the terms of its coskeleton
`cosk_n V` carry projections `π_β : (cosk_n V)_m ⟶ V_b` for `β : [b] ⟶ [m]`, `b ≤ n`, which are
jointly monic (the term is the limit over `(Δ/[m])_{≤n}ᵒᵖ`). We record:

* the projections and their naturality;
* joint monicity (`hom_ext_cosk`);
* the projections of the truncated coskeleton unit (`truncCoskUnit_π`): the matching map of an
  `M`-truncated object has components the faces;
* the *degeneracy cone* `cone e : V_b ⟶ (cosk_n V)_{m}` of a map `e : [m] ⟶ [b]` with `b ≤ n`, the
  map whose projections are `V(β ≫ e)`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace TruncMatching

variable {X : Scheme.{u}} {n : ℕ} (V : SimplicialObject.Truncated (Over X) n)

/-- The coskeleton of `V`. -/
abbrev coskV : SimplicialObject (Over X) := (SimplicialObject.Truncated.cosk n).obj V

/-- The counit `(cosk_n V)|_{≤ n} ⟶ V`. -/
abbrev counit : (SimplexCategory.Truncated.inclusion n).op ⋙ coskV V ⟶ V :=
  (SimplexCategory.Truncated.inclusion n).op.ranCounit.app V

/-- The term `V_b` for `b` of length `≤ n`. -/
abbrev tObj {b : SimplexCategory} (hb : b.len ≤ n) : Over X := V.obj (op ⟨b, hb⟩)

/-- The map `V(t) : V_{b'} ⟶ V_b` of `t : b ⟶ b'`. -/
abbrev tMap {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n) (t : b ⟶ b') :
    tObj V hb' ⟶ tObj V hb :=
  V.map (Quiver.Hom.op (ObjectProperty.homMk (X := (⟨b, hb⟩ : SimplexCategory.Truncated n))
    (Y := ⟨b', hb'⟩) t))

lemma tMap_comp {b b' b'' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n)
    (hb'' : b''.len ≤ n) (t : b ⟶ b') (t' : b' ⟶ b'') :
    tMap V hb hb'' (t ≫ t') = tMap V hb' hb'' t' ≫ tMap V hb hb' t := by
  rw [tMap, tMap, tMap, ← V.map_comp]
  rfl

lemma counit_naturality' {a b : SimplexCategory} (ha : a.len ≤ n) (hb : b.len ≤ n) (t : a ⟶ b) :
    (coskV V).map t.op ≫ (counit V).app (op ⟨a, ha⟩) =
      (counit V).app (op ⟨b, hb⟩) ≫ tMap V ha hb t :=
  (counit V).naturality (Quiver.Hom.op (ObjectProperty.homMk
    (X := (⟨a, ha⟩ : SimplexCategory.Truncated n)) (Y := ⟨b, hb⟩) t))

/-- The projection `π_β : (cosk_n V)_m ⟶ V_b`. -/
abbrev π {m b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ m) : (coskV V).obj (op m) ⟶ tObj V hb :=
  (coskV V).map β.op ≫ (counit V).app (op ⟨b, hb⟩)

lemma π_nat {m b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n) (t : b ⟶ b')
    (β : b' ⟶ m) : π V hb (t ≫ β) = π V hb' β ≫ tMap V hb hb' t := by
  rw [π, π, Category.assoc, ← counit_naturality' V hb hb' t, op_comp, Functor.map_comp,
    Category.assoc]

/-- **Joint monicity of the projections.** -/
lemma hom_ext_cosk {T : Over X} {m : SimplexCategory} (f g : T ⟶ (coskV V).obj (op m))
    (h : ∀ (b : SimplexCategory) (hb : b.len ≤ n) (β : b ⟶ m), f ≫ π V hb β = g ≫ π V hb β) :
    f = g := by
  rw [← cancel_mono ((SimplexCategory.Truncated.inclusion n).op.ranObjObjIsoLimit V (op m)).hom]
  refine limit.hom_ext fun j => ?_
  simp only [Category.assoc, Functor.ranObjObjIsoLimit_hom_π]
  obtain ⟨⟨⟨⟩⟩, ⟨⟨b, hb⟩⟩, β⟩ := j
  exact h b hb β.unop

/-- The degeneracy cone `V_b ⟶ (cosk_n V)_m` of `e : [m] ⟶ [b]`. -/
abbrev cone {m b : SimplexCategory} (hb : b.len ≤ n) (e : m ⟶ b) :
    tObj V hb ⟶ (coskV V).obj (op m) :=
  inv ((counit V).app (op ⟨b, hb⟩)) ≫ (coskV V).map e.op

lemma counit_naturality {a b : SimplexCategory} (ha : a.len ≤ n) (hb : b.len ≤ n) (t : a ⟶ b) :
    (coskV V).map t.op ≫ (counit V).app (op ⟨a, ha⟩) =
      (counit V).app (op ⟨b, hb⟩) ≫ tMap V ha hb t :=
  (counit V).naturality (Quiver.Hom.op (ObjectProperty.homMk
    (X := (⟨a, ha⟩ : SimplexCategory.Truncated n)) (Y := ⟨b, hb⟩) t))

@[reassoc]
lemma cone_π {m a b : SimplexCategory} (ha : a.len ≤ n) (hb : b.len ≤ n) (e : m ⟶ b)
    (β : a ⟶ m) : cone V hb e ≫ π V ha β = tMap V ha hb (β ≫ e) := by
  rw [cone, π, Category.assoc, ← Category.assoc ((coskV V).map e.op), ← Functor.map_comp,
    ← op_comp, counit_naturality V ha hb, IsIso.inv_hom_id_assoc]

lemma tMap_cone {m b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n) (e : m ⟶ b)
    (t : b ⟶ b') : tMap V hb hb' t ≫ cone V hb e = cone V hb' (e ≫ t) := by
  refine hom_ext_cosk V _ _ fun a ha β => ?_
  rw [Category.assoc, cone_π, cone_π, ← tMap_comp, Category.assoc]

/-- **Projections of the truncated coskeleton unit**: the matching map of an `M`-truncated
simplicial object has components the faces. -/
lemma truncCoskUnit_π {M : ℕ} (h : n ≤ M) (Y : SimplicialObject.Truncated (Over X) M)
    {m : SimplexCategory} (hm : m.len ≤ M) {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ m) :
    (SimplicialObject.Truncated.truncCoskUnit h Y).app (op ⟨m, hm⟩) ≫
        π ((SimplicialObject.Truncated.trunc (Over X) M n h).obj Y) hb β =
      Y.map (Quiver.Hom.op (ObjectProperty.homMk
        (X := (⟨b, by omega⟩ : SimplexCategory.Truncated M)) (Y := ⟨m, hm⟩) β)) := by
  have hR := SimplicialObject.Truncated.isRightKanExtension_truncation_cosk h
    ((SimplicialObject.Truncated.trunc (Over X) M n h).obj Y)
  have hnat : Y.map (Quiver.Hom.op (ObjectProperty.homMk
        (X := (⟨b, by omega⟩ : SimplexCategory.Truncated M)) (Y := ⟨m, hm⟩) β)) ≫
        (SimplicialObject.Truncated.truncCoskUnit h Y).app (op ⟨b, by omega⟩) =
      (SimplicialObject.Truncated.truncCoskUnit h Y).app (op ⟨m, hm⟩) ≫
        (coskV ((SimplicialObject.Truncated.trunc (Over X) M n h).obj Y)).map β.op :=
    (SimplicialObject.Truncated.truncCoskUnit h Y).naturality _
  have hfac : (SimplicialObject.Truncated.truncCoskUnit h Y).app (op ⟨b, by omega⟩) ≫
      (counit ((SimplicialObject.Truncated.trunc (Over X) M n h).obj Y)).app (op ⟨b, hb⟩) =
        𝟙 _ :=
    Functor.liftOfIsRightKanExtension_fac_app
      (L := (SimplexCategory.Truncated.incl n M h).op)
      (F := (SimplicialObject.Truncated.trunc (Over X) M n h).obj Y)
      (F' := (SimplicialObject.Truncated.cosk n ⋙ SimplicialObject.truncation M).obj
        ((SimplicialObject.Truncated.trunc (Over X) M n h).obj Y))
      (α := (SimplexCategory.Truncated.inclusion n).op.ranCounit.app _) Y (𝟙 _) (op ⟨b, hb⟩)
  refine ((reassoc_of% hnat) ((counit ((SimplicialObject.Truncated.trunc (Over X) M n h).obj
    Y)).app (op ⟨b, hb⟩))).symm.trans ?_
  rw [hfac]
  exact Category.comp_id _

section naturality

variable {V} {V' : SimplicialObject.Truncated (Over X) n} (φ : V ⟶ V')

/-- The map of coskeleta induced by a map of truncated objects. -/
abbrev coskMap : coskV V ⟶ coskV V' := (SimplicialObject.Truncated.cosk n).map φ

@[reassoc]
lemma coskMap_π {m b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ m) :
    (coskMap φ).app (op m) ≫ π V' hb β = π V hb β ≫ φ.app (op ⟨b, hb⟩) := by
  rw [π, π, ← Category.assoc, ← (coskMap φ).naturality, Category.assoc, Category.assoc]
  congr 1
  have h := NatTrans.congr_app ((SimplexCategory.Truncated.inclusion n).op.ranCounit.naturality φ)
    (op ⟨b, hb⟩)
  exact h

lemma tMap_naturality {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n)
    (t : b ⟶ b') : tMap V hb hb' t ≫ φ.app (op ⟨b, hb⟩) =
      φ.app (op ⟨b', hb'⟩) ≫ tMap V' hb hb' t :=
  φ.naturality _

end naturality

/-- The faces of the matching map of a full simplicial object. -/
lemma coskAdj_unit_π (W : SimplicialObject (Over X)) {b : SimplexCategory} (hb : b.len ≤ n)
    (β : b ⟶ ⦋n + 1⦌) :
    ((SimplicialObject.coskAdj n).unit.app W).app (op ⦋n + 1⦌) ≫
        π ((SimplicialObject.truncation n).obj W) hb β = W.map β.op := by
  rw [← SimplicialObject.Truncated.truncCoskUnit_app_eq_coskAdj_unit_app (show n ≤ n + 1 by omega)
    le_rfl W]
  exact truncCoskUnit_π (show n ≤ n + 1 by omega) ((SimplicialObject.truncation (n + 1)).obj W)
    (m := ⦋n + 1⦌) le_rfl hb β

end TruncMatching

end StableAdams.EtaleHomotopyType
