module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

attribute [local instance] Classical.propDecidable

variable {X Y : Pointed.{u}} (a b : X ⟶ Y)

/-- A jointly monic pointed pair has disjoint nonbasepoint images. -/
structure PairImagesDisjoint : Prop where
  left_injective : Function.Injective a.toFun
  right_injective : Function.Injective b.toFun
  cross : ∀ x y, a.toFun x = b.toFun y → x = X.point ∧ y = X.point

/-- Test the two wedge coordinates separately to recover disjointness from
injectivity of the actual latching arrow. -/
theorem pairImagesDisjoint_of_latch {W : Pointed.{u}} (i j : X ⟶ W) (l : W ⟶ Y)
    (r s : W ⟶ X) (hi : ∀ x, r.toFun (i.toFun x) = x)
    (hj : ∀ x, s.toFun (j.toFun x) = x)
    (hij : ∀ x, r.toFun (j.toFun x) = X.point)
    (hji : ∀ x, s.toFun (i.toFun x) = X.point)
    (hl : Function.Injective l.toFun) : PairImagesDisjoint (i ≫ l) (j ≫ l) := by
  constructor
  · intro x y h
    have e := congrArg r.toFun (hl h)
    rwa [hi, hi] at e
  · intro x y h
    have e := congrArg s.toFun (hl h)
    rwa [hj, hj] at e
  · intro x y h
    have er := congrArg r.toFun (hl h)
    have es := congrArg s.toFun (hl h)
    rw [hi, hij] at er
    rw [hj, hji] at es
    exact ⟨er, es.symm⟩

abbrev HasOrigin (y : Y) : Prop := ∃ x : X, a.toFun x = y ∨ b.toFun x = y

abbrev OutsidePairImages := { y : Y // ¬ HasOrigin a b y }

private theorem origin_unique (h : PairImagesDisjoint a b) {y : Y} {x x' : X}
    (hx : a.toFun x = y ∨ b.toFun x = y) (hx' : a.toFun x' = y ∨ b.toFun x' = y) :
    x = x' := by
  rcases hx with ha | hb <;> rcases hx' with ha' | hb'
  · exact h.left_injective (ha.trans ha'.symm)
  · obtain ⟨hx, hx'⟩ := h.cross _ _ (ha.trans hb'.symm)
    exact hx.trans hx'.symm
  · obtain ⟨hx', hx⟩ := h.cross _ _ (ha'.trans hb.symm)
    exact hx.trans hx'.symm
  · exact h.right_injective (hb.trans hb'.symm)

/-- The degreewise coequalizer labels: one label for each common pair
of images and a separate label for each other target point. -/
def degreeCoequalizerPoint : Pointed.{u} :=
  Pointed.of (Sum.inl X.point : X ⊕ OutsidePairImages a b)

private def degreeNormalForm (y : Y) : X ⊕ OutsidePairImages a b :=
  if h : HasOrigin a b y then .inl (Classical.choose h) else .inr ⟨y, h⟩

private theorem degreeNormalForm_origin (h : PairImagesDisjoint a b) {y : Y} {x : X}
    (hx : a.toFun x = y ∨ b.toFun x = y) : degreeNormalForm a b y = .inl x := by
  have hy : HasOrigin a b y := ⟨x, hx⟩
  unfold degreeNormalForm
  rw [dite_eq_left hy]
  exact congrArg Sum.inl (origin_unique a b h (Classical.choose_spec hy) hx)

/-- Projection to the explicit degreewise coequalizer. -/
def degreeCoequalizerProjection (h : PairImagesDisjoint a b) : Y ⟶ degreeCoequalizerPoint a b :=
  ⟨degreeNormalForm a b, degreeNormalForm_origin a b h (Or.inl a.map_point)⟩

theorem degreeCoequalizerProjection_left (h : PairImagesDisjoint a b) (x : X) :
    (degreeCoequalizerProjection a b h).toFun (a.toFun x) = Sum.inl x :=
  degreeNormalForm_origin a b h (Or.inl rfl)

theorem degreeCoequalizerProjection_right (h : PairImagesDisjoint a b) (x : X) :
    (degreeCoequalizerProjection a b h).toFun (b.toFun x) = Sum.inl x :=
  degreeNormalForm_origin a b h (Or.inr rfl)

theorem degreeCoequalizerProjection_outside (h : PairImagesDisjoint a b) (y : OutsidePairImages a b) :
    (degreeCoequalizerProjection a b h).toFun y.val = Sum.inr y := by
  change degreeNormalForm a b y.val = _
  rw [degreeNormalForm, dite_eq_right y.property]

theorem degreeCoequalizerProjection_eq_inl_iff (h : PairImagesDisjoint a b) (y : Y) (x : X) :
    (degreeCoequalizerProjection a b h).toFun y = Sum.inl x ↔
      a.toFun x = y ∨ b.toFun x = y := by
  refine ⟨?_, degreeNormalForm_origin a b h⟩
  intro e
  by_cases hy : HasOrigin a b y
  · obtain ⟨w, hw⟩ := hy
    have ew := degreeNormalForm_origin a b h hw
    have ex : w = x := Sum.inl.inj (ew.symm.trans e)
    exact ex ▸ hw
  · rw [degreeCoequalizerProjection_outside a b h (⟨y, hy⟩ : OutsidePairImages a b)] at e
    contradiction

theorem degreeCoequalizerProjection_eq_inr_iff (h : PairImagesDisjoint a b) (y : Y)
    (z : OutsidePairImages a b) :
    (degreeCoequalizerProjection a b h).toFun y = Sum.inr z ↔ y = z.val := by
  refine ⟨?_, fun e => e ▸ degreeCoequalizerProjection_outside a b h z⟩
  intro e
  by_cases hy : HasOrigin a b y
  · obtain ⟨x, hx⟩ := hy
    have ex := degreeNormalForm_origin a b h hx
    have he : (Sum.inl x : X ⊕ OutsidePairImages a b) = Sum.inr z := ex.symm.trans e
    contradiction
  · rw [degreeCoequalizerProjection_outside a b h (⟨y, hy⟩ : OutsidePairImages a b)] at e
    exact congrArg Subtype.val (Sum.inr.inj e)

/-- The pointed cofork whose target keeps the root label of each component. -/
def degreeCoequalizerCofork (h : PairImagesDisjoint a b) : Cofork a b :=
  Cofork.ofπ (degreeCoequalizerProjection a b h) (by
    apply Pointed.Hom.ext
    funext x
    exact (degreeCoequalizerProjection_left a b h x).trans
      (degreeCoequalizerProjection_right a b h x).symm)

private def degreeCoequalizerDesc (s : Cofork a b) : degreeCoequalizerPoint a b ⟶ s.pt :=
  ⟨Sum.elim (fun x => s.π.toFun (a.toFun x)) (fun y => s.π.toFun y.val),
    (congrArg s.π.toFun a.map_point).trans s.π.map_point⟩

private theorem degreeCoequalizerDesc_fac (h : PairImagesDisjoint a b) (s : Cofork a b) :
    (degreeCoequalizerCofork a b h).π ≫ degreeCoequalizerDesc a b s = s.π := by
  apply Pointed.Hom.ext
  funext y
  change (degreeCoequalizerDesc a b s).toFun ((degreeCoequalizerProjection a b h).toFun y) = s.π.toFun y
  by_cases hy : HasOrigin a b y
  · obtain ⟨x, hx⟩ := hy
    rw [show (degreeCoequalizerProjection a b h).toFun y = .inl x from
      degreeNormalForm_origin a b h hx]
    rcases hx with hl | hr
    · exact congrArg s.π.toFun hl
    · have eq := congrFun (congrArg Pointed.Hom.toFun s.condition) x
      exact eq.trans (congrArg s.π.toFun hr)
  · rw [degreeCoequalizerProjection_outside a b h (⟨y, hy⟩ : OutsidePairImages a b)]
    rfl

/-- The normal forms give the coequalizer in pointed types. -/
def degreeCoequalizerIsColimit (h : PairImagesDisjoint a b) :
    IsColimit (degreeCoequalizerCofork a b h) :=
  Cofork.IsColimit.mk _ (degreeCoequalizerDesc a b) (degreeCoequalizerDesc_fac a b h) (by
    intro s m hm
    apply Pointed.Hom.ext
    funext z
    cases z with
    | inl x =>
      have e := congrFun (congrArg Pointed.Hom.toFun hm) (a.toFun x)
      change m.toFun ((degreeCoequalizerProjection a b h).toFun (a.toFun x)) = _ at e
      rw [degreeCoequalizerProjection_left] at e
      exact e
    | inr y =>
      have e := congrFun (congrArg Pointed.Hom.toFun hm) y.val
      change m.toFun ((degreeCoequalizerProjection a b h).toFun y.val) = _ at e
      rw [degreeCoequalizerProjection_outside] at e
      exact e)

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
