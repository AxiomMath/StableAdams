module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# One stage of free Kan filling

For a simplicial set `Y`, a horn label is a horn `a : Λ[n+1, i] → Y` (`n + 1 ≥ 1`, every `i`). The stage `St Y` has
as `m`-simplices the old simplices of `Y` and the pairs `(a, t)` of a label and an `m`-simplex `t` of `Δ[n+1]` not
in the horn; restriction of `(a, t)` is `a(t θ)` if `t θ` lies in the horn, else `(a, t θ)`. This is the pushout of
the coproduct of all labelled horns along the labels (in its set normal form). The inclusion `Y → St Y` is a
monomorphism with the left lifting property against every Kan fibration, and every labelled horn is filled by the
attached simplex `fill a`. A map `Y → Y'` acts on labels by postcomposition.
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet

/-- A horn label in `Y`: a horn `Λ[n+1, i] → Y`. -/
structure Lab (Y : SSet.{u}) : Type u where
  n : ℕ
  i : Fin (n + 2)
  a : (Λ[n + 1, i] : SSet.{u}) ⟶ Y

/-- New simplices: a label and a simplex of `Δ[n+1]` outside the horn. -/
def NewS (Y : SSet.{u}) (U : SimplexCategoryᵒᵖ) : Type u :=
  Σ l : Lab Y, {t : (Δ[l.n + 1] : SSet.{u}).obj U // t ∉ (horn.{u} (l.n + 1) l.i).obj U}

variable {Y : SSet.{u}}

open scoped Classical in
/-- The value of a labelled simplex `s` of `Δ[n+1]`: the old simplex `a(s)` if `s` is in the horn, else `(a, s)`. -/
noncomputable def val (l : Lab Y) {V : SimplexCategoryᵒᵖ} (s : (Δ[l.n + 1] : SSet.{u}).obj V) : Y.obj V ⊕ NewS Y V :=
  if h : s ∈ (horn.{u} (l.n + 1) l.i).obj V then .inl (l.a.app V ⟨s, h⟩) else .inr ⟨l, s, h⟩

lemma val_of_mem (l : Lab Y) {V : SimplexCategoryᵒᵖ} {s : (Δ[l.n + 1] : SSet.{u}).obj V}
    (h : s ∈ (horn.{u} (l.n + 1) l.i).obj V) : val l s = .inl (l.a.app V ⟨s, h⟩) := by
  unfold val; exact dite_eq_left h

lemma val_of_not_mem (l : Lab Y) {V : SimplexCategoryᵒᵖ} {s : (Δ[l.n + 1] : SSet.{u}).obj V}
    (h : s ∉ (horn.{u} (l.n + 1) l.i).obj V) : val l s = .inr ⟨l, s, h⟩ := by
  unfold val; exact dite_eq_right h

/-- Restriction on stage simplices. -/
noncomputable def stMap {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) : Y.obj U ⊕ NewS Y U → Y.obj V ⊕ NewS Y V
  | .inl y => .inl (Y.map θ y)
  | .inr x => val x.1 ((Δ[x.1.n + 1] : SSet.{u}).map θ x.2.1)

lemma stMap_val (l : Lab Y) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (s : (Δ[l.n + 1] : SSet.{u}).obj U) :
    stMap θ (val l s) = val l ((Δ[l.n + 1] : SSet.{u}).map θ s) := by
  by_cases h : s ∈ (horn.{u} (l.n + 1) l.i).obj U
  · rw [val_of_mem l h, val_of_mem l ((horn.{u} (l.n + 1) l.i).map θ h)]
    exact congrArg Sum.inl (NatTrans.naturality_apply l.a θ ⟨s, h⟩).symm
  · rw [val_of_not_mem l h]
    rfl

variable (Y) in
/-- **One stage of free Kan filling.** -/
noncomputable def St : SSet.{u} where
  obj U := Y.obj U ⊕ NewS Y U
  map θ := ↾(stMap θ)
  map_id U := by
    ext (y | ⟨l, t, ht⟩)
    · exact congrArg Sum.inl (Functor.map_id_apply Y _ y)
    · change val l ((Δ[l.n + 1] : SSet.{u}).map (𝟙 U) t) = .inr ⟨l, t, ht⟩
      rw [Functor.map_id_apply, val_of_not_mem l ht]
  map_comp θ θ' := by
    ext (y | ⟨l, t, ht⟩)
    · exact congrArg Sum.inl (Functor.map_comp_apply Y θ θ' y)
    · change val l ((Δ[l.n + 1] : SSet.{u}).map (θ ≫ θ') t) = stMap θ' (val l ((Δ[l.n + 1] : SSet.{u}).map θ t))
      rw [stMap_val, Functor.map_comp_apply]

lemma St_map_inl {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (y : Y.obj U) :
    (St Y).map θ (.inl y : Y.obj U ⊕ NewS Y U) = .inl (Y.map θ y) := rfl

lemma St_map_val (l : Lab Y) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (s : (Δ[l.n + 1] : SSet.{u}).obj U) :
    (St Y).map θ (val l s) = val l ((Δ[l.n + 1] : SSet.{u}).map θ s) := stMap_val l θ s

variable (Y) in
/-- The inclusion of the old simplices. -/
noncomputable def incl : Y ⟶ St Y where
  app U := ↾(Sum.inl)
  naturality U V θ := rfl

instance : Mono (incl Y) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  exact Sum.inl_injective

/-- The attached simplex of a label. -/
noncomputable def fill (l : Lab Y) : (Δ[l.n + 1] : SSet.{u}) ⟶ St Y where
  app V := ↾(val l)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun s => (St_map_val l θ s).symm

/-- **The attached simplex fills its horn.** -/
lemma ι_fill (l : Lab Y) : (horn.{u} (l.n + 1) l.i).ι ≫ fill l = l.a ≫ incl Y :=
  NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun s => val_of_mem l s.2)

/-- Labels are pushed forward along maps. -/
def Lab.map {Y' : SSet.{u}} (f : Y ⟶ Y') (l : Lab Y) : Lab Y' := ⟨l.n, l.i, l.a ≫ f⟩

/-- The map on stages. -/
noncomputable def stF {Y' : SSet.{u}} (f : Y ⟶ Y') : St Y ⟶ St Y' where
  app U := ↾fun
    | .inl y => .inl (f.app U y)
    | .inr x => .inr ⟨x.1.map f, x.2⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun
    | .inl y => congrArg Sum.inl (NatTrans.naturality_apply f θ y)
    | .inr ⟨l, t, ht⟩ => by
      change (match val l ((Δ[l.n + 1] : SSet.{u}).map θ t) with
        | .inl y => .inl (f.app V y) | .inr x => .inr ⟨x.1.map f, x.2⟩) =
        val (l.map f) ((Δ[l.n + 1] : SSet.{u}).map θ t)
      by_cases h : (Δ[l.n + 1] : SSet.{u}).map θ t ∈ (horn.{u} (l.n + 1) l.i).obj V
      · rw [val_of_mem l h, val_of_mem (l.map f) h]
        rfl
      · rw [val_of_not_mem l h, val_of_not_mem (l.map f) h]
        rfl

lemma incl_stF {Y' : SSet.{u}} (f : Y ⟶ Y') : incl Y ≫ stF f = f ≫ incl Y' :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => rfl)

variable (Y) in
lemma stF_id : stF (𝟙 Y) = 𝟙 (St Y) := by
  refine NatTrans.ext (funext fun U => ?_)
  ext (y | ⟨l, t, ht⟩)
  · rfl
  · obtain ⟨n, i, a⟩ := l
    change (Sum.inr ⟨⟨n, i, a ≫ 𝟙 Y⟩, t, ht⟩ : Y.obj U ⊕ NewS Y U) = Sum.inr ⟨⟨n, i, a⟩, t, ht⟩
    rw [Category.comp_id]

lemma stF_comp {Y' Y'' : SSet.{u}} (f : Y ⟶ Y') (g : Y' ⟶ Y'') : stF (f ≫ g) = stF f ≫ stF g := by
  refine NatTrans.ext (funext fun U => ?_)
  ext (y | ⟨l, t, ht⟩)
  · rfl
  · obtain ⟨n, i, a⟩ := l
    change (Sum.inr ⟨⟨n, i, a ≫ f ≫ g⟩, t, ht⟩ : Y''.obj U ⊕ NewS Y'' U) = Sum.inr ⟨⟨n, i, (a ≫ f) ≫ g⟩, t, ht⟩
    rw [Category.assoc]

/-- **The stage functor.** -/
noncomputable def stage : SSet.{u} ⥤ SSet.{u} where
  obj := St
  map := stF
  map_id := stF_id
  map_comp := stF_comp

/-- The natural inclusion `𝟭 ⟶ stage`. -/
noncomputable def stageι : 𝟭 SSet.{u} ⟶ stage where
  app := incl
  naturality _ _ f := (incl_stF f).symm

end KanFill

end StableAdams.SectionedFibrationClassification
