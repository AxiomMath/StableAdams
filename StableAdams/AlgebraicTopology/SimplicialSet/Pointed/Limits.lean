module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Limits and colimits of pointed types and pointed simplicial sets

* `Pointed.{u}` is equivalent to `Under (PUnit : Type u)` (`Pointed.underEquivalence`), hence has
  all small limits and colimits; consequently so does `PtSSet.{u}`.
* Monomorphisms of pointed types are the injective based maps; monomorphisms of pointed
  simplicial sets are the degreewise injective maps.
* Smashing with a fixed pointed type is left adjoint to the pointed mapping type
  (`PointedSmash.smashAdjunction`), so `PtSSet.smashLeft A = A ∧ -` preserves all colimits
  that exist in `PtSSet`.
-/

open CategoryTheory Limits Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace PointedLim

/-- A pointed type as an object under the point. -/
@[simps!]
def toUnder : Pointed.{u} ⥤ Under (PUnit.{u + 1} : Type u) where
  obj X := Under.mk (TypeCat.ofHom fun _ => X.point)
  map f := Under.homMk (TypeCat.ofHom f.toFun) (by
    ext; exact f.map_point)

/-- An object under the point as a pointed type. -/
@[simps]
def ofUnder : Under (PUnit.{u + 1} : Type u) ⥤ Pointed.{u} where
  obj U := ⟨U.right, U.hom PUnit.unit⟩
  map g := ⟨g.right, by
    have := congrArg (fun h => h PUnit.unit) (Under.w g)
    exact this⟩

/-- `Pointed.{u} ≌ Under (PUnit : Type u)`. -/
def underEquivalence : Pointed.{u} ≌ Under (PUnit.{u + 1} : Type u) where
  functor := toUnder
  inverse := ofUnder
  unitIso := NatIso.ofComponents (fun X => Iso.refl _) fun _ => rfl
  counitIso := NatIso.ofComponents
    (fun U => Under.isoMk (Iso.refl _) (by ext ⟨⟩; rfl)) fun _ => by ext; rfl
  functor_unitIso_comp _ := by ext; rfl

instance : toUnder.{u}.IsEquivalence := underEquivalence.isEquivalence_functor

end PointedLim

instance Pointed.hasLimits : HasLimits Pointed.{u} :=
  Adjunction.has_limits_of_equivalence PointedLim.toUnder

instance Pointed.hasColimits : HasColimits Pointed.{u} :=
  Adjunction.has_colimits_of_equivalence PointedLim.toUnder

instance PtSSet.hasLimits : HasLimits PtSSet.{u} := inferInstance

instance PtSSet.hasColimits : HasColimits PtSSet.{u} := inferInstance

/-! ### Monomorphisms -/

lemma Pointed.mono_iff_injective {X Y : Pointed.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.toFun := by
  constructor
  · intro hf a b hab
    let g : typeToPointed.obj PUnit.{u + 1} ⟶ X := ⟨fun o => Option.elim o X.point fun _ => a, rfl⟩
    let h : typeToPointed.obj PUnit.{u + 1} ⟶ X := ⟨fun o => Option.elim o X.point fun _ => b, rfl⟩
    have : g = h := hf.right_cancellation g h (Pointed.Hom.ext (funext fun o => by
      cases o with
      | none => rfl
      | some _ => exact hab))
    exact congrFun (congrArg Pointed.Hom.toFun this) (some PUnit.unit)
  · intro hf
    exact ⟨fun g h e => Pointed.Hom.ext (funext fun x =>
      hf (congrFun (congrArg Pointed.Hom.toFun e) x))⟩

lemma PtSSet.mono_iff_injective {X Y : PtSSet.{u}} (f : X ⟶ Y) :
    Mono f ↔ ∀ K, Function.Injective (f.app K).toFun := by
  rw [NatTrans.mono_iff_mono_app]
  exact forall_congr' fun K => Pointed.mono_iff_injective _

/-! ### Smashing is left adjoint to the pointed mapping type -/

namespace PointedSmash

/-- The pointed type of based maps `A → C`, based at the constant map. -/
def ptHom (A C : Pointed.{u}) : Pointed.{u} := ⟨A ⟶ C, ⟨fun _ => C.point, rfl⟩⟩

/-- The functor `A ∧ -` on pointed types. -/
@[simps]
def leftFunctor (A : Pointed.{u}) : Pointed.{u} ⥤ Pointed.{u} where
  obj B := obj A B
  map g := map (𝟙 A) g
  map_id _ := hom_ext fun _ _ => rfl
  map_comp _ _ := hom_ext fun _ _ => rfl

/-- The functor `ptHom A -` on pointed types. -/
@[simps]
def homFunctor (A : Pointed.{u}) : Pointed.{u} ⥤ Pointed.{u} where
  obj C := ptHom A C
  map h := ⟨fun φ => φ ≫ h, Pointed.Hom.ext (funext fun _ => h.map_point)⟩

/-- Maps `A ∧ B → C` are maps `B → ptHom A C`. -/
def smashHomEquiv (A B C : Pointed.{u}) : (obj A B ⟶ C) ≃ (B ⟶ ptHom A C) where
  toFun f := ⟨fun b => ⟨fun a => f.toFun (mk a b), by
      rw [mk_point_left]; exact f.map_point⟩,
    Pointed.Hom.ext (funext fun a => by
      change f.toFun (mk a B.point) = C.point
      rw [mk_point_right]; exact f.map_point)⟩
  invFun g := lift (fun a b => (g.toFun b).toFun a) (fun b => (g.toFun b).map_point)
    (fun a => by rw [g.map_point]; rfl)
  left_inv f := hom_ext fun _ _ => rfl
  right_inv g := rfl

/-- The adjunction `A ∧ - ⊣ ptHom A -` on pointed types. -/
def smashAdjunction (A : Pointed.{u}) : leftFunctor A ⊣ homFunctor A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := smashHomEquiv A
      homEquiv_naturality_left_symm := fun _ _ => hom_ext fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

instance (A : Pointed.{u}) : (leftFunctor A).IsLeftAdjoint := (smashAdjunction A).isLeftAdjoint

end PointedSmash

namespace PtSSet

/-- The functor `A ∧ -` on pointed simplicial sets. -/
@[simps]
def smashLeft (A : PtSSet.{u}) : PtSSet.{u} ⥤ PtSSet.{u} where
  obj X := smash A X
  map f := smashMap (𝟙 A) f
  map_id _ := NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl
  map_comp _ _ := NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl

/-- At each simplicial level, `A ∧ -` is the smash with the pointed type `A_k`. -/
def smashLeftEvaluationIso (A : PtSSet.{u}) (K : SimplexCategoryᵒᵖ) :
    smashLeft A ⋙ (evaluation _ _).obj K ≅
      (evaluation _ _).obj K ⋙ PointedSmash.leftFunctor (A.obj K) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => PointedSmash.hom_ext fun _ _ => rfl

instance smashLeft_preservesColimitsOfShape (A : PtSSet.{u}) (J : Type*) [Category J]
    [HasColimitsOfShape J Pointed.{u}] : PreservesColimitsOfShape J (smashLeft A) := by
  apply preservesColimitsOfShape_of_evaluation
  intro K
  exact preservesColimitsOfShape_of_natIso (smashLeftEvaluationIso A K).symm

instance (A : PtSSet.{u}) : PreservesColimitsOfShape WalkingSpan (smashLeft A) := inferInstance

end PtSSet

/-! ### Pushouts of monomorphisms -/

namespace PointedLim

/-- The underlying-type functor, factored through `Under (PUnit : Type u)`. -/
abbrev forgetUnder : Pointed.{u} ⥤ Type u := toUnder ⋙ Under.forget _

instance : PreservesColimitsOfShape WalkingSpan forgetUnder.{u} := inferInstance

end PointedLim

/-- In pointed types, the pushout of a monomorphism is a monomorphism. -/
instance Pointed.mono_pushout_inl {A B C : Pointed.{u}} (f : A ⟶ B) (g : A ⟶ C) [Mono g] :
    Mono (pushout.inl f g) := by
  have hg : Mono (PointedLim.forgetUnder.map g) := by
    rw [CategoryTheory.mono_iff_injective]
    exact (Pointed.mono_iff_injective g).1 inferInstance
  have h := PreservesPushout.inl_iso_hom PointedLim.forgetUnder f g
  have : Mono (PointedLim.forgetUnder.map (pushout.inl f g)) := by
    rw [← h]; infer_instance
  rw [Pointed.mono_iff_injective]
  exact (CategoryTheory.mono_iff_injective _).1 this

/-- In pointed simplicial sets, the pushout of a monomorphism is a monomorphism. -/
instance PtSSet.mono_pushout_inl {A B C : PtSSet.{u}} (f : A ⟶ B) (g : A ⟶ C) [Mono g] :
    Mono (pushout.inl f g) := by
  rw [NatTrans.mono_iff_mono_app]
  intro K
  have : Mono (g.app K) := by
    rw [NatTrans.mono_iff_mono_app] at *
    exact ‹∀ K, Mono (g.app K)› K
  have h := PreservesPushout.inl_iso_hom ((evaluation SimplexCategoryᵒᵖ Pointed.{u}).obj K) f g
  change Mono (((evaluation SimplexCategoryᵒᵖ Pointed.{u}).obj K).map (pushout.inl f g))
  rw [← h]
  change Mono (pushout.inl (f.app K) (g.app K) ≫ _)
  infer_instance

/-! ### Smashing preserves monomorphisms -/

namespace PointedSmash

variable {X Y : Pointed.{u}}

open Classical in
/-- The normal form of `x ∧ y`: `none` on the wedge, `some (x, y)` off it. -/
noncomputable def nf : obj X Y → Option (X × Y) :=
  Quot.lift (fun p => if p.1 = X.point ∨ p.2 = Y.point then none else some p) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨h1, h2⟩
    simp only at h1 h2
    simp [h1, h2])

open Classical in
lemma mk_eq_mk_iff (x x' : X) (y y' : Y) :
    mk x y = mk x' y' ↔ (x = x' ∧ y = y') ∨
      ((x = X.point ∨ y = Y.point) ∧ (x' = X.point ∨ y' = Y.point)) := by
  constructor
  · intro h
    have h' := congrArg nf h
    change (if x = X.point ∨ y = Y.point then none else some (x, y)) =
      (if x' = X.point ∨ y' = Y.point then none else some (x', y')) at h'
    by_cases hw : x = X.point ∨ y = Y.point
    · by_cases hw' : x' = X.point ∨ y' = Y.point
      · exact Or.inr ⟨hw, hw'⟩
      · simp [hw, hw'] at h'
    · by_cases hw' : x' = X.point ∨ y' = Y.point
      · simp [hw, hw'] at h'
      · simp only [hw, hw', ite_false, Option.some.injEq, Prod.mk.injEq] at h'
        exact Or.inl h'
  · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
    · rfl
    · exact Quot.sound ⟨h1, h2⟩

lemma map_injective {X' Y' : Pointed.{u}} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun) :
    Function.Injective (map f g).toFun := by
  have pf : ∀ x, f.toFun x = X'.point ↔ x = X.point := fun x =>
    ⟨fun h => hf (h.trans f.map_point.symm), fun h => h ▸ f.map_point⟩
  have pg : ∀ y, g.toFun y = Y'.point ↔ y = Y.point := fun y =>
    ⟨fun h => hg (h.trans g.map_point.symm), fun h => h ▸ g.map_point⟩
  intro z z' h
  obtain ⟨x, y, rfl⟩ := mk_surjective z
  obtain ⟨x', y', rfl⟩ := mk_surjective z'
  change mk (f.toFun x) (g.toFun y) = mk (f.toFun x') (g.toFun y') at h
  rw [mk_eq_mk_iff, pf, pg, pf, pg] at h
  rw [mk_eq_mk_iff]
  rcases h with ⟨h1, h2⟩ | h
  · exact Or.inl ⟨hf h1, hg h2⟩
  · exact Or.inr h

end PointedSmash

/-- `A ∧ -` preserves monomorphisms of pointed simplicial sets. -/
instance PtSSet.mono_smashMap_id (A : PtSSet.{u}) {X Y : PtSSet.{u}} (f : X ⟶ Y) [Mono f] :
    Mono (PtSSet.smashMap (𝟙 A) f) := by
  rw [PtSSet.mono_iff_injective] at *
  intro K
  exact PointedSmash.map_injective (f := 𝟙 (A.obj K)) Function.injective_id
    (‹∀ K, Function.Injective (f.app K).toFun› K)

end StableAdams.GammaSpaceHomotopyTheory
