module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Pullback in slices of simplicial sets preserves colimits

For a
fixed simplicial base `B` and any `f : A ⟶ B`, the pullback functor `Over B ⥤ Over A` preserves
all small colimits (`preservesColimits_overPullback`), and preserves monomorphisms.

Proof: in `Type`, pullback along `g : Z → Y` as a functor `Over Y ⥤ Over Z` (`tPull`) has the
dependent product `tPi` as right adjoint; colimits in `Over B` are created in `SSet` and computed
degreewise, and degreewise the pullback functor is `tPull` (`pullbackEvalIso`).
-/

open CategoryTheory Limits

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

namespace TypesSlice

variable {Y Z : Type u} (g : Z → Y)

/-- Pullback along `g` in slices of types. -/
def tPull : Over Y ⥤ Over Z where
  obj X := Over.mk (↾(fun p : {p : X.left × Z // X.hom p.1 = g p.2} => p.1.2))
  map {X X'} u := Over.homMk (↾fun p => ⟨(u.left p.1.1, p.1.2), by
      have := ConcreteCategory.congr_hom (Over.w u) p.1.1
      exact this.trans p.2⟩) rfl
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The dependent-product object `Π_g W`. -/
def PiObj (W : Over Z) : Type u :=
  Σ y : Y, ∀ z : Z, g z = y → {w : W.left // W.hom w = z}

lemma PiObj.ext {W : Over Z} {a b : PiObj g W} (h1 : a.1 = b.1)
    (h2 : ∀ z (hz : g z = a.1) (hz' : g z = b.1), (a.2 z hz).1 = (b.2 z hz').1) : a = b := by
  obtain ⟨y, s⟩ := a
  obtain ⟨y', s'⟩ := b
  dsimp at h1
  subst h1
  congr
  funext z hz
  exact Subtype.ext (h2 z hz hz)

/-- Dependent product along `g`. -/
def tPi : Over Z ⥤ Over Y where
  obj W := Over.mk (↾(fun s : PiObj g W => s.1))
  map {W W'} v := Over.homMk (↾fun s => ⟨s.1, fun z hz => ⟨v.left (s.2 z hz).1, by
      have := ConcreteCategory.congr_hom (Over.w v) (s.2 z hz).1
      exact this.trans (s.2 z hz).2⟩⟩) rfl
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The hom-set bijection of `tPull g ⊣ tPi g`. -/
def homEquiv (X : Over Y) (W : Over Z) :
    ((tPull g).obj X ⟶ W) ≃ (X ⟶ (tPi g).obj W) where
  toFun φ := Over.homMk (↾fun x => (⟨X.hom x, fun z hz => ⟨φ.left ⟨(x, z), hz.symm⟩, by
      have := ConcreteCategory.congr_hom (Over.w φ) ⟨(x, z), hz.symm⟩
      exact this⟩⟩ : PiObj g W)) rfl
  invFun ψ := Over.homMk (↾fun p => ((ψ.left p.1.1).2 p.1.2 (by
      have := ConcreteCategory.congr_hom (Over.w ψ) p.1.1
      simp only [tPi] at this
      change (ψ.left p.1.1).1 = X.hom p.1.1 at this
      rw [this]; exact p.2.symm)).1) (by
        ext p
        exact ((ψ.left p.1.1).2 p.1.2 _).2)
  left_inv φ := by
    ext p
    rfl
  right_inv ψ := by
    ext x
    apply PiObj.ext
    · have := ConcreteCategory.congr_hom (Over.w ψ) x
      exact this.symm
    · intro z hz hz'
      rfl

/-- **`tPull g ⊣ tPi g`.** -/
def adj : tPull g ⊣ tPi g :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv g
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => by
        ext x
        apply PiObj.ext
        · rfl
        · intro z hz hz'
          rfl }

instance : (tPull g).IsLeftAdjoint := (adj g).isLeftAdjoint

end TypesSlice

open TypesSlice

section SSetSlice

variable {A B : SSet.{u}} (f : A ⟶ B)

/-- Evaluation in degree `n` on slices. -/
noncomputable abbrev evalOver (B : SSet.{u}) (n : SimplexCategoryᵒᵖ) : Over B ⥤ Over (B.obj n) :=
  Over.post ((evaluation _ _).obj n)

instance (n : SimplexCategoryᵒᵖ) : PreservesColimitsOfSize.{u, u} (evalOver B n) := by
  have : PreservesColimitsOfSize.{u, u} (evalOver B n ⋙ Over.forget (B.obj n)) :=
    preservesColimits_of_natIso
      (Iso.refl (Over.forget B ⋙ (evaluation _ _).obj n) : _ ≅ evalOver B n ⋙ Over.forget _)
  exact preservesColimits_of_reflects_of_preserves (evalOver B n) (Over.forget _)

/-- The degree-`n` part of `X ×_B A` as the set-theoretic pullback. -/
noncomputable def pbEval (X : Over B) (n : SimplexCategoryᵒᵖ) :
    (pullback X.hom f).obj n ≅ Types.PullbackObj (X.hom.app n) (f.app n) :=
  pullbackObjIso X.hom f n ≪≫ Types.pullbackIsoPullback (X.hom.app n) (f.app n)

lemma pbEval_fst (X : Over B) (n : SimplexCategoryᵒᵖ) (p : (pullback X.hom f).obj n) :
    ((pbEval f X n).hom p).1.1 = (pullback.fst X.hom f).app n p := by
  change ((Types.pullbackIsoPullback _ _).hom ((pullbackObjIso X.hom f n).hom p)).1.1 = _
  rw [Types.pullbackIsoPullback_hom_fst]
  exact ConcreteCategory.congr_hom (pullbackObjIso_hom_comp_fst X.hom f n) p

lemma pbEval_snd (X : Over B) (n : SimplexCategoryᵒᵖ) (p : (pullback X.hom f).obj n) :
    ((pbEval f X n).hom p).1.2 = (pullback.snd X.hom f).app n p := by
  change ((Types.pullbackIsoPullback _ _).hom ((pullbackObjIso X.hom f n).hom p)).1.2 = _
  rw [Types.pullbackIsoPullback_hom_snd]
  exact ConcreteCategory.congr_hom (pullbackObjIso_hom_comp_snd X.hom f n) p

/-- In degree `n`, pullback along `f` is pullback of sets along `f_n`. -/
noncomputable def pullbackEvalIso (n : SimplexCategoryᵒᵖ) :
    Over.pullback f ⋙ Over.forget A ⋙ (evaluation _ _).obj n ≅
      evalOver B n ⋙ tPull (fun a => f.app n a) ⋙ Over.forget _ :=
  NatIso.ofComponents (fun X => pbEval f X n) (fun {X X'} u => by
    ext p
    apply Subtype.ext
    apply Prod.ext
    · change ((pbEval f X' n).hom (((Over.pullback f).map u).left.app n p)).1.1 =
        u.left.app n ((pbEval f X n).hom p).1.1
      rw [pbEval_fst, pbEval_fst]
      have := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.lift_fst (f := X'.hom) (g := f) (pullback.fst X.hom f ≫ u.left)
          (pullback.snd X.hom f) (by simp [Over.w u, pullback.condition])) n) p
      exact this
    · change ((pbEval f X' n).hom (((Over.pullback f).map u).left.app n p)).1.2 =
        ((pbEval f X n).hom p).1.2
      rw [pbEval_snd, pbEval_snd]
      have := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.lift_snd (f := X'.hom) (g := f) (pullback.fst X.hom f ≫ u.left)
          (pullback.snd X.hom f) (by simp [Over.w u, pullback.condition])) n) p
      exact this)

/-- **Pullback along `f : A ⟶ B` preserves all small colimits in the slice over `B`.** -/
instance preservesColimits_overPullback : PreservesColimitsOfSize.{u, u} (Over.pullback f) := by
  have h1 : PreservesColimitsOfSize.{u, u} (Over.pullback f ⋙ Over.forget A) :=
    preservesColimits_of_evaluation _ fun n =>
      preservesColimits_of_natIso (pullbackEvalIso f n).symm
  exact preservesColimits_of_reflects_of_preserves (Over.pullback f) (Over.forget A)

/-- Pullback along `f` preserves monomorphisms of the slice. -/
instance preservesMonomorphisms_overPullback : (Over.pullback f).PreservesMonomorphisms :=
  inferInstance

/-- The underlying map of the pullback of a monomorphism of the slice is a monomorphism. -/
theorem mono_overPullback_map_left {X Y : Over B} (m : X ⟶ Y) [Mono m.left] :
    Mono ((Over.pullback f).map m).left := by
  have : Mono m := Over.mono_of_mono_left m
  infer_instance

end SSetSlice

/-! ### Degreewise meanings of pushouts along monomorphisms and unions -/

section Degreewise

variable {X : SSet.{u}}

/-- The union of two subcomplexes is the pushout over their intersection. -/
theorem subcomplex_union_isPushout (S T : X.Subcomplex) :
    IsPushout (SSet.Subcomplex.homOfLE (inf_le_left : S ⊓ T ≤ S))
      (SSet.Subcomplex.homOfLE (inf_le_right : S ⊓ T ≤ T))
      (SSet.Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ T))
      (SSet.Subcomplex.homOfLE (le_sup_right : T ≤ S ⊔ T)) :=
  SSet.Subcomplex.BicartSq.isPushout (⟨rfl, rfl⟩ : SSet.Subcomplex.BicartSq (S ⊓ T) S T (S ⊔ T))

end Degreewise

end StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
