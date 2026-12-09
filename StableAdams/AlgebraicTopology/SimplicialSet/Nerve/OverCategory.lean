module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Chains in an over category

Generic, for any category `T` and object `Y`:

* `over_obj_ext`, `ovFun_ext`: equality of objects of, and functors into, `Over Y` from their
  underlying data;
* `toOv G h`: a chain `G` of `T` with a map `h` from its last object to `Y`, as a chain of
  `Over Y`; every chain of `Over Y` is of this form (`eq_toOv`); behaviour under post-composition
  with a functor (`toOv_post`) and under reindexing (`toOv_whisker`);
* **`isPullback_over_last`**: `N_k(T ↓ Y)` is the pullback of `N_0(T ↓ Y) → N_0(T)` along the
  last-vertex map `N_k(T) → N_0(T)`.
-/

open CategoryTheory Opposite Simplicial Limits

universe v u w w'

namespace StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
section OverExt
variable {T : Type u} [Category.{v} T] {Y : T} {J : Type w} [Category.{w'} J]

lemma over_obj_ext {A B : Over Y} (h : A.left = B.left) (hh : A.hom = eqToHom h ≫ B.hom) :
    A = B := by
  obtain ⟨Al, ⟨⟨⟩⟩, Ah⟩ := A
  obtain ⟨Bl, ⟨⟨⟩⟩, Bh⟩ := B
  change Al = Bl at h
  subst h
  simp only [eqToHom_refl, Category.id_comp] at hh
  change Ah = Bh at hh
  subst hh
  rfl

lemma ovFun_ext {K L : J ⥤ Over Y} (h1 : K ⋙ Over.forget Y = L ⋙ Over.forget Y)
    (h2 : ∀ j, (K.obj j).hom = eqToHom (Functor.congr_obj h1 j) ≫ (L.obj j).hom) : K = L := by
  refine CategoryTheory.Functor.ext (fun j => over_obj_ext _ (h2 j)) (fun i j f => ?_)
  ext
  rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
  have := Functor.congr_hom h1 f
  simp only [Functor.comp_map, Over.forget_map] at this
  rw [this]
end OverExt

section ToOv
variable {T : Type u} [Category.{v} T] {Y : T} {k : ℕ}

/-- A chain with a map from its last object to `Y`, as a chain in `Over Y`. -/
def toOv (G : ComposableArrows T k) (h : G.obj (Fin.last k) ⟶ Y) : ComposableArrows (Over Y) k :=
  G.toOver Y (fun i => G.map (homOfLE (Fin.le_last i)) ≫ h) (fun {i j} g => by
    rw [← Category.assoc, ← G.map_comp]; rfl)

@[simp] lemma toOv_forget (G : ComposableArrows T k) (h : G.obj (Fin.last k) ⟶ Y) :
    toOv G h ⋙ Over.forget Y = G := rfl

lemma toOv_obj_hom (G : ComposableArrows T k) (h : G.obj (Fin.last k) ⟶ Y) (i : Fin (k + 1)) :
    ((toOv G h).obj i).hom = G.map (homOfLE (Fin.le_last i)) ≫ h := rfl

lemma toOv_last_hom (G : ComposableArrows T k) (h : G.obj (Fin.last k) ⟶ Y) :
    ((toOv G h).obj (Fin.last k)).hom = h := by
  rw [toOv_obj_hom]
  have : (homOfLE (Fin.le_last (Fin.last k))) = 𝟙 (Fin.last k) := rfl
  rw [this, G.map_id, Category.id_comp]

lemma eq_toOv (K : ComposableArrows (Over Y) k) :
    K = toOv (K ⋙ Over.forget Y) (K.obj (Fin.last k)).hom := by
  refine ovFun_ext rfl fun j => ?_
  show (K.obj j).hom = 𝟙 (K.obj j).left ≫ ((K.map (homOfLE (Fin.le_last j))).left ≫
    (K.obj (Fin.last k)).hom)
  rw [Category.id_comp]
  exact (Over.w (K.map (homOfLE (Fin.le_last j)))).symm

lemma toOv_congr {G G' : ComposableArrows T k} (e : G = G') {h : G.obj (Fin.last k) ⟶ Y}
    {h' : G'.obj (Fin.last k) ⟶ Y} (hh : HEq h h') : toOv G h = toOv G' h' := by
  subst e; cases hh; rfl

lemma toOv_post {T' : Type*} [Category T'] (F : T ⥤ T') (G : ComposableArrows T k)
    (h : G.obj (Fin.last k) ⟶ Y) :
    toOv G h ⋙ Over.post F = toOv (G ⋙ F) (F.map h) := by
  refine ovFun_ext rfl fun j => ?_
  show F.map (G.map (homOfLE (Fin.le_last j)) ≫ h) = 𝟙 _ ≫ (F.map (G.map (homOfLE (Fin.le_last j)))
    ≫ F.map h)
  rw [F.map_comp, Category.id_comp]

lemma toOv_whisker {k' : ℕ} (Φ : Fin (k' + 1) ⥤ Fin (k + 1)) (G : ComposableArrows T k)
    (h : G.obj (Fin.last k) ⟶ Y) :
    Φ ⋙ toOv G h = toOv (Φ ⋙ G) (G.map (homOfLE (Fin.le_last (Φ.obj (Fin.last k')))) ≫ h) := by
  refine ovFun_ext rfl fun j => ?_
  show G.map (homOfLE (Fin.le_last (Φ.obj j))) ≫ h = 𝟙 _ ≫ (G.map (Φ.map (homOfLE (Fin.le_last j)))
    ≫ G.map (homOfLE (Fin.le_last (Φ.obj (Fin.last k')))) ≫ h)
  rw [Category.id_comp, ← Category.assoc, ← G.map_comp]
  rfl

end ToOv

section Pullback
variable (T : Type u) [Category.{u} T] (Y : T) (k : ℕ)

/-- The last vertex `[0] → [k]`. -/
abbrev lastV : SimplexCategory.mk 0 ⟶ SimplexCategory.mk k := SimplexCategory.const _ _ (Fin.last k)

/-- **The over-category nerve is the pullback of its vertices along the last vertex.** -/
theorem isPullback_over_last :
    IsPullback ((nerve (Over Y)).map (lastV k).op) ((nerveMap (Over.forget Y)).app (op ⦋k⦌))
      ((nerveMap (Over.forget Y)).app (op ⦋0⦌)) ((nerve T).map (lastV k).op) := by
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro K1 K2 ⟨htop, hleft⟩
    change K1 ⋙ Over.forget Y = K2 ⋙ Over.forget Y at hleft
    have hlast : K1.obj (Fin.last k) = K2.obj (Fin.last k) :=
      Functor.congr_obj htop 0
    rw [eq_toOv K1, eq_toOv K2]
    exact toOv_congr hleft (congr_arg_heq Over.hom hlast)
  · intro H G hHG
    change H ⋙ Over.forget Y = _ at hHG
    have e : G.obj (Fin.last k) = (H.obj 0).left := (Functor.congr_obj hHG 0).symm
    refine ⟨toOv G (eqToHom e ≫ (H.obj 0).hom), ?_, rfl⟩
    refine ComposableArrows.ext₀ (over_obj_ext e ?_)
    change ((toOv G (eqToHom e ≫ (H.obj 0).hom)).obj (Fin.last k)).hom = _
    exact toOv_last_hom (G : ComposableArrows T k) _
end Pullback

end StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
