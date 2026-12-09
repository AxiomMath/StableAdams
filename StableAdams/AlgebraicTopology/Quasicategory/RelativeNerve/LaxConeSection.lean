module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LeftHornLifting
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sections of the relative nerve from strict lax cones

For a strict diagram of categories `F : B ⥤ Cat` and `Y = F ⋙ N`:

* `LaxCone F`: objects `A b ∈ F b` with maps `φ f : F(f) A_b ⟶ A_c`, strictly unital and satisfying the cocycle
  `φ (f ≫ g) = F(g)(φ f) ≫ φ g` (up to the canonical identifications);
* `pushTop`: for a chain `b₀ → ⋯ → b_m` of `B`, the chain `i ↦ F(b_i → b_m) A_{b_i}` of `F(b_m)` with maps
  `F(b_j → b_m)(φ(b_i → b_j))`;
* **`laxSec`**: the section `N B → R_B Y` of `proj` (`laxSec_proj`) whose simplex over a chain has last-vertex
  values `pushTop` (a last-vertex family, `laxFam`).
-/

open CategoryTheory Simplicial Opposite SSet

universe v u w w' v' u'

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve

section Cone

variable {B : Type w} [Category.{w'} B] (F : B ⥤ Cat.{v', u'})

/-- `F(f)` as a functor. -/
abbrev Fm {b c : B} (f : b ⟶ c) : F.obj b ⥤ F.obj c := (F.map f).toFunctor

lemma Fm_comp {b c d : B} (f : b ⟶ c) (g : c ⟶ d) : Fm F (f ≫ g) = Fm F f ⋙ Fm F g := by
  rw [Fm, F.map_comp]; rfl

lemma Fm_id (b : B) : Fm F (𝟙 b) = 𝟭 _ := by
  rw [Fm, F.map_id]; rfl

/-- **A strict lax cone** over `F`. -/
structure LaxCone where
  /-- the objects -/
  A : ∀ b, F.obj b
  /-- the structure maps -/
  φ : ∀ {b c : B} (f : b ⟶ c), (Fm F f).obj (A b) ⟶ A c
  φ_id : ∀ b, φ (𝟙 b) = eqToHom (by rw [Fm_id]; rfl)
  φ_comp : ∀ {b c d : B} (f : b ⟶ c) (g : c ⟶ d),
    φ (f ≫ g) = eqToHom (by rw [Fm_comp]; rfl) ≫ (Fm F g).map (φ f) ≫ φ g

variable {F} (X : LaxCone F)

lemma LaxCone.φ_congr {b c : B} {f f' : b ⟶ c} (e : f = f') :
    X.φ f = eqToHom (by rw [e]) ≫ X.φ f' := by
  subst e
  simp

/-- The transport `b_i → b_m` of a chain. -/
abbrev toTop {m : ℕ} (b : ComposableArrows B m) (i : Fin (m + 1)) : b.obj i ⟶ b.obj (Fin.last m) :=
  b.map (homOfLE (Fin.le_last i))

lemma toTop_comp {m : ℕ} (b : ComposableArrows B m) {i j : Fin (m + 1)} (h : i ⟶ j) :
    toTop b i = b.map h ≫ toTop b j := by
  rw [← b.map_comp]; rfl

/-- **The chain `i ↦ F(b_i → b_m) A_{b_i}`** in the last fibre. -/
def pushTop {m : ℕ} (b : ComposableArrows B m) : ComposableArrows (F.obj (b.obj (Fin.last m))) m where
  obj i := (Fm F (toTop b i)).obj (X.A (b.obj i))
  map {i j} h := eqToHom (by rw [toTop_comp b h, Fm_comp]; rfl) ≫ (Fm F (toTop b j)).map (X.φ (b.map h))
  map_id i := by
    rw [X.φ_congr (b.map_id i), X.φ_id, eqToHom_trans, eqToHom_map, eqToHom_trans, eqToHom_refl]
  map_comp {i j k} h h' := by
    rw [X.φ_congr (b.map_comp h h'), X.φ_comp]
    have hc := Functor.congr_hom ((Fm_comp F (b.map h') (toTop b k)).symm.trans
      (congrArg (Fm F) (toTop_comp b h').symm)) (X.φ (b.map h))
    simp only [Functor.map_comp, eqToHom_map, Category.assoc]
    erw [hc]
    simp

omit [Category.{w'} B] in
lemma eqToHom_sandwich {C : Type*} [Category C] {P Q R S T U : C} (M : Q ⟶ R) (a : P = Q) (b : P = S) (c : S = U)
    (d : U = Q) (e : R = T) (f : T = R) :
    eqToHom a ≫ M = eqToHom b ≫ eqToHom c ≫ (eqToHom d ≫ M ≫ eqToHom e) ≫ eqToHom f := by
  subst b c d e
  simp

/-- The transport from the restricted top to the top. -/
abbrev gTop {m m' : ℕ} (c : ComposableArrows B m) (G : Fin (m' + 1) ⥤ Fin (m + 1)) :
    (c.whiskerLeft G).obj (Fin.last m') ⟶ c.obj (Fin.last m) :=
  c.map (homOfLE (Fin.le_last (G.obj (Fin.last m'))))

lemma toTop_whisker {m m' : ℕ} (c : ComposableArrows B m) (G : Fin (m' + 1) ⥤ Fin (m + 1)) (i : Fin (m' + 1)) :
    (toTop c (G.obj i) : (c.whiskerLeft G).obj i ⟶ c.obj (Fin.last m)) = toTop (c.whiskerLeft G) i ≫ gTop c G :=
  (congrArg c.map (Subsingleton.elim _ _)).trans (c.map_comp (G.map (homOfLE (Fin.le_last i))) (homOfLE _))

/-- **`pushTop` under restriction of chains** along any `G : [m'] → [m]`:
`G^* pushTop(c) = pushTop(G^* c) ⋙ F(c_{G(m')} → c_m)`. -/
lemma pushTop_whisker {m m' : ℕ} (c : ComposableArrows B m) (G : Fin (m' + 1) ⥤ Fin (m + 1)) :
    (pushTop X c).whiskerLeft G = pushTop X (c.whiskerLeft G) ⋙ Fm F (gTop c G) := by
  refine CategoryTheory.Functor.ext (fun i => ?_) (fun i j h => ?_)
  · change (Fm F (toTop c (G.obj i) : (c.whiskerLeft G).obj i ⟶ c.obj (Fin.last m))).obj (X.A ((c.whiskerLeft G).obj i)) =
      (Fm F (gTop c G)).obj ((Fm F (toTop (c.whiskerLeft G) i)).obj (X.A ((c.whiskerLeft G).obj i)))
    exact (congrArg (fun f => (Fm F f).obj (X.A ((c.whiskerLeft G).obj i))) (toTop_whisker c G i)).trans
      (congrArg (fun H => H.obj (X.A ((c.whiskerLeft G).obj i))) (Fm_comp F (toTop (c.whiskerLeft G) i) (gTop c G)))
  · change eqToHom _ ≫ (Fm F (toTop c (G.obj j) : (c.whiskerLeft G).obj j ⟶ c.obj (Fin.last m))).map
        (X.φ ((c.whiskerLeft G).map h)) = eqToHom _ ≫
      (Fm F (gTop c G)).map (eqToHom _ ≫ (Fm F (toTop (c.whiskerLeft G) j)).map (X.φ ((c.whiskerLeft G).map h))) ≫
        eqToHom _
    have hc := Functor.congr_hom ((Fm_comp F (toTop (c.whiskerLeft G) j) (gTop c G)).symm.trans
      (congrArg (Fm F) (toTop_whisker c G j).symm)) (X.φ ((c.whiskerLeft G).map h))
    rw [Functor.map_comp]
    erw [eqToHom_map]
    rw [Category.assoc]
    erw [hc]
    exact eqToHom_sandwich (C := F.obj (c.obj (Fin.last m))) _ _ _ _ _ _ _

end Cone

/-! ### The section of the relative nerve -/

section RN

variable {B : Type (max u v)} [SmallCategory B] {F : B ⥤ Cat.{v, max u v}} (X : LaxCone F)

/-- The diagram of nerves `Y = N ∘ F`. -/
abbrev NF (F : B ⥤ Cat.{v, max u v}) : B ⥤ SSet.{max u v} := F ⋙ nerveFunctor

instance NF_quasicategory (b : B) : ((NF F).obj b).Quasicategory :=
  inferInstanceAs (nerve (F.obj b)).Quasicategory

/-- **The last-vertex family** of the section over a chain. -/
def laxFam {q : ℕ} (b : ComposableArrows B q) : LVFam (NF F) b where
  z β := pushTop X (b.whiskerLeft (SimplexCategory.toCat.map β).toFunctor)
  nat β θ := (pushTop_whisker X (b.whiskerLeft (SimplexCategory.toCat.map β).toFunctor)
    (SimplexCategory.toCat.map θ).toFunctor).trans rfl

/-- The simplex of the section over a chain. -/
abbrev laxSimp {q : ℕ} (b : ComposableArrows B q) : Simp (NF F) q := (laxFam X b).toSimp

/-- **The section `N B → R_B (N ∘ F)` of a strict lax cone.** -/
def laxSec : nerve B ⟶ RN (NF F) where
  app U := ↾fun b => laxSimp X b
  naturality U V θ := by
    ext b
    refine ext_ev rfl fun m' β => ?_
    change HEq (ev (laxSimp X ((nerve B).map θ b)) β) (ev (mapSimp (NF F) θ.unop (laxSimp X b)) β)
    rw [ev_comp]
    exact (heq_of_eq (LVFam.ev_toSimp (laxFam X _) β)).trans
      (heq_of_eq (LVFam.ev_toSimp (laxFam X b) (β ≫ θ.unop))).symm

lemma laxSec_proj : laxSec X ≫ proj (NF F) = 𝟙 _ := rfl

end RN

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
