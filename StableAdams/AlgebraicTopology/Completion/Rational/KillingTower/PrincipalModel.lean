module

public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.CechCrossEffect
public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.PathModule
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Surjection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The principal killing model

For a simplicial `R`-module `G` with `H_0(N G) = 0` and a map `f : B ⟶ U G`, the based path
fibration `pq G : P0 G ⟶ G` is degreewise surjective, so `U(pq G)` is a Kan fibration
(`fibration_Umap_of_surjective`). The **killing model** is the pullback

  `KE f = U(P0 G) ×_{U G} B ⟶ B`   (`FPsnd f`),

a principal fibration with fibre `U(Ω G)`, `Ω G = ker (pq G)`:

* `kAct f : U(Ω G) × KE f ⟶ KE f`, `(ω, (x, b)) ↦ (x + ω, b)`;
* `kDif f : KE f ×_B KE f ⟶ U(Ω G)`, `((x, b), (x', b)) ↦ x - x'`;
* **`kPrincipal f hG b₀`**: these form a `PrincipalAct` based at `e₀ = (x₀, b₀)` with `x₀` any
  lift of `f b₀`;
* `kq_surjective`: `FPsnd f` is surjective in every degree.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal SSet
  SSet.modelCategoryQuillen

variable {R : Type u} [CommRing R] (G : SimplicialObject (ModuleCat.{u} R))

/-- `U(pq G) : U(P0 G) ⟶ U G`. -/
abbrev kPq : U (P0 G) ⟶ U G := Umap (pq G)

variable {G} {B : SSet.{u}} (f : B ⟶ U G)

/-- **The killing model** `U(P0 G) ×_{U G} B`. -/
abbrev KE : SSet.{u} := FP (kPq G) f

/-- Its projection to `B`. -/
abbrev kq : KE f ⟶ B := FPsnd f

lemma pq_ker {p : SimplexCategoryᵒᵖ} (ω : (ΩN G).obj p) : ((pq G).app p).hom ω.1 = 0 := ω.2

/-- The action `(ω, (x, b)) ↦ (x + ω, b)`. -/
def kAct : U (ΩN G) ⊗ KE f ⟶ KE f where
  app p := TypeCat.ofHom fun z => ⟨((z.2.1.1 : (P0 G).obj p) + (z.1 : (ΩN G).obj p).1, z.2.1.2), by
    change ((pq G).app p).hom ((z.2.1.1 : (P0 G).obj p) + (z.1 : (ΩN G).obj p).1) = f.app p z.2.1.2
    rw [map_add, pq_ker, add_zero]
    exact z.2.2⟩
  naturality p p' θ := by
    ext z
    refine Subtype.ext (Prod.ext ?_ rfl)
    change ((P0 G).map θ).hom (z.2.1.1 : (P0 G).obj p) +
        (((ΩN G).map θ).hom (z.1 : (ΩN G).obj p)).1 =
      ((P0 G).map θ).hom ((z.2.1.1 : (P0 G).obj p) + (z.1 : (ΩN G).obj p).1)
    rw [map_add]
    rfl

lemma kAct_q : kAct f ≫ kq f = snd _ _ ≫ kq f := rfl

lemma kq_eq {p : SimplexCategoryᵒᵖ} (z : (FP (kq f) (kq f)).obj p) : z.1.1.1.2 = z.1.2.1.2 := z.2

/-- The difference `((x, b), (x', b)) ↦ x - x'`. -/
def kDif : FP (kq f) (kq f) ⟶ U (ΩN G) where
  app p := TypeCat.ofHom fun z => ⟨(z.1.1.1.1 : (P0 G).obj p) - (z.1.2.1.1 : (P0 G).obj p), by
    rw [LinearMap.mem_ker, map_sub]
    have h1 : ((pq G).app p).hom (z.1.1.1.1 : (P0 G).obj p) = f.app p z.1.1.1.2 := z.1.1.2
    have h2 : ((pq G).app p).hom (z.1.2.1.1 : (P0 G).obj p) = f.app p z.1.2.1.2 := z.1.2.2
    rw [h1, h2, kq_eq f z, sub_self]⟩
  naturality p p' θ := by
    ext z
    apply Subtype.ext
    change ((P0 G).map θ).hom (z.1.1.1.1 : (P0 G).obj p) - ((P0 G).map θ).hom
      (z.1.2.1.1 : (P0 G).obj p) = ((P0 G).map θ).hom ((z.1.1.1.1 : (P0 G).obj p) -
        (z.1.2.1.1 : (P0 G).obj p))
    rw [map_sub]

variable (hG : Subsingleton ((moore G).homology 0)) (b₀ : B _⦋0⦌)

include hG in
lemma exists_lift_b₀ : ∃ x : (P0 G) _⦋0⦌, ((pq G).app _).hom x = f.app _ b₀ :=
  pq_surjective G hG _ (f.app _ b₀)

/-- The base point `e₀ = (x₀, b₀)`. -/
def ke₀ : (KE f) _⦋0⦌ := ⟨((exists_lift_b₀ f hG b₀).choose, b₀), (exists_lift_b₀ f hG b₀).choose_spec⟩

/-- **The killing model is principal** with fibre `U(Ω G)`. -/
def kPrincipal : PrincipalAct (kq f) (ke₀ f hG b₀) (U (ΩN G)) (zeroV (ΩN G)) where
  act := kAct f
  act_q := kAct_q f
  dif := kDif f
  dif_act := by
    ext p z
    apply Subtype.ext
    change ((z.2.1.1 : (P0 G).obj p) + (z.1 : (ΩN G).obj p).1) - (z.2.1.1 : (P0 G).obj p) =
      (z.1 : (ΩN G).obj p).1
    rw [add_sub_cancel_left]
  act_dif := by
    ext p z
    refine Subtype.ext (Prod.ext ?_ (kq_eq f z).symm)
    change (z.1.2.1.1 : (P0 G).obj p) + ((z.1.1.1.1 : (P0 G).obj p) - (z.1.2.1.1 : (P0 G).obj p)) =
      (z.1.1.1.1 : (P0 G).obj p)
    rw [add_sub_cancel]
  dif_pt := by
    apply Subtype.ext
    change (ke₀ f hG b₀).1.1 - (ke₀ f hG b₀).1.1 = (0 : (P0 G) _⦋0⦌)
    rw [sub_self]

include hG in
/-- The projection of the killing model is surjective in every degree. -/
lemma kq_surjective (p : SimplexCategoryᵒᵖ) : Function.Surjective ((kq f).app p) := by
  intro b
  obtain ⟨x, hx⟩ := pq_surjective G hG p (f.app p b)
  exact ⟨⟨(x, b), hx⟩, rfl⟩

include hG in
lemma fibration_Pq : Fibration (kPq G) :=
  fibration_Umap_of_surjective (pq G) (pq_surjective G hG)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
