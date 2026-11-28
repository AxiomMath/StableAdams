module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.AffineMonadProduct
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The product pairing on the Bousfield–Kan completion

The affine product `m(a, b) = a ⊗ b` makes the affine monad `A_R` on types a lax monoidal monad
for the cartesian structure, hence also its degreewise action on simplicial sets. The iterated
products give a map of coaugmented cosimplicial objects `C^• X ⊗ C^• Y ⟶ C^• (X ⊗ Y)`, and
composing its totalization with the inverse of `Tot(Z ⊗ W) ≅ Tot Z ⊗ Tot W` gives the natural
pairing `X^_p ⊗ Y^_p ⟶ (X ⊗ Y)^_p`, compatible with the completion units.
-/

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Affine

/-! ### The affine monad is a lax monoidal monad -/

variable (R : Type u) [CommRing R]

/-- The lax monoidal structure of `A_R` on `Type u`: `μ(a, b) = m(a, b)`, `ε(*) = [*]`. -/
instance monad_laxMonoidal : (monad R).toFunctor.LaxMonoidal where
  ε := TypeCat.ofHom fun _ => unit PUnit.unit
  μ X Y := TypeCat.ofHom fun p : A R X × A R Y => (mprod p.1 p.2 : A R (X × Y))
  μ_natural_left {X Y} f X' := by
    ext ⟨a, b⟩
    exact ((Amap_mprod (R := R) (⇑f) (id : X' → X') a b).trans
      (congrArg (mprod _) (Amap_id b))).symm
  μ_natural_right {X Y} X' f := by
    ext ⟨a, b⟩
    exact ((Amap_mprod (R := R) (id : X' → X') (⇑f) a b).trans
      (congrArg (mprod · _) (Amap_id a))).symm
  associativity X Y Z := by
    ext ⟨⟨a, b⟩, c⟩
    exact Amap_assoc_mprod a b c
  left_unitality X := by
    ext ⟨u, a⟩
    exact (Amap_snd_mprod _ a).symm
  right_unitality X := by
    ext ⟨a, u⟩
    exact (Amap_fst_mprod a _).symm

lemma monad_ε_apply (x : PUnit.{u + 1}) :
    Functor.LaxMonoidal.ε (monad R).toFunctor x = unit (R := R) PUnit.unit := rfl

lemma monad_μ_apply {X Y : Type u} (a : A R X) (b : A R Y) :
    Functor.LaxMonoidal.μ (monad R).toFunctor X Y (a, b) = mprod a b := rfl

instance monad_η_isMonoidal : NatTrans.IsMonoidal (monad R).η where
  unit := by ext ⟨⟩; rfl
  tensor X Y := by ext ⟨x, y⟩; exact (mprod_unit x y).symm

instance monad_μ_isMonoidal : NatTrans.IsMonoidal (monad R).μ where
  unit := by
    ext ⟨⟩
    change mult (Amap unit (unit (R := R) PUnit.unit)) = unit PUnit.unit
    rw [Amap_unit, mult_unit]
  tensor X Y := by ext ⟨u, v⟩; exact mult_Amap_mprod u v

/-! ### Degreewise transfer -/

section Postcomp

variable {C : Type v} {D : Type w} [Category C] [Category D] [MonoidalCategory C] (T : Monad C)

/-- A lax monoidal monad acts degreewise as a lax monoidal monad, with the pointwise structure. -/
instance postcomp_laxMonoidal [T.toFunctor.LaxMonoidal] :
    (Monad.postcomp (D := D) T).toFunctor.LaxMonoidal :=
  inferInstanceAs ((Functor.whiskeringRight D C C).obj T.toFunctor).LaxMonoidal

instance postcomp_η_isMonoidal [T.toFunctor.LaxMonoidal] [NatTrans.IsMonoidal T.η] :
    NatTrans.IsMonoidal (Monad.postcomp (D := D) T).η where
  unit := by ext d; exact NatTrans.IsMonoidal.unit (τ := T.η)
  tensor X Y := by ext d; exact NatTrans.IsMonoidal.tensor (τ := T.η) (X.obj d) (Y.obj d)

instance postcomp_μ_isMonoidal [T.toFunctor.LaxMonoidal] [NatTrans.IsMonoidal T.μ] :
    NatTrans.IsMonoidal (Monad.postcomp (D := D) T).μ where
  unit := by ext d; exact NatTrans.IsMonoidal.unit (τ := T.μ)
  tensor X Y := by ext d; exact NatTrans.IsMonoidal.tensor (τ := T.μ) (X.obj d) (Y.obj d)

end Postcomp

instance simplicialMonad_laxMonoidal : (simplicialMonad R).toFunctor.LaxMonoidal :=
  postcomp_laxMonoidal (monad R)

instance simplicialMonad_η_isMonoidal : NatTrans.IsMonoidal (simplicialMonad R).η :=
  postcomp_η_isMonoidal (monad R)

instance simplicialMonad_μ_isMonoidal : NatTrans.IsMonoidal (simplicialMonad R).μ :=
  postcomp_μ_isMonoidal (monad R)

/-- On `n`-simplices the product map of `A_R` on simplicial sets is the affine product. -/
lemma simplicialMonad_μ_app_apply (S S' : SSet.{u}) (n : SimplexCategoryᵒᵖ) (a : A R (S.obj n))
    (b : A R (S'.obj n)) :
    (Functor.LaxMonoidal.μ (simplicialMonad R).toFunctor S S').app n (a, b) = mprod a b := rfl

end StableAdams.ArithmeticFractureSquare.Affine

namespace StableAdams.ArithmeticFractureSquare.Totalization

open StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine SSet

/-! ### The pairing for a lax monoidal monad on simplicial sets -/

section General

variable (T : Monad SSet.{u}) [T.toFunctor.LaxMonoidal] [NatTrans.IsMonoidal T.η]
  [NatTrans.IsMonoidal T.μ]

/-- `Tot C_T^• X ⊗ Tot C_T^• Y ⟶ Tot C_T^• (X ⊗ Y)`: the inverse of the totalization product
isomorphism followed by the totalization of the iterated product maps. -/
def totPairing (X Y : SSet.{u}) :
    Tot.obj (resolution T X) ⊗ Tot.obj (resolution T Y) ⟶ Tot.obj (resolution T (X ⊗ Y)) :=
  (totProdIso _ _).inv ≫ Tot.map (productMap T X Y)

/-- The formula: compatible families `z_n, w_n` go to `m^{(n+1)} ∘ (z_n, w_n)`. -/
theorem totPairing_app_app (X Y : SSet.{u}) (r : SimplexCategoryᵒᵖ)
    (z : (Tot.obj (resolution T X)).obj r) (w : (Tot.obj (resolution T Y)).obj r)
    (n : SimplexCategory) :
    (((totPairing T X Y).app r (z, w) : cyl.obj r.unop ⟶ resolution T (X ⊗ Y))).app n =
      lift ((z : cyl.obj r.unop ⟶ resolution T X).app n)
          ((w : cyl.obj r.unop ⟶ resolution T Y).app n) ≫ iterProd T X Y (n.len + 1) := rfl

/-- Elementwise: a simplex `s` of `Δ[r] ⊗ Δ[n]` goes to `m^{(n+1)}(z_n(s), w_n(s))`. -/
theorem totPairing_app_app_app (X Y : SSet.{u}) (r : SimplexCategoryᵒᵖ)
    (z : (Tot.obj (resolution T X)).obj r) (w : (Tot.obj (resolution T Y)).obj r)
    (n : SimplexCategory) (k : SimplexCategoryᵒᵖ)
    (s : (SSet.stdSimplex.obj r.unop ⊗ SSet.stdSimplex.obj n).obj k) :
    (((totPairing T X Y).app r (z, w) : cyl.obj r.unop ⟶ resolution T (X ⊗ Y)).app n).app k s =
      (iterProd T X Y (n.len + 1)).app k
        (((z : cyl.obj r.unop ⟶ resolution T X).app n).app k s,
          ((w : cyl.obj r.unop ⟶ resolution T Y).app n).app k s) := rfl

/-- Naturality of the pairing in both variables. -/
theorem totPairing_natural {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    (Tot.map (resolutionMap T f) ⊗ₘ Tot.map (resolutionMap T g)) ≫ totPairing T X' Y' =
      totPairing T X Y ≫ Tot.map (resolutionMap T (f ⊗ₘ g)) := by
  rw [totPairing, totPairing, ← Category.assoc, totProdIso_inv_naturality, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, productMap_natural]

end General

/-! ### The completion pairing -/

variable (p : ℕ) [Fact p.Prime]

/-! ### The literal `𝔽_p` version in universe `0` -/

/-- The completion functor in universe `0`, `X ↦ Tot(C^•_{A_{ZMod p}} X)`. -/
def completionFunctor₀ : SSet.{0} ⥤ SSet.{0} :=
  resolutionFunctor (simplicialMonad (ZMod p)) ⋙ Tot

lemma completionFunctor₀_obj (X : SSet.{0}) : (completionFunctor₀ p).obj X = completion₀ p X := rfl

/-- The pairing `X^_p ⊗ Y^_p ⟶ (X ⊗ Y)^_p` for the literal `𝔽_p = ZMod p`. -/
def completionPairing₀ (X Y : SSet.{0}) :
    completion₀ p X ⊗ completion₀ p Y ⟶ completion₀ p (X ⊗ Y) :=
  totPairing (simplicialMonad (ZMod p)) X Y

lemma completionPairing₀_def (X Y : SSet.{0}) :
    completionPairing₀ p X Y =
      (totProdIso _ _).inv ≫ Tot.map (productMap (simplicialMonad (ZMod p)) X Y) := rfl

theorem completionPairing₀_app_app_app (X Y : SSet.{0}) (r : SimplexCategoryᵒᵖ)
    (z : (completion₀ p X).obj r) (w : (completion₀ p Y).obj r) (n : SimplexCategory)
    (k : SimplexCategoryᵒᵖ) (s : (SSet.stdSimplex.obj r.unop ⊗ SSet.stdSimplex.obj n).obj k) :
    (((completionPairing₀ p X Y).app r (z, w) :
        cyl.obj r.unop ⟶ resolution (simplicialMonad (ZMod p)) (X ⊗ Y)).app n).app k s =
      (iterProd (simplicialMonad (ZMod p)) X Y (n.len + 1)).app k
        (((z : cyl.obj r.unop ⟶ resolution (simplicialMonad (ZMod p)) X).app n).app k s,
          ((w : cyl.obj r.unop ⟶ resolution (simplicialMonad (ZMod p)) Y).app n).app k s) := rfl

theorem completionPairing₀_natural {X X' Y Y' : SSet.{0}} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((completionFunctor₀ p).map f ⊗ₘ (completionFunctor₀ p).map g) ≫ completionPairing₀ p X' Y' =
      completionPairing₀ p X Y ≫ (completionFunctor₀ p).map (f ⊗ₘ g) :=
  totPairing_natural (simplicialMonad (ZMod p)) f g

end StableAdams.ArithmeticFractureSquare.Totalization
