module

public import StableAdams.AlgebraicTopology.Completion.Product.BicosimplicialMatching
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The joint linear structure of an affine resolution of a pointed cosimplicial object

Supporting API for `affine-completion-finite-product-projections`: the linearity calculation of
`proof-double-affine-resolution-product-span` ("the outer affine module structure is the
translation by its induced basepoint").

For a cosimplicial simplicial set `Z` with compatible vertices `z_j ∈ Z^j` (a
`PointedCosimplicial` structure; no other hypothesis) and a commutative ring `R`, the
bicosimplicial simplicial set `V^{j,i} = A_R^{i+1} Z^j` (`Z ⋙ resolutionFunctor A_R`) carries a
joint linear structure: translation by the iterated basepoint identifies `A_R^{i+1} Z^j` with the
augmentation-kernel module of `A_R^i Z^j`; inner codegeneracies and positive cofaces are the linear
maps of `affine-resolution-reedy-fibrancy`, and every outer operator is the pushforward along a
pointed map. Consequently both iterated totalizations `j ↦ Tot_i V` and `i ↦ Tot_j V` are Reedy
fibrant (`affine_double_reedyFibrant`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.AffineProducts

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.Totalization Finsupp

/-- A cosimplicial simplicial set with a compatible family of vertices. -/
structure PointedCosimplicial (Z : CosimplicialObject SSet.{u}) where
  /-- The vertex of `Z^j`. -/
  pt : ∀ j : ℕ, (Z.obj ⦋j⦌) _⦋0⦌
  /-- Every cosimplicial operator preserves the vertices. -/
  map_pt : ∀ {j j' : ℕ} (α : ⦋j⦌ ⟶ ⦋j'⦌), (Z.map α).app _ (pt j) = pt j'

variable (R : Type u) [CommRing R]

/-- Pushforward along a pointed map is compatible with translation. -/
lemma KMap_eK {S S' : SSet.{u}} (g : S ⟶ S') (b : ∀ p, S.obj p)
    (hb : ∀ {p p'} (θ : p ⟶ p'), S.map θ (b p) = b p') (b' : ∀ p, S'.obj p)
    (hb' : ∀ {p p'} (θ : p ⟶ p'), S'.map θ (b' p) = b' p') (hg : ∀ p, g.app p (b p) = b' p) :
    Functor.whiskerRight (KMap (R := R) g) (forget _) ≫ (eK R S' b' hb').hom =
      (eK R S b hb).hom ≫ (simplicialMonad R).map g := by
  ext p k
  apply Subtype.ext
  change mapDomain (g.app p) k.1 + single (b' p) 1 = mapDomain (g.app p) (k.1 + single (b p) 1)
  rw [mapDomain_add, mapDomain_single, hg]

/-- Basepoints of iterated affine spaces are preserved by `A^i` of a pointed map. -/
lemma pwMap_bp {X Y : SSet.{u}} (φ : X ⟶ Y) (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌)
    (hφ : φ.app _ x₀ = y₀) (i : ℕ) (p : SimplexCategoryᵒᵖ) :
    (pwMap (simplicialMonad R) i φ).app p (bp R X x₀ i p) = bp R Y y₀ i p := by
  have h := congrArg (fun g => g.app p (x0p X x₀ p))
    (wordMap_natural (simplicialMonad R) X φ (Fin.elim0 : Fin 0 → Fin i) (monotone_elim0 _))
  change (pwMap (simplicialMonad R) i φ).app p (bp R X x₀ i p) =
    (wordMap (simplicialMonad R) Y 0 i _ _).app p (φ.app p (x0p X x₀ p)) at h
  rw [h]
  change _ = (wordMap (simplicialMonad R) Y 0 i _ _).app p (x0p Y y₀ p)
  congr 1
  rw [x0p, x0p, ← hφ]
  exact NatTrans.naturality_apply φ _ x₀

variable {Z : CosimplicialObject SSet.{u}} (P : PointedCosimplicial Z)

/-- The bicosimplicial affine resolution `V^{j,i} = A_R^{i+1} Z^j`. -/
abbrev affineDouble (Z : CosimplicialObject SSet.{u}) :
    SimplexCategory ⥤ CosimplicialObject SSet.{u} :=
  Z ⋙ resolutionFunctor (simplicialMonad R)

lemma outer_comm {j j' : ℕ} (α : ⦋j⦌ ⟶ ⦋j'⦌) (i : ℕ) :
    Functor.whiskerRight (KMap (R := R) (pwMap (simplicialMonad R) i (Z.map α))) (forget _) ≫
        (eK R _ (bp R (Z.obj ⦋j'⦌) (P.pt j') i) (bp_map R _ _ i)).hom =
      (eK R _ (bp R (Z.obj ⦋j⦌) (P.pt j) i) (bp_map R _ _ i)).hom ≫
        ((affineDouble R Z).map α).app ⦋i⦌ :=
  KMap_eK R _ _ _ _ _ fun p => pwMap_bp R (Z.map α) (P.pt j) (P.pt j') (P.map_pt α) i p

/-- **The joint linear structure of `A_R^{i+1} Z^j`.** -/
def affineJoint : JointLinear R (affineDouble R Z) where
  M j i := KMod R (pw (simplicialMonad R) i (Z.obj ⦋j⦌))
  e j i := eK R _ (bp R (Z.obj ⦋j⦌) (P.pt j) i) (bp_map R _ _ i)
  sI j i a := (linearStructure R (Z.obj ⦋j⦌) (P.pt j)).s i a
  sI_comm j i a := (linearStructure R (Z.obj ⦋j⦌) (P.pt j)).s_comm i a
  dI j i a ha := (linearStructure R (Z.obj ⦋j⦌) (P.pt j)).d i a ha
  dI_comm j i a ha := (linearStructure R (Z.obj ⦋j⦌) (P.pt j)).d_comm i a ha
  sO _ i b := KMap (pwMap (simplicialMonad R) i (Z.map (SimplexCategory.σ b)))
  sO_comm _ i b := outer_comm R P (SimplexCategory.σ b) i
  dO _ i b _ := KMap (pwMap (simplicialMonad R) i (Z.map (SimplexCategory.δ b)))
  dO_comm _ i b _ := outer_comm R P (SimplexCategory.δ b) i

include P in
/-- **Both iterated totalizations of the double affine resolution are Reedy fibrant**: the
outer one `j ↦ F_R(Z^j) = Tot_i A_R^{i+1} Z^j` and the inner one `i ↦ Tot_j A_R^{i+1} Z^j`. -/
theorem affine_double_reedyFibrant :
    ReedyFibrant (affineDouble R Z ⋙ Tot) ∧ ReedyFibrant ((affineDouble R Z).flip ⋙ Tot) :=
  ⟨(affineJoint R P).reedyFibrant_tot, (affineJoint R P).reedyFibrant_tot_flip⟩

/-! ### Pointed resolutions and their products -/

variable {R}

/-- The affine resolution of a pointed simplicial set is pointed by the iterated units. -/
def resolutionPointed (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    PointedCosimplicial (resolution (simplicialMonad R) X) where
  pt j := bp R X x₀ (j + 1) (op ⦋0⦌)
  map_pt _ := wordMap_bp R X x₀ _ _ _

/-- Products of pointed cosimplicial objects are pointed. -/
def tensorPointed {Z Z' : CosimplicialObject SSet.{u}} (P : PointedCosimplicial Z)
    (P' : PointedCosimplicial Z') : PointedCosimplicial (Z ⊗ Z') where
  pt j := (P.pt j, P'.pt j)
  map_pt α := Prod.ext (P.map_pt α) (P'.map_pt α)

end StableAdams.ArithmeticFractureSquare.AffineProducts
