module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Basic
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.LiftingProperty
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps into truncated totalizations

Maps `K ⟶ Tot_P Z` correspond to maps of `P`-indexed diagrams `P.ι ⋙ (K ⊗ Δ[•]) ⟶ P.ι ⋙ Z`
(`toTotP` and `fromTotP`, mutually inverse by `toTotP_fromTotP` and `fromTotP_toTotP`), naturally
in `K` (`comp_toTotP`, `fromTotP_comp_left`) and compatibly with restriction along `P ≤ Q`
(`fromTotP_comp_totPRestr`). Consequently lifting problems against the tower maps
`Tot_Q Z ⟶ Tot_P Z` become extension problems of diagram maps (`hasLiftingProperty_totPRestr`).

This is the truncated analogue of `StableAdams.ArithmeticFractureSquare.BKCoefficient.{toTot, fromTot}`, whose proofs are
followed verbatim.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient SSet

variable {P : ObjectProperty SimplexCategory}

/-- A map `P.ι ⋙ (K ⊗ Δ[•]) ⟶ P.ι ⋙ Z` gives `K ⟶ Tot_P Z`. -/
def toTotP {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
    (φ : P.ι ⋙ tensorDelta K ⟶ P.ι ⋙ Z) : K ⟶ (TotP P).obj Z where
  app r := TypeCat.ofHom fun σ =>
    (Functor.whiskerLeft P.ι (tensorDeltaMap (yonedaEquiv.symm σ)) ≫ φ :
      P.ι ⋙ cyl.obj r.unop ⟶ P.ι ⋙ Z)
  naturality r r' f := by
    refine TypeCat.homEquiv.injective (funext fun σ => ?_)
    change Functor.whiskerLeft P.ι (tensorDeltaMap (yonedaEquiv.symm (K.map f σ))) ≫ φ =
      Functor.whiskerLeft P.ι (cyl.map f.unop) ≫
        Functor.whiskerLeft P.ι (tensorDeltaMap (yonedaEquiv.symm σ)) ≫ φ
    have e : yonedaEquiv.symm (K.map f σ) = SSet.stdSimplex.map f.unop ≫ yonedaEquiv.symm σ :=
      (yonedaEquiv_symm_naturality_left f.unop σ).symm
    rw [e, tensorDeltaMap_comp, Functor.whiskerLeft_comp, Category.assoc]
    rfl

lemma toTotP_app {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
    (φ : P.ι ⋙ tensorDelta K ⟶ P.ι ⋙ Z) (r : SimplexCategoryᵒᵖ) (σ : K.obj r) :
    ((toTotP φ).app r σ : P.ι ⋙ cyl.obj r.unop ⟶ P.ι ⋙ Z) =
      Functor.whiskerLeft P.ι (tensorDeltaMap (yonedaEquiv.symm σ)) ≫ φ := rfl

/-- One component of `fromTotP`. -/
def fromTotPApp {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (ψ : K ⟶ (TotP P).obj Z)
    (n : P.FullSubcategory) : K ⊗ SSet.stdSimplex.obj n.obj ⟶ Z.obj n.obj where
  app k := TypeCat.ofHom fun z =>
    (((ψ.app k z.1 : P.ι ⋙ cyl.obj k.unop ⟶ P.ι ⋙ Z)).app n).app k (idSimp k, z.2)
  naturality k k' θ := by
    refine TypeCat.homEquiv.injective (funext fun z => ?_)
    change (((ψ.app k' (K.map θ z.1) : P.ι ⋙ cyl.obj k'.unop ⟶ P.ι ⋙ Z)).app n).app k'
        (idSimp k', (SSet.stdSimplex.obj n.obj).map θ z.2) =
      (Z.obj n.obj).map θ
        ((((ψ.app k z.1 : P.ι ⋙ cyl.obj k.unop ⟶ P.ι ⋙ Z)).app n).app k (idSimp k, z.2))
    have hψ : ψ.app k' (K.map θ z.1) = ((TotP P).obj Z).map θ (ψ.app k z.1) :=
      congrArg (fun g => g z.1) (congrArg TypeCat.Hom.hom (ψ.naturality θ))
    rw [hψ]
    exact congrArg (fun g => g (idSimp k, z.2))
      (congrArg TypeCat.Hom.hom
        ((((ψ.app k z.1 : P.ι ⋙ cyl.obj k.unop ⟶ P.ι ⋙ Z)).app n).naturality θ))

/-- A map `K ⟶ Tot_P Z` gives `P.ι ⋙ (K ⊗ Δ[•]) ⟶ P.ι ⋙ Z`. -/
def fromTotP {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (ψ : K ⟶ (TotP P).obj Z) :
    P.ι ⋙ tensorDelta K ⟶ P.ι ⋙ Z where
  app n := fromTotPApp ψ n
  naturality n m α := by
    ext k z
    exact congrArg (fun g => g (idSimp k, z.2))
      (congrArg TypeCat.Hom.hom (NatTrans.congr_app
        (((ψ.app k z.1 : P.ι ⋙ cyl.obj k.unop ⟶ P.ι ⋙ Z)).naturality α) k))

lemma fromTotP_app_app {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
    (ψ : K ⟶ (TotP P).obj Z) (n : P.FullSubcategory) (k : SimplexCategoryᵒᵖ)
    (z : (K ⊗ SSet.stdSimplex.obj n.obj).obj k) :
    ((fromTotP ψ).app n).app k z =
      (((ψ.app k z.1 : P.ι ⋙ cyl.obj k.unop ⟶ P.ι ⋙ Z)).app n).app k (idSimp k, z.2) := rfl

theorem toTotP_fromTotP {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
    (ψ : K ⟶ (TotP P).obj Z) : toTotP (fromTotP ψ) = ψ := by
  ext r σ : 4
  refine NatTrans.ext (funext fun n => ?_)
  ext k z
  change (((ψ.app k (K.map (SSet.stdSimplex.objEquiv z.1).op σ) :
      P.ι ⋙ cyl.obj k.unop ⟶ P.ι ⋙ Z)).app n).app k (idSimp k, z.2) =
    (((ψ.app r σ : P.ι ⋙ cyl.obj r.unop ⟶ P.ι ⋙ Z)).app n).app k z
  have hψ : ψ.app k (K.map (SSet.stdSimplex.objEquiv z.1).op σ) =
      ((TotP P).obj Z).map (SSet.stdSimplex.objEquiv z.1).op (ψ.app r σ) :=
    ConcreteCategory.congr_hom (ψ.naturality (SSet.stdSimplex.objEquiv z.1).op) σ
  rw [hψ]
  change (((ψ.app r σ : P.ι ⋙ cyl.obj r.unop ⟶ P.ι ⋙ Z)).app n).app k
      ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv z.1)).app k (idSimp k), z.2) = _
  rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]
  rfl

theorem fromTotP_toTotP {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
    (φ : P.ι ⋙ tensorDelta K ⟶ P.ι ⋙ Z) : fromTotP (toTotP φ) = φ := by
  ext n k z
  change (φ.app n).app k ((yonedaEquiv.symm z.1).app k (idSimp.{u} k), z.2) = (φ.app n).app k z
  congr 1
  refine Prod.ext ?_ rfl
  change K.map (SSet.stdSimplex.objEquiv.{u} (idSimp.{u} k)).op z.1 = z.1
  simp [idSimp]

lemma comp_toTotP {K' K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (f : K' ⟶ K)
    (φ : P.ι ⋙ tensorDelta K ⟶ P.ι ⋙ Z) :
    f ≫ toTotP φ = toTotP (Functor.whiskerLeft P.ι (tensorDeltaMap f) ≫ φ) := by
  ext r σ : 4
  change Functor.whiskerLeft P.ι (tensorDeltaMap (yonedaEquiv.symm (f.app r σ))) ≫ φ =
    Functor.whiskerLeft P.ι (tensorDeltaMap (yonedaEquiv.symm σ)) ≫
      Functor.whiskerLeft P.ι (tensorDeltaMap f) ≫ φ
  rw [← yonedaEquiv_symm_comp, tensorDeltaMap_comp, Functor.whiskerLeft_comp, Category.assoc]

lemma fromTotP_comp_left {K' K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (f : K' ⟶ K)
    (ψ : K ⟶ (TotP P).obj Z) :
    fromTotP (f ≫ ψ) = Functor.whiskerLeft P.ι (tensorDeltaMap f) ≫ fromTotP ψ := by
  ext n k z
  rfl

lemma fromTotP_comp_totPRestr {Q : ObjectProperty SimplexCategory} (h : P ≤ Q) {K : SSet.{u}}
    {Z : CosimplicialObject SSet.{u}} (ψ : K ⟶ (TotP Q).obj Z) :
    fromTotP (ψ ≫ (totPRestr h).app Z) = resP h (fromTotP ψ) := by
  ext n k z
  rfl

/-- **Lifting against `Tot_Q Z ⟶ Tot_P Z` is extension of diagram maps.** -/
theorem hasLiftingProperty_totPRestr {K L : SSet.{u}} (i : K ⟶ L)
    {Q : ObjectProperty SimplexCategory} (h : P ≤ Q) (Z : CosimplicialObject SSet.{u})
    (H : ∀ (u : Q.ι ⋙ tensorDelta K ⟶ Q.ι ⋙ Z) (v : P.ι ⋙ tensorDelta L ⟶ P.ι ⋙ Z),
      resP h u = Functor.whiskerLeft P.ι (tensorDeltaMap i) ≫ v →
      ∃ β : Q.ι ⋙ tensorDelta L ⟶ Q.ι ⋙ Z,
        Functor.whiskerLeft Q.ι (tensorDeltaMap i) ≫ β = u ∧ resP h β = v) :
    HasLiftingProperty i ((totPRestr h).app Z) := by
  refine ⟨fun {a b} sq => ?_⟩
  have e : resP h (fromTotP a) = Functor.whiskerLeft P.ι (tensorDeltaMap i) ≫ fromTotP b := by
    rw [← fromTotP_comp_totPRestr, sq.w, fromTotP_comp_left]
  obtain ⟨β, hβ₁, hβ₂⟩ := H _ _ e
  exact ⟨⟨{ l := toTotP β
            fac_left := by rw [comp_toTotP, hβ₁, toTotP_fromTotP]
            fac_right := by
              rw [← toTotP_fromTotP (toTotP β ≫ (totPRestr h).app Z),
                fromTotP_comp_totPRestr, fromTotP_toTotP, hβ₂, toTotP_fromTotP] }⟩⟩

end StableAdams.ArithmeticFractureSquare.BKCompleteness
