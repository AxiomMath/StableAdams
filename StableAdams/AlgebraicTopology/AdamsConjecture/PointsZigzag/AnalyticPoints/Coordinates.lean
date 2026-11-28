module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.RigidSection
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.FiniteProducts
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic points of the `ℂ`-form rigid nerves in coordinates

* `piPtHomeo`: analytic points of a categorical product `∏ᶜ` over `Fin r` are the products of the analytic points
  (through the ordered product `finProd`, `piFinIso`, and `finProdPtHomeo`), coordinatewise by the
  projections (`piPtHomeo_apply`).
* `nervePtHomeo`: the degree-`s` analytic points of the rigid nerve `D_J^S` of the `ℂ`-form are a point of `O_{J,S}`
  and `s` points of `K_J` (`nervePtHomeo_fst/snd`: the actual nerve projections, matching `nervePts` at
  the unit object).
* `oisPtHomeo`: analytic points of `O_{J,S}` for every support `S` (`oiPtHomeo` treats `S = univ`) are the
  singleton coordinates over `S` and the comparison coordinates (`oisPtHomeo_fst/snd`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-- The categorical product over `Fin r` is the ordered finite product. -/
def piFinIso {r : ℕ} (f : Fin r → Over SpecC) : ∏ᶜ f ≅ finProd r f where
  hom := finLift f fun k => Pi.π f k
  inv := Pi.lift fun k => finπ f k
  hom_inv_id := by
    apply Pi.hom_ext; intro k
    simp
  inv_hom_id := by
    apply finProd_ext; intro k
    simp

/-- **Analytic points of a categorical product over `Fin r`.** -/
def piPtHomeo {r : ℕ} (f : Fin r → Over SpecC) : Pt (∏ᶜ f).hom ≃ₜ ∀ k, Pt (f k).hom :=
  (TopCat.homeoOfIso (ptFunctor.mapIso (piFinIso f))).trans (finProdPtHomeo f)

theorem piPtHomeo_apply {r : ℕ} (f : Fin r → Over SpecC) (x : Pt (∏ᶜ f).hom) (k : Fin r) :
    piPtHomeo f x k = (ptE _).symm (ptE _ x ≫ Pi.π f k) := by
  refine (finProdPtHomeo_apply f _ k).trans (congrArg _ ?_)
  change (ptE _ x ≫ (piFinIso f).hom) ≫ finπ f k = ptE _ x ≫ Pi.π f k
  rw [Category.assoc]
  simp [piFinIso]

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **Analytic points of a degree of the rigid nerve**: a point of `O_{J,S}` and `s` points of `K_J`. -/
def nervePtHomeo (s : SimplexCategoryᵒᵖ) :
    Pt ((rigN fixedSN J S).obj s).hom ≃ₜ Pt (fixedSN.OIS J s S).hom × (Fin s.unop.len → Pt (fixedSN.KI J).hom) :=
  (prodPtHomeomorph _ _).trans ((Homeomorph.refl _).prodCongr (piPtHomeo _))

theorem nervePtHomeo_fst (s : SimplexCategoryᵒᵖ) (x : Pt ((rigN fixedSN J S).obj s).hom) :
    (nervePtHomeo J S s x).1 = (ptE _).symm (ptE _ x ≫ fst _ _) := rfl

theorem nervePtHomeo_snd (s : SimplexCategoryᵒᵖ) (x : Pt ((rigN fixedSN J S).obj s).hom) (k : Fin s.unop.len) :
    (nervePtHomeo J S s x).2 k = (ptE _).symm (ptE _ x ≫ snd _ _ ≫ Pi.π _ k) := by
  change piPtHomeo _ _ k = _
  rw [piPtHomeo_apply]
  rfl

/-- The analytic comparison-group coordinates `H_J(ℂ)`. -/
abbrev KHsn : Type := ∀ k : Fin (Fintype.card (CompSub n)), fixedSN.GP (muI J (compEnum n k).1)

/-- **Analytic points of `O_{J,S}`**: the singleton coordinates over the support and the comparison coordinates. -/
def oisPtHomeo (s : SimplexCategoryᵒᵖ) :
    Pt (fixedSN.OIS J s S).hom ≃ₜ (∀ k : Fin S.card, fixedSN.XP (J (sEnum S k)) s) × KHsn J :=
  (prodPtHomeomorph _ _).trans (Homeomorph.prodCongr (finProdPtHomeo _) (finProdPtHomeo _))

theorem oisPtHomeo_fst (s : SimplexCategoryᵒᵖ) (x : Pt (fixedSN.OIS J s S).hom) (k : Fin S.card) :
    (oisPtHomeo J S s x).1 k = (ptE _).symm (ptE _ x ≫ fixedSN.xc J s S k) :=
  finProdPtHomeo_apply _ _ k

theorem oisPtHomeo_snd (s : SimplexCategoryᵒᵖ) (x : Pt (fixedSN.OIS J s S).hom) (k) :
    (oisPtHomeo J S s x).2 k = (ptE _).symm (ptE _ x ≫ fixedSN.cc J s S ≫ finπ _ k) :=
  finProdPtHomeo_apply _ _ k

end StableAdams.ArithmeticFractureSquare.PointNerve
