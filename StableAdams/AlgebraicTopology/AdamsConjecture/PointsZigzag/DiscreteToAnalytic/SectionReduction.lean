module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionSplitting
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.TopologicalRegularAction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reduction of the section maps of `ι^{top}` to the sphere and complement factors

For every grading `J` and rigid subset `S`, the section map `teichRigPts E J S ≫ topNat` of the topological
Teichmüller arrow `ι^{top}` is an `R`-chain quasi-isomorphism as soon as every per-coordinate sphere map
`sphFactorMap E i` (`i = J t_k`) and the complementary bar map `compFactorMap E J S` are
(`chainQI_iotaTopSec_of_factors`). The comparison-group factor needs no hypothesis (`E H` contractible).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-! ### Inverses of products of maps -/

section inv

instance isIso_prodMap {K L Z W : SSet.{0}} (f : K ⟶ L) (g : Z ⟶ W) [IsIso f] [IsIso g] :
    IsIso (StableAdams.ArithmeticFractureSquare.Bar.prodMap f g) :=
  ⟨StableAdams.ArithmeticFractureSquare.Bar.prodMap (inv f) (inv g), by rw [prodMap_comp', IsIso.hom_inv_id, IsIso.hom_inv_id, prodMap_id'],
    by rw [prodMap_comp', IsIso.inv_hom_id, IsIso.inv_hom_id, prodMap_id']⟩

lemma inv_prodMap {K L Z W : SSet.{0}} (f : K ⟶ L) (g : Z ⟶ W) [IsIso f] [IsIso g] :
    have := isIso_prodMap f g
    inv (StableAdams.ArithmeticFractureSquare.Bar.prodMap f g) = StableAdams.ArithmeticFractureSquare.Bar.prodMap (inv f) (inv g) := by
  have := isIso_prodMap f g
  exact IsIso.inv_eq_of_hom_inv_id (by rw [prodMap_comp', IsIso.hom_inv_id, IsIso.hom_inv_id, prodMap_id'])

instance isIso_piMap {Ix : Type} {K L : Ix → SSet.{0}} (f : ∀ i, K i ⟶ L i) [∀ i, IsIso (f i)] :
    IsIso (StableAdams.ArithmeticFractureSquare.Bar.piMap f) :=
  ⟨StableAdams.ArithmeticFractureSquare.Bar.piMap fun i => inv (f i), by
    rw [piMap_comp']; simp only [IsIso.hom_inv_id]; exact piMap_id' _, by
    rw [piMap_comp']; simp only [IsIso.inv_hom_id]; exact piMap_id' _⟩

lemma inv_piMap {Ix : Type} {K L : Ix → SSet.{0}} (f : ∀ i, K i ⟶ L i) [∀ i, IsIso (f i)] :
    have := isIso_piMap f
    inv (StableAdams.ArithmeticFractureSquare.Bar.piMap f) = StableAdams.ArithmeticFractureSquare.Bar.piMap fun i => inv (f i) := by
  have := isIso_piMap f
  exact IsIso.inv_eq_of_hom_inv_id (by rw [piMap_comp']; simp only [IsIso.hom_inv_id]; exact piMap_id' _)

end inv

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- **The per-coordinate sphere factor map of `ι^{top}`**: the Teichmüller map of `S^i_{hN_i}`, then the
analytic-to-model bijection inverted, then constant singular simplices. -/
def sphFactorMap (i : ℕ) :
    ptDiag (sphData (Fqbar q) i) ⟶ diagSing (topDiag (anXiAct fixedSN i)) :=
  (sphDataTeich E i).ptDiagHom ≫ inv (θX i).ptDiagHom ≫ csA _

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **The complementary bar factor map of `ι^{top}`**: `B(∏_{t ∉ S} N_{J t}(\overline{𝔽}_q)) →
diag Sing B(∏_{t ∉ S} N_{J t}(ℂ))`. -/
def compFactorMap : ptDiag (trivData (compGroup (Fqbar q) J S)) ⟶ diagSing (topDiag (trivTopAct (anCompGroup fixedSN J S))) :=
  (compTeich E J S).ptDiagHom ≫ inv (θComp J S).ptDiagHom ≫ csA _

/-- The comparison-group factor map of `ι^{top}`. -/
def hFactorMap : ptDiag (hSimpData (Fqbar q) J) ⟶ diagSing (topDiag (anRegAct J)) :=
  (hTeich E J).ptDiagHom ≫ inv (θH J).ptDiagHom ≫ csA (anRegAct J)

theorem secPt_Θ : secPt J S ≫ (Θ J S).ptDiagHom = (rigPtsIso ℂ J S).hom := by
  have := isIso_ptsCoordOIS ℂ J S
  rw [← cancel_mono (ptsCoordOIS ℂ J S).ptDiagHom, Category.assoc, Θ_ptsCoord, secPt_bcAnCoord]
  simp [rigPtsIso]

instance isIso_Θ : IsIso (Θ J S).ptDiagHom := by
  have : IsIso (secPt J S ≫ (Θ J S).ptDiagHom) := by rw [secPt_Θ]; infer_instance
  exact IsIso.of_isIso_comp_left (secPt J S) _

lemma rigPts_inv_secPt : (rigPtsIso ℂ J S).inv ≫ secPt J S = inv (Θ J S).ptDiagHom := by
  rw [Iso.inv_comp_eq, ← secPt_Θ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem teich_srcSplit :
    (teichCoord E J S).ptDiagHom ≫ (srcSplit J S ℂ).hom =
      (srcSplit J S (Fqbar q)).hom ≫ StableAdams.ArithmeticFractureSquare.Bar.prodMap (StableAdams.ArithmeticFractureSquare.Bar.prodMap
        (StableAdams.ArithmeticFractureSquare.Bar.piMap fun k : Fin S.card => (sphDataTeich E (J (sEnum S k))).ptDiagHom)
        (compTeich E J S).ptDiagHom) (hTeich E J).ptDiagHom :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- **The section map of `ι^{top}` is the product of its factor maps**, up to the splittings. -/
theorem iotaTopSec_split :
    (teichCoord E J S).ptDiagHom ≫ inv (Θ J S).ptDiagHom ≫ csA (anAct J S) ≫ (tgtSplit J S).hom =
      (srcSplit J S (Fqbar q)).hom ≫ StableAdams.ArithmeticFractureSquare.Bar.prodMap (StableAdams.ArithmeticFractureSquare.Bar.prodMap
        (StableAdams.ArithmeticFractureSquare.Bar.piMap fun k : Fin S.card => sphFactorMap E (J (sEnum S k)))
        (compFactorMap E J S)) (hFactorMap E J) := by
  have := isIso_prodMap (StableAdams.ArithmeticFractureSquare.Bar.piMap fun k : Fin S.card => (θX (J (sEnum S k))).ptDiagHom)
    (θComp J S).ptDiagHom
  have hP := isIso_prodMap (StableAdams.ArithmeticFractureSquare.Bar.prodMap
    (StableAdams.ArithmeticFractureSquare.Bar.piMap fun k : Fin S.card => (θX (J (sEnum S k))).ptDiagHom) (θComp J S).ptDiagHom)
    (θH J).ptDiagHom
  have hW : Wsplit J S =
      (Θ J S).ptDiagHom ≫ (srcSplit J S ℂ).hom ≫ inv (StableAdams.ArithmeticFractureSquare.Bar.prodMap (StableAdams.ArithmeticFractureSquare.Bar.prodMap
        (StableAdams.ArithmeticFractureSquare.Bar.piMap fun k : Fin S.card => (θX (J (sEnum S k))).ptDiagHom) (θComp J S).ptDiagHom)
        (θH J).ptDiagHom) := by
    rw [← Category.assoc, Θ_split, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [cs_split, hW]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [← Category.assoc, teich_srcSplit, Category.assoc,
    inv_prodMap, inv_prodMap, inv_piMap]
  rfl

variable (R : Type) [CommRing R]

/-- **Reduction of the section maps of `ι^{top}` to the sphere and complement factors.** -/
theorem chainQI_iotaTopSec_of_factors
    (hS : ∀ k : Fin S.card, StableAdams.ArithmeticFractureSquare.Bar.ChainQI R (sphFactorMap E (J (sEnum S k))))
    (hC : StableAdams.ArithmeticFractureSquare.Bar.ChainQI R (compFactorMap E J S)) :
    StableAdams.ArithmeticFractureSquare.Bar.ChainQI R (teichRigPts E J S ≫ topNat.app (rigC PZ CT hRT J S)) := by
  have hH : StableAdams.ArithmeticFractureSquare.Bar.ChainQI R (hFactorMap E J) :=
    chainQI_reg_to_diagSing R (HModel (Fqbar q) J) (KHsn J) (hFactorMap E J)
  have hP := StableAdams.ArithmeticFractureSquare.Bar.chainQI_prodMap R (StableAdams.ArithmeticFractureSquare.Bar.chainQI_prodMap R
    (StableAdams.ArithmeticFractureSquare.Bar.chainQI_piMap_fin R _ _ hS) hC) hH
  let Eiso : E0an.obj (rigC PZ CT hRT J S) ≅ _ := E0anRigIso J S ≪≫
    bisimplicialDiag.mapIso (Functor.isoWhiskerRight (anRigTopIso J S) TopCat.toSSet) ≪≫ tgtSplit J S
  have e : (teichRigPts E J S ≫ topNat.app (rigC PZ CT hRT J S)) ≫ Eiso.hom =
      (rigPtsIso (Fqbar q) J S).hom ≫ (srcSplit J S (Fqbar q)).hom ≫ StableAdams.ArithmeticFractureSquare.Bar.prodMap
        (StableAdams.ArithmeticFractureSquare.Bar.prodMap (StableAdams.ArithmeticFractureSquare.Bar.piMap fun k : Fin S.card => sphFactorMap E (J (sEnum S k)))
          (compFactorMap E J S)) (hFactorMap E J) := by
    rw [← iotaTopSec_split, ← rigPts_inv_secPt]
    have h1 : teichRigPts E J S = (rigPtsIso (Fqbar q) J S).hom ≫ (teichCoord E J S).ptDiagHom ≫
      (rigPtsIso ℂ J S).inv := rfl
    have h2 : Eiso.hom = (E0anRigIso J S).hom ≫ diagSingMap (anRigTopIso J S).hom ≫ (tgtSplit J S).hom := rfl
    rw [h1, h2]
    simp only [Category.assoc]
    have h3 : topNat.app (rigC PZ CT hRT J S) ≫ (E0anRigIso J S).hom ≫ diagSingMap (anRigTopIso J S).hom ≫
        (tgtSplit J S).hom = secPt J S ≫ csA (anAct J S) ≫ (tgtSplit J S).hom := rfl
    rw [h3]
  have hE : StableAdams.ArithmeticFractureSquare.Bar.ChainQI R ((teichRigPts E J S ≫ topNat.app (rigC PZ CT hRT J S)) ≫ Eiso.hom) := by
    rw [e]
    exact StableAdams.ArithmeticFractureSquare.Bar.chainQI_comp R (StableAdams.ArithmeticFractureSquare.Bar.chainQI_of_isIso R _)
      (StableAdams.ArithmeticFractureSquare.Bar.chainQI_comp R (StableAdams.ArithmeticFractureSquare.Bar.chainQI_of_isIso R _) hP)
  have e2 : teichRigPts E J S ≫ topNat.app (rigC PZ CT hRT J S) =
      ((teichRigPts E J S ≫ topNat.app (rigC PZ CT hRT J S)) ≫ Eiso.hom) ≫ Eiso.inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e2]
  exact StableAdams.ArithmeticFractureSquare.Bar.chainQI_comp R hE (StableAdams.ArithmeticFractureSquare.Bar.chainQI_of_isIso R _)

end StableAdams.ArithmeticFractureSquare.PointNerve
