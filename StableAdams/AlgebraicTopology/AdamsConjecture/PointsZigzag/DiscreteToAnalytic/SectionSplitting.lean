module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.SectionFactors
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The section map of `ι^{top}` is a product of factor maps
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-- The product of two isomorphisms of simplicial spaces. -/
def topProdIso {Y Z Y' Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (e1 : Y ≅ Y') (e2 : Z ≅ Z') : topProd Y Z ≅ topProd Y' Z' where
  hom := topProdMap e1.hom e2.hom
  inv := topProdMap e1.inv e2.inv
  hom_inv_id := NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun p => Prod.ext
    (ConcreteCategory.congr_hom (e1.hom_inv_id_app s) p.1) (ConcreteCategory.congr_hom (e2.hom_inv_id_app s) p.2))
  inv_hom_id := NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun p => Prod.ext
    (ConcreteCategory.congr_hom (e1.inv_hom_id_app s) p.1) (ConcreteCategory.congr_hom (e2.inv_hom_id_app s) p.2))

lemma piMap_comp' {Ix : Type} {K L M : Ix → SSet.{0}} (f : ∀ i, K i ⟶ L i) (g : ∀ i, L i ⟶ M i) :
    StableAdams.ArithmeticFractureSquare.Bar.piMap f ≫ StableAdams.ArithmeticFractureSquare.Bar.piMap g = StableAdams.ArithmeticFractureSquare.Bar.piMap fun i => f i ≫ g i :=
  NatTrans.ext (funext fun _ => rfl)

lemma piMap_id' {Ix : Type} (K : Ix → SSet.{0}) : StableAdams.ArithmeticFractureSquare.Bar.piMap (fun i => 𝟙 (K i)) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => rfl)

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The analytic nerve space splits as sphere factor × `E H_J`. -/
def anActSplitIso : topDiag (anAct J S) ≅ topProd (topDiag (anSphAct J S)) (topDiag (anRegAct J)) :=
  NatIso.ofComponents (fun s => TopCat.isoOfHomeo (anSplitHomeo J S s))
      (fun α => ConcreteCategory.hom_ext _ _ fun p =>
        ConcreteCategory.congr_hom ((anSplitCoord J S).topDiagHom.naturality α) p) ≪≫ topDiagProdIso _ _

/-- **The full analytic splitting** of the nerve space of the analytic action. -/
def anFullSplit : topDiag (anAct J S) ≅
    topProd (topProd (topPi fun k : Fin S.card => topDiag (anXiAct fixedSN (J (sEnum S k))))
      (topDiag (trivTopAct (anCompGroup fixedSN J S)))) (topDiag (anRegAct J)) :=
  anActSplitIso J S ≪≫ topProdIso (anSphSplitIso fixedSN J S) (Iso.refl _)

/-- The full splitting of the model rigid section. -/
def srcSplit (F : Type) [Field F] : ptDiag (oSimpData F J S) ≅
    StableAdams.ArithmeticFractureSquare.Bar.prodSSet (StableAdams.ArithmeticFractureSquare.Bar.prodSSet
      (StableAdams.ArithmeticFractureSquare.Bar.piSSet fun k : Fin S.card => ptDiag (sphData F (J (sEnum S k))))
      (ptDiag (trivData (compGroup F J S)))) (ptDiag (hSimpData F J)) :=
  splitIso F J S ≪≫ prodIsoOf (sphSplitIso F J S) (Iso.refl _)

/-- The full analytic splitting on diagonal singular sets. -/
def tgtSplit : diagSing (topDiag (anAct J S)) ≅
    StableAdams.ArithmeticFractureSquare.Bar.prodSSet (StableAdams.ArithmeticFractureSquare.Bar.prodSSet
      (StableAdams.ArithmeticFractureSquare.Bar.piSSet fun k : Fin S.card => diagSing (topDiag (anXiAct fixedSN (J (sEnum S k)))))
      (diagSing (topDiag (trivTopAct (anCompGroup fixedSN J S))))) (diagSing (topDiag (anRegAct J))) :=
  bisimplicialDiag.mapIso (Functor.isoWhiskerRight (anFullSplit J S) TopCat.toSSet) ≪≫ diagSingProdIso _ _ ≪≫
    prodIsoOf (diagSingProdIso _ _ ≪≫ prodIsoOf (diagSingPiIso _) (Iso.refl _)) (Iso.refl _)

/-- The full analytic splitting on underlying nerves. -/
def Wsplit : ptDiag (anAct J S).D ⟶
    StableAdams.ArithmeticFractureSquare.Bar.prodSSet (StableAdams.ArithmeticFractureSquare.Bar.prodSSet
      (StableAdams.ArithmeticFractureSquare.Bar.piSSet fun k : Fin S.card => ptDiag (anXiAct fixedSN (J (sEnum S k))).D)
      (ptDiag (trivTopAct (anCompGroup fixedSN J S)).D)) (ptDiag (anRegAct J).D) :=
  Functor.whiskerRight (anFullSplit J S).hom (forget TopCat)

/-- **The analytic-to-model bijection is the product of the factor bijections.** -/
theorem Θ_split :
    (Θ J S).ptDiagHom ≫ (srcSplit J S ℂ).hom =
      Wsplit J S ≫
        StableAdams.ArithmeticFractureSquare.Bar.prodMap (StableAdams.ArithmeticFractureSquare.Bar.prodMap
          (StableAdams.ArithmeticFractureSquare.Bar.piMap fun k : Fin S.card => (θX (J (sEnum S k))).ptDiagHom) (θComp J S).ptDiagHom)
          (θH J).ptDiagHom :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- **Constant simplices commute with the splittings.** -/
theorem cs_split :
    csA (anAct J S) ≫ (tgtSplit J S).hom =
      Wsplit J S ≫
        StableAdams.ArithmeticFractureSquare.Bar.prodMap (StableAdams.ArithmeticFractureSquare.Bar.prodMap
          (StableAdams.ArithmeticFractureSquare.Bar.piMap fun k : Fin S.card => csA (anXiAct fixedSN (J (sEnum S k))))
          (csA (trivTopAct (anCompGroup fixedSN J S)))) (csA (anRegAct J)) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end StableAdams.ArithmeticFractureSquare.PointNerve
