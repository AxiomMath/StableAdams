module

public import StableAdams.AlgebraicTopology.GammaSpace.Graded.FiberwiseSegal
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategoryNormalized

@[expose] public section

/-!
# Finite degreewise products of simplicial sets

* `piSSetπ`, `piSSetMap`, `piSSetIso` (the degreewise product is the categorical product) and `weq_piSSetMap`
  (finite products of weak equivalences, from `weq_piMap`);
* `isIso_of_subsingleton`: a map of degreewise subsingleton simplicial sets with degreewise nonempty
  source is an isomorphism.
-/

open CategoryTheory CategoryTheory.Limits Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma AlgebraicGeometry

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.PointNerve

section products

variable {ι : Type} (F : ι → SSet.{u})

/-- The projections of the degreewise product. -/
def piSSetπ (i : ι) : piSSet F ⟶ F i where
  app _ := TypeCat.ofHom fun x => x i
  naturality _ _ _ := rfl

/-- The degreewise product of maps. -/
def piSSetMap {F F' : ι → SSet.{u}} (f : ∀ i, F i ⟶ F' i) : piSSet F ⟶ piSSet F' :=
  piSSetLift fun i => piSSetπ F i ≫ f i

/-- **The degreewise product is the categorical product.** -/
def piSSetIso : piSSet F ≅ ∏ᶜ F where
  hom := Pi.lift (piSSetπ F)
  inv := piSSetLift (Pi.π F)
  hom_inv_id := NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ K) : _ → _)) (Pi.lift_comp_π (piSSetπ F) i)) x)
  inv_hom_id := Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    rfl

theorem piSSetMap_conj {F F' : ι → SSet.{u}} (f : ∀ i, F i ⟶ F' i) :
    piSSetMap f = (piSSetIso F).hom ≫ Limits.Pi.map f ≫ (piSSetIso F').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine Pi.hom_ext _ _ fun i => ?_
  rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
  change piSSetMap f ≫ Pi.lift (piSSetπ F') ≫ Pi.π F' i = Pi.lift (piSSetπ F) ≫ Pi.π F i ≫ f i
  rw [Pi.lift_comp_π, ← Category.assoc, Pi.lift_comp_π]
  rfl

/-- **A finite degreewise product of weak equivalences is a weak equivalence.** -/
theorem weq_piSSetMap {n : ℕ} {F F' : Fin n → SSet.{u}} (f : ∀ i, F i ⟶ F' i)
    (hf : ∀ i, SSetW.IsWeakEquivalence (f i)) : SSetW.IsWeakEquivalence (piSSetMap f) := by
  rw [piSSetMap_conj]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    ((StableAdams.SectionedFibrationClassification.ProdWeak.weq_piMap n f hf).comp (SSetW.isWeakEquivalence_of_isIso _))

/-- A map of degreewise subsingletons with nonempty source is an isomorphism (generic). -/
theorem isIso_of_subsingleton {X Y : SSet.{u}} (f : X ⟶ Y) (hX : ∀ k, Subsingleton (X.obj k))
    (hY : ∀ k, Subsingleton (Y.obj k)) (hn : ∀ k, Nonempty (X.obj k)) : IsIso f :=
  (NatTrans.isIso_iff_isIso_app _).2 fun k => (isIso_iff_bijective _).2
    ⟨fun _ _ _ => (hX k).elim _ _, fun _ => ⟨(hn k).some, (hY k).elim _ _⟩⟩

end products

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B))
  (hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)) (E0 : C.FullSubcategory ⥤ SSet.{v}) (hT : C ptSimp)
  (e : (E0.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))

end StableAdams.ArithmeticFractureSquare.PointNerve
