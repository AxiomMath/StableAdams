module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategoryRigidSectionMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Rigid-section morphisms from structurally natural families

`FullDomain.normRigSHom` builds a morphism of Γ-spaces with rigid sections from a natural
transformation `α : E0 ⟶ E0'` on a full subcategory `C` of simplicial `B`-schemes, but it only ever uses the
components of `α` at the full nerves `D_J` and the rigid nerves `D_J^S`, and its naturality only at the
structural maps: the May pieces `pieceC`, the rigid-category maps `rigidNerveC`, the insertions `insCF` and
the rigid May lifts `fdRigC`. `StructTrans E0 E0'` records exactly this data, and `structRigSHom` is the same
morphism of rigid sections (`normRigS`) built from it. This is needed for maps such as the Teichmüller map of
field points, which is natural in the structural maps but not in arbitrary maps of simplicial schemes.
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.GammaSpaceHomotopyTheory Opposite
  StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.StrictPermCat
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections


noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B))
  (hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J))
  (hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S)) (hpt : P.BasepointFixed)

/-- **A family of maps `E0 ⟶ E0'` at the full and rigid nerves, natural in the structural maps.** -/
structure StructTrans (E0 E0' : C.FullSubcategory ⥤ SSet.{v}) where
  /-- the components at the full nerves `D_J` -/
  appF : ∀ {n : ℕ} (J : Fin n → ℕ), E0.obj (fullC P C hD J) ⟶ E0'.obj (fullC P C hD J)
  /-- the components at the rigid nerves `D_J^S` -/
  appR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), E0.obj (rigC P C hR J S) ⟶ E0'.obj (rigC P C hR J S)
  nat_piece : ∀ {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X),
    E0.map (pieceC P C hD f a) ≫ appF _ = appF _ ≫ E0'.map (pieceC P C hD f a)
  nat_rig : ∀ (n : ℕ) (I : Vec n) {S T : RS n} (f : S ⟶ T),
    E0.map ((rigidNerveC C hR hpt (vecI I)).map f) ≫ appR _ _ = appR _ _ ≫ E0'.map ((rigidNerveC C hR hpt (vecI I)).map f)
  nat_ins : ∀ {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)),
    E0.map (insCF C hD hR hpt J R) ≫ appF J = appR J R ≫ E0'.map (insCF C hD hR hpt J R)
  nat_fdRig : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m),
    E0.map (fdRigC C hR hpt d I U) ≫ appR _ _ = appR _ _ ≫ E0'.map (fdRigC C hR hpt d I U)

variable {C hD hR hpt} {E0 E0' : C.FullSubcategory ⥤ SSet.{v}} (α : StructTrans C hD hR hpt E0 E0')

/-- The induced map of unbased diagrams, summandwise `α`. -/
def structPreGammaMap : preGamma P C hD E0 ⟶ preGamma P C hD E0' where
  app X :=
    { app := fun k => TypeCat.ofHom fun p => ⟨p.1, (α.appF _).app k p.2⟩
      naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun p => by
        obtain ⟨a, x⟩ := p
        exact congrArg (Sigma.mk a) (NatTrans.naturality_apply (α.appF _) θ x) }
  naturality X Y f := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk _) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _))
      (α.nat_piece f a)) x))

variable (hT : C ptSimp) (e : (E0.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
  (e' : (E0'.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))

/-- The induced map of normalized Γ-spaces. -/
def structGammaMap : normGammaC P C hD E0 hT e ⟶ normGammaC P C hD E0' hT e' :=
  ObjectProperty.homMk (EtGamma.normMap _ _ (structPreGammaMap α))

theorem structGammaMap_grade (n : ℕ) (k : SimplexCategoryᵒᵖ) (q : EtGamma.NLevel (preGamma P C hD E0) (FinPt.of n) k) :
    (normGraded P C hD E0' hT e').grade n k ((((structGammaMap α hT e e').hom.app _).app k).toFun q) =
      (normGraded P C hD E0 hT e).grade n k q := by
  induction q using Quot.ind with | mk p => rfl

/-- **The grade-preserving map of normalized Γ-spaces.** -/
def structGradedHom : GradedHom (normGraded P C hD E0 hT e) (normGraded P C hD E0' hT e') :=
  ⟨structGammaMap α hT e e', structGammaMap_grade α hT e e'⟩

/-- The map of grading fibres. -/
def structPreFiberMap (n : ℕ) (I : Vec n) : preFiber P C hD E0 n I ⟶ preFiber P C hD E0' n I where
  app k := TypeCat.ofHom fun p => ⟨⟨p.1.1, (α.appF _).app k p.1.2⟩, p.2⟩
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨⟨a, x⟩, h⟩ := p
    exact Subtype.ext (congrArg (Sigma.mk a) (NatTrans.naturality_apply (α.appF _) θ x))

lemma fiberIso_structPreFiberMap (n : ℕ) (I : Vec n) :
    α.appF (vecI I) ≫ (fiberIso P C hD E0' n I).hom = (fiberIso P C hD E0 n I).hom ≫ structPreFiberMap α n I := rfl

/-- The section maps: the components of `α` at the rigid nerves. -/
def structSecMap (n : ℕ) (I : Vec n) : secC C E0 hR hpt n I ⟶ secC C E0' hR hpt n I where
  app S := α.appR (vecI I) (nz S.carrier)
  naturality _ _ f := α.nat_rig n I f

theorem embP_structSecMap (n : ℕ) (I : Vec n) (S : RS n) :
    (structSecMap α n I).app S ≫ embP C hD E0' hR hpt n I S = embP C hD E0 hR hpt n I S ≫ structPreFiberMap α n I := by
  rw [embP, embP, ← Category.assoc]
  change (α.appR _ _ ≫ E0'.map (insCF C hD hR hpt _ _)) ≫ _ = _
  rw [← α.nat_ins, Category.assoc, fiberIso_structPreFiberMap, Category.assoc]

/-- The normalized section maps. -/
def structNormSecMap (n : ℕ) (I : Vec n) : normSec C E0 hR hpt n I ⟶ normSec C E0' hR hpt n I :=
  Functor.whiskerRight (structSecMap α n I) (collapseF (I = zv (FinPt.of n)))

theorem normEmb_structSecMap (n : ℕ) (I : Vec n) (S : RS n) :
    (structNormSecMap α n I).app S ≫ normEmb C hD E0' hT e' hR hpt n I S =
      normEmb C hD E0 hT e hR hpt n I S ≫ (structGradedHom α hT e e').fiberMap n I :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    have h := congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _) x) (embP_structSecMap α n I S)
    exact Subtype.ext (congrArg (Quot.mk _) (congrArg Subtype.val h)))

variable (hcs : ConstSymm P)

/-- **The morphism of Γ-spaces with rigid sections induced by a structurally natural family.** -/
def structRigSHom : RigSHom (normRigS C hD E0 hT e hR hpt hcs) (normRigS C hD E0' hT e' hR hpt hcs) where
  base := structGradedHom α hT e e'
  φ n I S := (structNormSecMap α n I).app S
  φ_emb n I S := normEmb_structSecMap α hT e e' n I S
  φ_natural n I _ _ g := (structNormSecMap α n I).naturality g

lemma structRigSHom_φ (n : ℕ) (I : Vec n) (S : RS n) :
    (structRigSHom α hT e e' hcs).φ n I S = (structNormSecMap α n I).app S := rfl

/-- A natural transformation is in particular structurally natural, and gives `normRigSHom`. -/
def StructTrans.ofNatTrans (β : E0 ⟶ E0') : StructTrans C hD hR hpt E0 E0' where
  appF _ := β.app _
  appR _ _ := β.app _
  nat_piece _ _ := β.naturality _
  nat_rig _ _ _ _ _ := β.naturality _
  nat_ins _ _ := β.naturality _
  nat_fdRig _ _ _ := β.naturality _

theorem structRigSHom_ofNatTrans (β : E0 ⟶ E0') :
    structRigSHom (StructTrans.ofNatTrans β) hT e e' hcs = normRigSHom C hD hR hpt β hT e e' hcs := rfl

end StableAdams.ArithmeticFractureSquare.PointNerve
