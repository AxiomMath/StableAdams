module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategoryNormalized
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Rigid-section morphisms between two settings

`StructTrans` (cp-StructNat) builds a morphism of normalized Γ-spaces with rigid sections from a family of maps at
the full and rigid nerves of ONE graded permutative category `P` on ONE domain `C`. The normalized construction
(`preGamma`, `normGammaC`, `normGraded`, `normRigS`) only sees the values of `E0` at the full nerves `D_J`, the
rigid nerves `D_J^S`, and the four kinds of structural maps (May pieces `pieceC`, rigid-category maps `rigidNerveC`,
insertions `insCF`, rigid May lifts `fdRigC`), all indexed by the same combinatorial data `(J, S, f, d, I, U)`.
Hence the same construction works between two settings `(B, P, C, E0)` and `(B', P', C', E0')`:

* `StructTransX E0 E0'`: maps `E0(D_J) ⟶ E0'(D'_J)`, `E0(D_J^S) ⟶ E0'(D'_J^S)`, natural in the four kinds of
  structural maps of the two settings;
* `structRigSHomX α … : RigSHom (normRigS C hD E0 hT e hR hpt hcs) (normRigS C' hD' E0' hT' e' hR' hpt' hcs')`,
  whose section maps are the collapsed components of `α` at the rigid nerves (`structRigSHomX_φ`).

This is used to compare the normalized Γ-space of the integral `(S, N)` system (over `Spec ℤ`, on `CT`) with normalized Γ-space of the `ℂ`-form (over `Spec ℂ`, on `lftC`).
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.GammaSpaceHomotopyTheory Opposite
  StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.StrictPermCat
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections


noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {B B' : Scheme.{0}} {P : GradedPermCat (Over B)} {P' : GradedPermCat (Over B')}
  (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B)) (C' : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B'))
  (hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)) (hD' : ∀ {n : ℕ} (J : Fin n → ℕ), C' (diagN P' J))
  (hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S))
  (hR' : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C' (rigN P' J S))
  (hpt : P.BasepointFixed) (hpt' : P'.BasepointFixed)

/-- **A family of maps between the full and rigid nerves of two settings, natural in the structural maps.** -/
structure StructTransX (E0 : C.FullSubcategory ⥤ SSet.{v}) (E0' : C'.FullSubcategory ⥤ SSet.{v}) where
  /-- the components at the full nerves `D_J` -/
  appF : ∀ {n : ℕ} (J : Fin n → ℕ), E0.obj (fullC P C hD J) ⟶ E0'.obj (fullC P' C' hD' J)
  /-- the components at the rigid nerves `D_J^S` -/
  appR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), E0.obj (rigC P C hR J S) ⟶ E0'.obj (rigC P' C' hR' J S)
  nat_piece : ∀ {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X),
    E0.map (pieceC P C hD f a) ≫ appF _ = appF _ ≫ E0'.map (pieceC P' C' hD' f a)
  nat_rig : ∀ (n : ℕ) (I : Vec n) {S T : RS n} (f : S ⟶ T),
    E0.map ((rigidNerveC C hR hpt (vecI I)).map f) ≫ appR _ _ =
      appR _ _ ≫ E0'.map ((rigidNerveC C' hR' hpt' (vecI I)).map f)
  nat_ins : ∀ {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)),
    E0.map (insCF C hD hR hpt J R) ≫ appF J = appR J R ≫ E0'.map (insCF C' hD' hR' hpt' J R)
  nat_fdRig : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m),
    E0.map (fdRigC C hR hpt d I U) ≫ appR _ _ = appR _ _ ≫ E0'.map (fdRigC C' hR' hpt' d I U)

variable {C C' hD hD' hR hR' hpt hpt'} {E0 : C.FullSubcategory ⥤ SSet.{v}} {E0' : C'.FullSubcategory ⥤ SSet.{v}}
  (α : StructTransX C C' hD hD' hR hR' hpt hpt' E0 E0')

/-- The induced map of unbased diagrams, summandwise `α`. -/
def structPreGammaMapX : preGamma P C hD E0 ⟶ preGamma P' C' hD' E0' where
  app X :=
    { app := fun k => TypeCat.ofHom fun p => ⟨p.1, (α.appF _).app k p.2⟩
      naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun p => by
        obtain ⟨a, x⟩ := p
        exact congrArg (Sigma.mk a) (NatTrans.naturality_apply (α.appF _) θ x) }
  naturality X Y f := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk _) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _))
      (α.nat_piece f a)) x))

variable (hT : C ptSimp) (hT' : C' ptSimp) (e : (E0.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
  (e' : (E0'.obj (termC C' hT')).obj (op (SimplexCategory.mk 0)))

/-- The induced map of normalized Γ-spaces. -/
def structGammaMapX : normGammaC P C hD E0 hT e ⟶ normGammaC P' C' hD' E0' hT' e' :=
  ObjectProperty.homMk (EtGamma.normMap _ _ (structPreGammaMapX α))

theorem structGammaMapX_grade (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (q : EtGamma.NLevel (preGamma P C hD E0) (FinPt.of n) k) :
    (normGraded P' C' hD' E0' hT' e').grade n k ((((structGammaMapX α hT hT' e e').hom.app _).app k).toFun q) =
      (normGraded P C hD E0 hT e).grade n k q := by
  induction q using Quot.ind with | mk p => rfl

/-- **The grade-preserving map of normalized Γ-spaces.** -/
def structGradedHomX : GradedHom (normGraded P C hD E0 hT e) (normGraded P' C' hD' E0' hT' e') :=
  ⟨structGammaMapX α hT hT' e e', structGammaMapX_grade α hT hT' e e'⟩

/-- The map of grading fibres. -/
def structPreFiberMapX (n : ℕ) (I : Vec n) : preFiber P C hD E0 n I ⟶ preFiber P' C' hD' E0' n I where
  app k := TypeCat.ofHom fun p => ⟨⟨p.1.1, (α.appF _).app k p.1.2⟩, p.2⟩
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨⟨a, x⟩, h⟩ := p
    exact Subtype.ext (congrArg (Sigma.mk a) (NatTrans.naturality_apply (α.appF _) θ x))

lemma fiberIso_structPreFiberMapX (n : ℕ) (I : Vec n) :
    α.appF (vecI I) ≫ (fiberIso P' C' hD' E0' n I).hom = (fiberIso P C hD E0 n I).hom ≫ structPreFiberMapX α n I :=
  rfl

/-- The section maps: the components of `α` at the rigid nerves. -/
def structSecMapX (n : ℕ) (I : Vec n) : secC C E0 hR hpt n I ⟶ secC C' E0' hR' hpt' n I where
  app S := α.appR (vecI I) (nz S.carrier)
  naturality _ _ f := α.nat_rig n I f

theorem embP_structSecMapX (n : ℕ) (I : Vec n) (S : RS n) :
    (structSecMapX α n I).app S ≫ embP C' hD' E0' hR' hpt' n I S =
      embP C hD E0 hR hpt n I S ≫ structPreFiberMapX α n I := by
  rw [embP, embP, ← Category.assoc]
  change (α.appR _ _ ≫ E0'.map (insCF C' hD' hR' hpt' _ _)) ≫ _ = _
  rw [← α.nat_ins, Category.assoc, fiberIso_structPreFiberMapX, Category.assoc]

/-- The normalized section maps. -/
def structNormSecMapX (n : ℕ) (I : Vec n) : normSec C E0 hR hpt n I ⟶ normSec C' E0' hR' hpt' n I :=
  Functor.whiskerRight (structSecMapX α n I) (collapseF (I = zv (FinPt.of n)))

theorem normEmb_structSecMapX (n : ℕ) (I : Vec n) (S : RS n) :
    (structNormSecMapX α n I).app S ≫ normEmb C' hD' E0' hT' e' hR' hpt' n I S =
      normEmb C hD E0 hT e hR hpt n I S ≫ (structGradedHomX α hT hT' e e').fiberMap n I :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    have h := congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _) x) (embP_structSecMapX α n I S)
    exact Subtype.ext (congrArg (Quot.mk _) (congrArg Subtype.val h)))

variable (hcs : ConstSymm P) (hcs' : ConstSymm P')

/-- **The morphism of Γ-spaces with rigid sections between two settings.** -/
def structRigSHomX :
    RigSHom (normRigS C hD E0 hT e hR hpt hcs) (normRigS C' hD' E0' hT' e' hR' hpt' hcs') where
  base := structGradedHomX α hT hT' e e'
  φ n I S := (structNormSecMapX α n I).app S
  φ_emb n I S := normEmb_structSecMapX α hT hT' e e' n I S
  φ_natural n I _ _ g := (structNormSecMapX α n I).naturality g

/-- The section maps are the collapsed components of `α` at the rigid nerves. -/
theorem structRigSHomX_φ (n : ℕ) (I : Vec n) (S : RS n) :
    (structRigSHomX α hT hT' e e' hcs hcs').φ n I S =
      (collapseF (I = zv (FinPt.of n))).map (α.appR (vecI I) (nz S.carrier)) := rfl

/-- **Sectionwise isomorphisms**: if every rigid component of `α` is an isomorphism, so is every section map. -/
theorem isIso_structRigSHomX_φ (hα : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), IsIso (α.appR J S))
    (n : ℕ) (I : Vec n) (S : RS n) : IsIso ((structRigSHomX α hT hT' e e' hcs hcs').φ n I S) := by
  rw [structRigSHomX_φ]
  have := hα (vecI I) (nz S.carrier)
  exact Functor.map_isIso _ _

end StableAdams.ArithmeticFractureSquare.PointNerve
