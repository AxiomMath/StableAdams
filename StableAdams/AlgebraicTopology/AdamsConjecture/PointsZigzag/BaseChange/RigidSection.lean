module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidNerveSquares
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLegs
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.CompletedPoints
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.StructuralFamilyTwoDomains
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Γ-level points bridge from the completed integral points to the `ℂ`-form

* `StructTransX.ofComp`: a `StructTransX` from `F ⋙ Φ` to `G ⋙ H ⋙ Φ`, built from a family `F(−) ⟶ H(G(−))` at the
  full and rigid nerves together with its four structural squares (abstract functors);
* `ptsBaseChangeStruct p`: the points bridge, completed and lifted by `compU p = C_p ⋙ ULift`, as such a family
  from `E0F ℂ ⋙ compU p` on the integral domain `CT` to `ptsF C_p = ι ⋙ ptDisc ⋙ C_p ⋙ ULift` on
  `lftC` (`ptsF_eq`);
* **`ptsBaseChangeRigS p e : rigSObjFCU p ℂ ⟶ etRigObj fixedSN … (ptsF C_p) e`**: an actual morphism of
  Γ-spaces with rigid sections (base graded map of normalized Γ-spaces included), for every vertex
  `e` of `ptsF C_p`. Its section maps are the collapsed completed lifted points bridges
  (`ptsBaseChangeRigS_φ`).
-/

universe w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

section generic

variable {B B' : Scheme.{0}} {P : GradedPermCat (Over B)} {P' : GradedPermCat (Over B')}
  {C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B)} {C' : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B')}
  {hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)} {hD' : ∀ {n : ℕ} (J : Fin n → ℕ), C' (diagN P' J)}
  {hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S)}
  {hR' : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C' (rigN P' J S)}
  {hpt : P.BasepointFixed} {hpt' : P'.BasepointFixed} {𝒟 : Type*} [Category 𝒟]

/-- **A two-setting structurally natural family from a family `F(−) ⟶ H(G(−))` and its four squares.** -/
def StructTransX.ofComp (F : C.FullSubcategory ⥤ SSet.{0}) (G : C'.FullSubcategory ⥤ 𝒟) (H : 𝒟 ⥤ SSet.{0})
    (Φ : SSet.{0} ⥤ SSet.{w})
    (uF : ∀ {n : ℕ} (J : Fin n → ℕ), F.obj (fullC P C hD J) ⟶ H.obj (G.obj (fullC P' C' hD' J)))
    (uR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), F.obj (rigC P C hR J S) ⟶ H.obj (G.obj (rigC P' C' hR' J S)))
    (sq_piece : ∀ {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X),
      F.map (pieceC P C hD f a) ≫ uF _ = uF _ ≫ H.map (G.map (pieceC P' C' hD' f a)))
    (sq_rig : ∀ (n : ℕ) (I : Vec n) {S T : RS n} (f : S ⟶ T),
      F.map ((rigidNerveC C hR hpt (vecI I)).map f) ≫ uR _ _ =
        uR _ _ ≫ H.map (G.map ((rigidNerveC C' hR' hpt' (vecI I)).map f)))
    (sq_ins : ∀ {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)),
      F.map (insCF C hD hR hpt J R) ≫ uF J = uR J R ≫ H.map (G.map (insCF C' hD' hR' hpt' J R)))
    (sq_fdRig : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m),
      F.map (fdRigC C hR hpt d I U) ≫ uR _ _ = uR _ _ ≫ H.map (G.map (fdRigC C' hR' hpt' d I U))) :
    StructTransX C C' hD hD' hR hR' hpt hpt' (F ⋙ Φ) (G ⋙ H ⋙ Φ) where
  appF J := Φ.map (uF J)
  appR J S := Φ.map (uR J S)
  nat_piece f a := sq_comp F G H Φ _ _ _ _ (sq_piece f a)
  nat_rig n I _ _ f := sq_comp F G H Φ _ _ _ _ (sq_rig n I f)
  nat_ins J R := sq_comp F G H Φ _ _ _ _ (sq_ins J R)
  nat_fdRig d I U := sq_comp F G H Φ _ _ _ _ (sq_fdRig d I U)

end generic

variable (p : ℕ) [Fact p.Prime]

local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p

/-- **The completed, lifted points bridge as a two-setting structurally natural family.** -/
def ptsBaseChangeStruct : StructTransX CT lftC hDT (lft_hD fixedSN goodFactors_SN) hRT (lft_hR fixedSN goodFactors_SN)
    (basepointFixed_SN ZB) (basepointFixed_SN specC) (E0F ℂ ⋙ compU p) (IsLFT.ι ⋙ ptDiscFunctor ⋙ compU p) :=
  StructTransX.ofComp (E0F ℂ) IsLFT.ι ptDiscFunctor (compU p) ptsBaseChangeFull ptsBaseChangeRigid bridgeSq_piece bridgeSq_rig
    bridgeSq_ins bridgeSq_fdRig

omit [Fact p.Prime] in
/-- points functor is `ι ⋙ ptDisc ⋙ compU p`. -/
theorem ptsF_eq : ptsF Cp = IsLFT.ι ⋙ ptDiscFunctor ⋙ compU p := rfl

variable (e : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

/-- **The completed integral points Γ-space maps to points Γ-space of the `ℂ`-form**, as Γ-spaces with rigid
sections (an actual `RigSObj.{1}` morphism, base graded map included). -/
def ptsBaseChangeRigS :
    rigSObjFCU p ℂ ⟶ StableAdams.ArithmeticFractureSquare.ModP.Et.etRigObj fixedSN goodFactors_SN (basepointFixed_SN specC)
      (constSymm_SN specC) (ptsF Cp) e :=
  structRigSHomX (ptsBaseChangeStruct p) hTT lft_hT (eFCU p ℂ) e (constSymm_SN ZB) (constSymm_SN specC)

/-- The section maps of the bridge are the collapsed completed lifted points bridges. -/
theorem ptsBaseChangeRigS_φ (n : ℕ) (I : Vec n) (S : RS n) :
    (show RigSHom _ _ from ptsBaseChangeRigS p e).φ n I S =
      (collapseF (I = zv (FinPt.of n))).map ((compU p).map (ptsBaseChangeIso (vecI I) (nz S.carrier)).hom) := rfl

end StableAdams.ArithmeticFractureSquare.PointNerve
