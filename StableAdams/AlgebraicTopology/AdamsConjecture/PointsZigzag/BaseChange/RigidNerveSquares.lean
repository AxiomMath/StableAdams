module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidNerve
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.StructuralMaps
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidNerveNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.SectionComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The four structural squares of the points bridge

The points bridge `ptsBaseChangeIso`, viewed as a family `E0F ℂ (D_J^S) ⟶ ptDisc (ι D'_J^S)` between the integral
domain `CT` and the `ℂ`-form domain `lftC`, commutes with the May pieces (`bridgeSq_piece`), the rigid category
(`bridgeSq_rig`), the insertions (`bridgeSq_ins`) and the rigid May lifts (`bridgeSq_fdRig`), stated in the
`F.map g ≫ u' = u ≫ H.map (G.map g')` form of `StructTransX.ofComp`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

attribute [local irreducible] bisimplicialDiag

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- The bridge at the full nerves. -/
def ptsBaseChangeFull {n : ℕ} (J : Fin n → ℕ) :
    (E0F ℂ).obj (fullC PZ CT hDT J) ⟶ ptDiscFunctor.obj (IsLFT.ι.obj (fullC fixedSN lftC (lft_hD fixedSN goodFactors_SN) J)) :=
  (ptsBaseChangeIso J Finset.univ).hom

/-- The bridge at the rigid nerves. -/
def ptsBaseChangeRigid {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) :
    (E0F ℂ).obj (rigC PZ CT hRT J S) ⟶ ptDiscFunctor.obj (IsLFT.ι.obj (rigC fixedSN lftC (lft_hR fixedSN goodFactors_SN) J S)) :=
  (ptsBaseChangeIso J S).hom

theorem bridgeSq_piece {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    (E0F ℂ).map (pieceC PZ CT hDT f a) ≫ ptsBaseChangeFull (vecI (MonoidGamma.push f a)) =
      ptsBaseChangeFull (vecI a) ≫ ptDiscFunctor.map (IsLFT.ι.map (pieceC fixedSN lftC (lft_hD fixedSN goodFactors_SN) f a)) :=
  ptsBaseChangeIso_nat _ _ (bCom_piece f a) (pieceC PZ CT hDT f a) rfl

theorem bridgeSq_rig (n : ℕ) (I : Vec n) {S T : RS n} (g : S ⟶ T) :
    (E0F ℂ).map ((rigidNerveC CT hRT (basepointFixed_SN ZB) (vecI I)).map g) ≫ ptsBaseChangeRigid (vecI I) (nz T.carrier) =
      ptsBaseChangeRigid (vecI I) (nz S.carrier) ≫ ptDiscFunctor.map (IsLFT.ι.map
        ((rigidNerveC lftC (lft_hR fixedSN goodFactors_SN) (basepointFixed_SN specC) (vecI I)).map g)) :=
  ptsBaseChangeIso_rigid n I g

theorem bridgeSq_ins {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)) :
    (E0F ℂ).map (insCF CT hDT hRT (basepointFixed_SN ZB) J R) ≫ ptsBaseChangeFull J =
      ptsBaseChangeRigid J R ≫ ptDiscFunctor.map (IsLFT.ι.map
        (insCF lftC (lft_hD fixedSN goodFactors_SN) (lft_hR fixedSN goodFactors_SN) (basepointFixed_SN specC) J R)) :=
  ptsBaseChangeIso_nat _ _ (bCom_ins J R Finset.univ) (insCF CT hDT hRT (basepointFixed_SN ZB) J R) rfl

theorem bridgeSq_fdRig {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    (E0F ℂ).map (fdRigC CT hRT (basepointFixed_SN ZB) d I U) ≫ ptsBaseChangeRigid _ _ =
      ptsBaseChangeRigid _ _ ≫ ptDiscFunctor.map (IsLFT.ι.map
        (fdRigC lftC (lft_hR fixedSN goodFactors_SN) (basepointFixed_SN specC) d I U)) :=
  ptsBaseChangeIso_nat _ _ (bCom_fdRig d I U) (fdRigC CT hRT (basepointFixed_SN ZB) d I U) rfl

end StableAdams.ArithmeticFractureSquare.PointNerve
