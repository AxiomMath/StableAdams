module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidNerve
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.StructuralMaps
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidNerveNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag TopCat.toSSet StableAdams.AlgebraicPermutativeCategories.realizedData

/-!
# The four structural squares of the analytic bridge

`E0anRigIso`: the analytic model `E0an` of the integral rigid nerves is the levelwise diagonal singular model
`H = singBisimp ⋙ diag` of the `ℂ`-form rigid nerves, through `H (bcNerveIso)⁻¹`. This family is natural in every map
compatible with base change (`anBridge_nat`, from `bcNerveIso_inv_nat`), hence in the May pieces, the rigid category,
the insertions and the rigid May lifts (`anSq_piece`, `anSq_rig`, `anSq_ins`, `anSq_fdRig`), in the form required by
`StructTransX.ofComp`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
 StableAdams.AlgebraicPermutativeCategories.EtGamma

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve


/-- The levelwise diagonal singular functor. -/
abbrev anH : SimplicialObject (Over SpecC) ⥤ SSet.{0} := singBisimp ⋙ bisimplicialDiag

/-- **The analytic bridge is natural in compatible maps.** -/
theorem anBridge_nat {m n : ℕ} {J : Fin m → ℕ} {J' : Fin n → ℕ} {S : Finset (Fin m)} {R : Finset (Fin n)}
    (f' : rigN fixedSN J S ⟶ rigN fixedSN J' R) (f : rigN PZ J S ⟶ rigN PZ J' R) (h : BCom f' f)
    (g : rigC PZ CT hRT J S ⟶ rigC PZ CT hRT J' R) (hg : g.hom = f) :
    E0an.map g ≫ anH.map (bcNerveIso J' R).inv = anH.map (bcNerveIso J S).inv ≫ anH.map f' := by
  subst hg
  exact (anH.map_comp _ _).symm.trans ((congrArg anH.map (bcNerveIso_inv_nat f' g.hom h)).trans (anH.map_comp _ _))

/-- The analytic bridge at the full nerves. -/
def anBridgeF {n : ℕ} (J : Fin n → ℕ) :
    E0an.obj (fullC PZ CT hDT J) ⟶ anH.obj (IsLFT.ι.obj (fullC fixedSN lftC (lft_hD fixedSN goodFactors_SN) J)) :=
  anH.map (bcNerveIso J Finset.univ).inv

/-- The analytic bridge at the rigid nerves. -/
def anBridgeR {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) :
    E0an.obj (rigC PZ CT hRT J S) ⟶ anH.obj (IsLFT.ι.obj (rigC fixedSN lftC (lft_hR fixedSN goodFactors_SN) J S)) :=
  anH.map (bcNerveIso J S).inv

theorem anSq_piece {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    E0an.map (pieceC PZ CT hDT f a) ≫ anBridgeF (vecI (MonoidGamma.push f a)) =
      anBridgeF (vecI a) ≫ anH.map (IsLFT.ι.map (pieceC fixedSN lftC (lft_hD fixedSN goodFactors_SN) f a)) :=
  anBridge_nat _ _ (bCom_piece f a) (pieceC PZ CT hDT f a) rfl

theorem anSq_rig (n : ℕ) (I : Vec n) {S T : RS n} (g : S ⟶ T) :
    E0an.map ((rigidNerveC CT hRT (basepointFixed_SN ZB) (vecI I)).map g) ≫ anBridgeR (vecI I) (nz T.carrier) =
      anBridgeR (vecI I) (nz S.carrier) ≫ anH.map (IsLFT.ι.map
        ((rigidNerveC lftC (lft_hR fixedSN goodFactors_SN) (basepointFixed_SN specC) (vecI I)).map g)) :=
  anBridge_nat _ _ (bCom_rigCoord (vecI I) (nz_mono g.le_src) (nz_mono g.le_tgt))
    ((rigidNerveC CT hRT (basepointFixed_SN ZB) (vecI I)).map g) rfl

theorem anSq_ins {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)) :
    E0an.map (insCF CT hDT hRT (basepointFixed_SN ZB) J R) ≫ anBridgeF J =
      anBridgeR J R ≫ anH.map (IsLFT.ι.map
        (insCF lftC (lft_hD fixedSN goodFactors_SN) (lft_hR fixedSN goodFactors_SN) (basepointFixed_SN specC) J R)) :=
  anBridge_nat _ _ (bCom_ins J R Finset.univ) (insCF CT hDT hRT (basepointFixed_SN ZB) J R) rfl

theorem anSq_fdRig {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    E0an.map (fdRigC CT hRT (basepointFixed_SN ZB) d I U) ≫ anBridgeR _ _ =
      anBridgeR _ _ ≫ anH.map (IsLFT.ι.map (fdRigC lftC (lft_hR fixedSN goodFactors_SN) (basepointFixed_SN specC) d I U)) :=
  anBridge_nat _ _ (bCom_fdRig d I U) (fdRigC CT hRT (basepointFixed_SN ZB) d I U) rfl

end StableAdams.ArithmeticFractureSquare.PointNerve
