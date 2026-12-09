module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionMap
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral-to-`ℂ`-form bridge of complex points, natural in the rigid category

The base-change identification `bcNerveIso J S : D_J^S(ℂ-form) ≅ (D_J^S)_ℂ` of the rigid nerves of
the `(S, N)` system is natural in every pair of coordinate functors compatible with the base-change
maps (`bcCmp_coord`), in particular in the maps of the rigid category (`bCom_rigCoord`,
`bcNerveIso_rigid`, through `diagBC_ins`, `diagBC_retr`). Hence the complex points of the integral
rigid nerves are the discrete points of the `ℂ`-form rigid nerves (the objects underlying `ptsF`):
`ptsBaseChangeIso`, naturally in the rigid category (`ptsBaseChangeIso_rigid_apply`, elementwise;
`bcNerveIso_inv_rigid`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

attribute [local irreducible] bisimplicialDiag

/-- Compatibility of a map of `ℂ`-form rigid nerves with a map of integral rigid nerves along the base-change maps. -/
def BCom {m n : ℕ} {J : Fin m → ℕ} {J' : Fin n → ℕ} {S : Finset (Fin m)} {R : Finset (Fin n)}
    (f' : rigN fixedSN J S ⟶ rigN fixedSN J' R) (f : rigN PZ J S ⟶ rigN PZ J' R) : Prop :=
  ∀ s, (Over.map πZ).map (f'.app s) ≫ diagBC (bcSN πZ) J' R s = diagBC (bcSN πZ) J S s ≫ f.app s

lemma BCom.comp {m n k : ℕ} {J : Fin m → ℕ} {J' : Fin n → ℕ} {J'' : Fin k → ℕ} {S : Finset (Fin m)}
    {R : Finset (Fin n)} {R' : Finset (Fin k)} {f' : rigN fixedSN J S ⟶ rigN fixedSN J' R}
    {f : rigN PZ J S ⟶ rigN PZ J' R} {g' : rigN fixedSN J' R ⟶ rigN fixedSN J'' R'} {g : rigN PZ J' R ⟶ rigN PZ J'' R'}
    (hf : BCom f' f) (hg : BCom g' g) : BCom (f' ≫ g') (f ≫ g) := fun s => by
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Category.assoc, hg s, ← Category.assoc, hf s,
    Category.assoc]

/-- **`bcCmp` is natural in compatible maps.** -/
theorem bcCmp_coord {m n : ℕ} {J : Fin m → ℕ} {J' : Fin n → ℕ} {S : Finset (Fin m)} {R : Finset (Fin n)}
    (f' : rigN fixedSN J S ⟶ rigN fixedSN J' R) (f : rigN PZ J S ⟶ rigN PZ J' R) (h : BCom f' f)
    (s : SimplexCategoryᵒᵖ) :
    f'.app s ≫ bcCmp J' R s = bcCmp J S s ≫ (Over.pullback piZ).map (f.app s) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have hn := congrArg CommaMorphism.left (h s)
    simp only [Over.comp_left, Over.map_map_left] at hn
    simp only [bcCmp, Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_fst, Over.pullback_map_left,
      pullback.lift_fst_assoc, hn]
  · simp only [bcCmp, Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_snd, Over.pullback_map_left]
    exact Over.w (f'.app s)

lemma bCom_rigCoord {n : ℕ} (J : Fin n → ℕ) {S T U : Finset (Fin n)} (hUS : U ⊆ S) (hUT : U ⊆ T) :
    BCom (rigCoord fixedSN (basepointFixed_SN specC) J hUS hUT).diagHom
      (rigCoord PZ (basepointFixed_SN ZB) J hUS hUT).diagHom := by
  have e1 : (rigCoord fixedSN (basepointFixed_SN specC) J hUS hUT).diagHom =
      (retrSimpCoord fixedSN J hUS).diagHom ≫ (insSimpCoord fixedSN J (basepointFixed_SN specC) U T).diagHom :=
    SimplicialCoordFunctor.diagHom_comp _ _
  have e2 : (rigCoord PZ (basepointFixed_SN ZB) J hUS hUT).diagHom =
      (retrSimpCoord PZ J hUS).diagHom ≫ (insSimpCoord PZ J (basepointFixed_SN ZB) U T).diagHom :=
    SimplicialCoordFunctor.diagHom_comp _ _
  exact (congrArg₂ BCom e1 e2).mpr (BCom.comp (fun s => diagBC_retr (bcSN πZ) J hUS s)
    (fun s => diagBC_ins (bcSN πZ) J (basepointFixed_SN specC) (basepointFixed_SN ZB) U T s))

/-- **`bcNerveIso` is natural in the maps of the rigid category.** -/
theorem bcNerveIso_rigid {n : ℕ} (J : Fin n → ℕ) {S T : RS n} (g : S ⟶ T) :
    (rigCoord fixedSN (basepointFixed_SN specC) J (nz_mono g.le_src) (nz_mono g.le_tgt)).diagHom ≫
        (bcNerveIso J (nz T.carrier)).hom =
      (bcNerveIso J (nz S.carrier)).hom ≫
        bcC.map (rigCoord PZ (basepointFixed_SN ZB) J (nz_mono g.le_src) (nz_mono g.le_tgt)).diagHom :=
  NatTrans.ext (funext fun s => bcCmp_coord _ _ (bCom_rigCoord J _ _) s)

/-! ### The points bridge -/

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **The complex points of the integral rigid nerve are the discrete points of the `ℂ`-form rigid nerve.** -/
def ptsBaseChangeIso : (E0F ℂ).obj (rigC PZ CT hRT J S) ≅ ptDiscFunctor.obj (rigN fixedSN J S) :=
  asIso (bcNat.app (rigC PZ CT hRT J S)) ≪≫ ptDiscFunctor.mapIso (bcNerveIso J S).symm

lemma ptsBaseChangeIso_hom : (ptsBaseChangeIso J S).hom =
    bcNat.app (rigC PZ CT hRT J S) ≫ ptDiscFunctor.map (bcNerveIso J S).inv := rfl

lemma bcNerveIso_inv_rigid {n : ℕ} (J : Fin n → ℕ) {S T : RS n} (g : S ⟶ T) :
    bcC.map (rigCoord PZ (basepointFixed_SN ZB) J (nz_mono g.le_src) (nz_mono g.le_tgt)).diagHom ≫
        (bcNerveIso J (nz T.carrier)).inv =
      (bcNerveIso J (nz S.carrier)).inv ≫
        (rigCoord fixedSN (basepointFixed_SN specC) J (nz_mono g.le_src) (nz_mono g.le_tgt)).diagHom :=
  (Iso.comp_inv_eq _).mpr
    (((Iso.eq_inv_comp _).mpr (bcNerveIso_rigid J g).symm).trans (Category.assoc _ _ _).symm)

/-- **The points bridge is natural in the rigid category** (elementwise). -/
theorem ptsBaseChangeIso_rigid_apply (n : ℕ) (I : Vec n) {S T : RS n} (g : S ⟶ T) (k : SimplexCategoryᵒᵖ)
    (x : TF ℂ ⟶ (rigN PZ (vecI I) (nz S.carrier)).obj k) :
    ((ptsBaseChangeIso (vecI I) (nz T.carrier)).hom.app k (x ≫
        (rigCoord PZ (basepointFixed_SN ZB) (vecI I) (nz_mono g.le_src) (nz_mono g.le_tgt)).diagHom.app k)) =
      (ptDiscFunctor.map (rigCoord fixedSN (basepointFixed_SN specC) (vecI I) (nz_mono g.le_src)
          (nz_mono g.le_tgt)).diagHom).app k ((ptsBaseChangeIso (vecI I) (nz S.carrier)).hom.app k x) := by
  apply Subtype.ext
  have h2k := congrArg (fun φ => (φ.app k).left) (bcNerveIso_inv_rigid (vecI I) g)
  simp only [NatTrans.comp_app, Over.comp_left] at h2k
  change (bcPt (x ≫ _)).1 ≫ _ = ((bcPt x).1 ≫ _) ≫ _
  rw [bcPt_map]
  change ((bcPt x).1 ≫ _) ≫ _ = _
  exact (Category.assoc _ _ _).trans ((congrArg ((bcPt x).1 ≫ ·) h2k).trans (Category.assoc _ _ _).symm)

end StableAdams.ArithmeticFractureSquare.PointNerve
