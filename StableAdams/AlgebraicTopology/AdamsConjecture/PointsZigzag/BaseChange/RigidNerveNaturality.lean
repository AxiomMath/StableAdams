module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidNerve
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The points bridge is natural in every structural map of the normalized Γ-construction

The integral-to-`ℂ`-form points bridge `ptsBaseChangeIso J S` is natural in the maps of the rigid
category. Here it is shown natural in every map of nerves compatible with the base-change maps (`BCom`):
`bcNerveIso_inv_nat`, elementwise `ptsBaseChangeIso_nat_apply`, and at the morphism level `ptsBaseChangeIso_nat`. By
`bCom_piece`, `bCom_ins` and `bCom_fdRig` this covers the May pieces, the rigid insertions and the rigid May lifts.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve


/-! ### Naturality of the bridge -/

/-- **`bcNerveIso` is natural in compatible maps.** -/
theorem bcNerveIso_inv_nat {m n : ℕ} {J : Fin m → ℕ} {J' : Fin n → ℕ} {S : Finset (Fin m)} {R : Finset (Fin n)}
    (f' : rigN fixedSN J S ⟶ rigN fixedSN J' R) (f : rigN PZ J S ⟶ rigN PZ J' R) (h : BCom f' f) :
    bcC.map f ≫ (bcNerveIso J' R).inv = (bcNerveIso J S).inv ≫ f' := by
  have hh : f' ≫ (bcNerveIso J' R).hom = (bcNerveIso J S).hom ≫ bcC.map f :=
    NatTrans.ext (funext fun s => bcCmp_coord _ _ h s)
  rw [Iso.eq_inv_comp, ← Category.assoc, ← hh, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The points bridge is natural in compatible maps** (elementwise). -/
theorem ptsBaseChangeIso_nat_apply {m n : ℕ} {J : Fin m → ℕ} {J' : Fin n → ℕ} {S : Finset (Fin m)}
    {R : Finset (Fin n)} (f' : rigN fixedSN J S ⟶ rigN fixedSN J' R) (f : rigN PZ J S ⟶ rigN PZ J' R)
    (h : BCom f' f) (k : SimplexCategoryᵒᵖ) (x : TF ℂ ⟶ (rigN PZ J S).obj k) :
    ((ptsBaseChangeIso J' R).hom.app k (x ≫ f.app k)) = (ptDiscFunctor.map f').app k ((ptsBaseChangeIso J S).hom.app k x) := by
  apply Subtype.ext
  have h2k := congrArg (fun φ => (φ.app k).left) (bcNerveIso_inv_nat f' f h)
  simp only [NatTrans.comp_app, Over.comp_left] at h2k
  change (bcPt (x ≫ _)).1 ≫ _ = ((bcPt x).1 ≫ _) ≫ _
  rw [bcPt_map]
  change ((bcPt x).1 ≫ _) ≫ _ = _
  exact (Category.assoc _ _ _).trans ((congrArg ((bcPt x).1 ≫ ·) h2k).trans (Category.assoc _ _ _).symm)

/-- **The points bridge is natural in compatible maps** (morphism level, for any map `g` of `CT` over `f`). -/
theorem ptsBaseChangeIso_nat {m n : ℕ} {J : Fin m → ℕ} {J' : Fin n → ℕ} {S : Finset (Fin m)} {R : Finset (Fin n)}
    (f' : rigN fixedSN J S ⟶ rigN fixedSN J' R) (f : rigN PZ J S ⟶ rigN PZ J' R) (h : BCom f' f)
    (g : rigC PZ CT hRT J S ⟶ rigC PZ CT hRT J' R) (hg : g.hom = f) :
    (E0F ℂ).map g ≫ (ptsBaseChangeIso J' R).hom = (ptsBaseChangeIso J S).hom ≫ ptDiscFunctor.map f' := by
  subst hg
  exact NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ptsBaseChangeIso_nat_apply f' g.hom h k x)

end StableAdams.ArithmeticFractureSquare.PointNerve
