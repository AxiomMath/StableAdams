module

public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.AssociativeNaturality
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Acyclic
import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseZero.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral homology of the rectification at level one

For a special Γ-space `B` (universe `0`), the zigzag `U(AB B) ←zR– WB B(𝟏) –zL→ B(𝟏)` consists of
weak equivalences (`zR_weak`, `zL_weak`), hence of integral homology isomorphisms:

* `isIso_homologyMap_of_weak`: a weak equivalence of simplicial sets is an isomorphism on `H_q(−; ℤ)`;
* **`eH B hB q : H_q(U (AB B)) ≅ H_q(B(𝟏))`**, `eH = H(zR)⁻¹ ≫ H(zL)`;
* **`eH_natural`**: for `f : A ⟶ B` of special Γ-spaces, `eH` carries `H_q` of the rectified algebra map
  `(ABmap f).f` (the underlying map of `sMonMap (ABmap f)`) to `H_q(f(𝟏))` (`zR_natural`, `zL_natural`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.ConnectiveComplexKTheory.HomologicalFibre
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar

/-- **A weak equivalence is an isomorphism on integral homology.** -/
theorem isIso_homologyMap_of_weak {K L : SSet.{0}} (g : K ⟶ L) (hg : SSetW.IsWeakEquivalence g) (q : ℕ) :
    IsIso (SSet.homologyMap g Zc q) :=
  (quasiIsoAt_iff_isIso_homologyMap _ q).1 ((quasiIso_iff _).1 (quasiIso_of_weak g hg) q)

variable (B : GammaSpace.{0})

/-- **`H_q(U (AB B)) ≅ H_q(B(𝟏))`** through the rectification zigzag. -/
def eH (hB : B.IsSpecial) (q : ℕ) : (SSet.homology (U (AB B)) Zc q : ModuleCat ℤ) ≅
    SSet.homology (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) Zc q :=
  have := isIso_homologyMap_of_weak (UniverseGeneralGammaRectification.zR B) (UniverseGeneralGammaRectification.zR_weak B hB) q
  have := isIso_homologyMap_of_weak (UniverseGeneralGammaRectification.zL B) (UniverseGeneralGammaRectification.zL_weak B) q
  (asIso (SSet.homologyMap (UniverseGeneralGammaRectification.zR B) Zc q)).symm ≪≫ asIso (SSet.homologyMap (UniverseGeneralGammaRectification.zL B) Zc q)

variable {A : GammaSpace.{0}} (hA : A.IsSpecial) {B} (hB : B.IsSpecial) (f : A ⟶ B)

/-- **`eH` is natural in maps of special Γ-spaces.** -/
theorem eH_natural (q : ℕ) :
    (eH A hA q).hom ≫ SSet.homologyMap (PtSSet.toSSet.map (f.hom.app (FinPt.of 1))) Zc q =
      SSet.homologyMap (PtSSet.toSSet.map (ABmap f).f) Zc q ≫ (eH B hB q).hom := by
  have := isIso_homologyMap_of_weak (UniverseGeneralGammaRectification.zR A) (UniverseGeneralGammaRectification.zR_weak A hA) q
  have := isIso_homologyMap_of_weak (UniverseGeneralGammaRectification.zR B) (UniverseGeneralGammaRectification.zR_weak B hB) q
  have h1 := congrArg (fun g => SSet.homologyMap g Zc q) (UniverseGeneralGammaRectification.zL_natural f)
  have h2 := congrArg (fun g => SSet.homologyMap g Zc q) (UniverseGeneralGammaRectification.zR_natural f)
  simp only [SSet.homologyMap_comp] at h1 h2
  have h3 : inv (SSet.homologyMap (UniverseGeneralGammaRectification.zR A) Zc q) ≫
      SSet.homologyMap (PtSSet.toSSet.map ((WBmap f).f.hom.app (PiSegal.P 1))) Zc q =
      SSet.homologyMap (PtSSet.toSSet.map (ABmap f).f) Zc q ≫ inv (SSet.homologyMap (UniverseGeneralGammaRectification.zR B) Zc q) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← h2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  simp only [eH, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
  rw [← h1, ← Category.assoc, h3, Category.assoc]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar
