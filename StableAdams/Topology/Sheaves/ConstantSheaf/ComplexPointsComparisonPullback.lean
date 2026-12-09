/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ConstantSheaf.SingularComparisonPullback
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.FiniteSingularCohomology
public import StableAdams.Topology.Sheaves.SingularCohomology.ComplexPoints
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the constant-sheaf/singular comparison along maps of point spaces

For finite-type complex algebras `A`, `B` and any continuous `g : AffPt B ⟶ AffPt A` (for instance `comapHom φ` of
an algebra map), the comparison `affPtConstExtEquivSucc : Ext^{n+1}(ℤ_U, k) ≃+ H^{n+1}(Sing U; k)`, for Mathlib's
constant sheaf `k`, is natural along `g`.

* `cPull g : g^* k_A ⟶ k_B`: transported from the singular cocycle pullback `zPull` through
  `constantSheafIsoZ0_affPt`;
* `cTransfer g U n x = ε^* (cPull)_* g^*(x)`, with `ε : ℤ_{g⁻¹U} ≅ g^* ℤ_U`;
* **`affPtConstExtEquivSucc_pull`**: `affPtConstExtEquivSucc (cTransfer x) = Hmap (Sing (g⁻¹U ⟶ U)) (affPtConstExtEquivSucc x)`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Simplicial Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (k : Type) [Field k] {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] (g : TopCat.of (AffPt B) ⟶ TopCat.of (AffPt A))

instance : (oPull g).Additive := FiniteAnalytic.additive_oPull g
instance : PreservesFiniteLimits (oPull g) := FiniteAnalytic.preservesFiniteLimits_oPull g
instance : PreservesFiniteColimits (oPull g) := FiniteAnalytic.preservesFiniteColimits_oPull g

/-- **The pullback of the constant sheaf** `g^* k_A ⟶ k_B`. -/
def cPull : (oPull g).obj (kX k A) ⟶ kX k B :=
  (oPull g).map (constantSheafIsoZ0_affPt (A := A) k).hom ≫ zPull g k (paraNormal_affPt (A := B))
    (paraNormal_affPt (A := A)) ≫ (constantSheafIsoZ0_affPt (A := B) k).inv

/-- **The transfer of a constant-coefficient class** along `g`. -/
def cTransfer (U : Opens (TopCat.of (AffPt A))) (n : ℕ) (x : Ext.{0} (freeOpen U) (kX k A) n) :
    Ext.{0} (freeOpen ((Opens.map g).obj U)) (kX k B) n :=
  (Ext.mk₀ (freePullOpenIso g U).inv).comp ((x.mapExactFunctor (oPull g)).comp (Ext.mk₀ (cPull k g)) (add_zero n))
    (zero_add n)

/-- `cTransfer_comp_iso` over arbitrary spaces and sheaves. -/
private lemma transfer_comp_iso {X Y : TopCat.{0}} (f : X ⟶ Y) {E K K' : OSh Y} {E' L L' : OSh X}
    (ε : E' ⟶ (oPull f).obj E) (a : K ⟶ K') (ζ : (oPull f).obj K' ⟶ L') (b : L ≅ L') (n : ℕ)
    (x : Ext.{0} E K n) :
    ((Ext.mk₀ ε).comp ((x.mapExactFunctor (oPull f)).comp (Ext.mk₀ ((oPull f).map a ≫ ζ ≫ b.inv)) (add_zero n))
      (zero_add n)).comp (Ext.mk₀ b.hom) (add_zero n) =
      (Ext.mk₀ ε).comp (((x.comp (Ext.mk₀ a) (add_zero n)).mapExactFunctor (oPull f)).comp (Ext.mk₀ ζ) (add_zero n))
        (zero_add n) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma cTransfer_comp_iso (U : Opens (TopCat.of (AffPt A))) (n : ℕ) (x : Ext.{0} (freeOpen U) (kX k A) n) :
    (cTransfer k g U n x).comp (Ext.mk₀ (constantSheafIsoZ0_affPt (A := B) k).hom) (add_zero n) =
      zTransfer g k (paraNormal_affPt (A := B)) (paraNormal_affPt (A := A)) U n
        (x.comp (Ext.mk₀ (constantSheafIsoZ0_affPt (A := A) k).hom) (add_zero n)) :=
  transfer_comp_iso g (freePullOpenIso g U).inv (constantSheafIsoZ0_affPt (A := A) k).hom
    (zPull g k (paraNormal_affPt (A := B)) (paraNormal_affPt (A := A))) (constantSheafIsoZ0_affPt (A := B) k) n x

/-- **Naturality of `affPtConstExtEquivSucc` along continuous maps of point spaces.** -/
theorem affPtConstExtEquivSucc_pull (U : Opens (TopCat.of (AffPt A))) (n : ℕ)
    (x : Ext.{0} (freeOpen U) (kX k A) (n + 1)) :
    affPtConstExtEquivSucc k ((Opens.map g).obj U) n (cTransfer k g U (n + 1) x) =
      ConstCoh.Hmap k (TopCat.toSSet.map (restrMap g U)) (n + 1) (affPtConstExtEquivSucc k U n x) := by
  change affPtExtConstCohSucc k _ n ((cTransfer k g U (n + 1) x).comp
      (Ext.mk₀ (constantSheafIsoZ0_affPt (A := B) k).hom) (add_zero _)) =
    ConstCoh.Hmap k _ (n + 1) (affPtExtConstCohSucc k U n
      (x.comp (Ext.mk₀ (constantSheafIsoZ0_affPt (A := A) k).hom) (add_zero _)))
  rw [cTransfer_comp_iso]
  exact singExtConstCohSucc_pull g k paraNormal_affPt paraNormal_affPt U
    (fun n x O hx => hloc_affPt k n x O hx) (fun n x O hx => hloc_affPt k n x O hx) n _

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
