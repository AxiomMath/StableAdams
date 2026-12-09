module

public import Mathlib.Topology.Algebra.Group.Units
public import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.ProductSemidirectModels
public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.SingularBarComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.TorusBar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite products of discrete-to-topological bar comparisons

For finitely many continuous homomorphisms `φ_i : G_i → G'_i` from discrete groups, the bar comparison of
`∏ φ_i` is the product of the bar comparisons (`barCmp_pi`), so it is an `R`-chain quasi-isomorphism when every
factor is (`chainQI_barCmp_pi`). With `chainQI_teichBar` this gives `B((F̄_qˣ)^j) → diag Sing B((ℂˣ)^j)` mod `p`
(`chainQI_teichBar_pow`).
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.BarBorel

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- The bar comparison of a continuous homomorphism (labels, then constant singular simplices). -/
abbrev barCmp {G G' : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace G'] [Group G']
    [IsTopologicalGroup G'] (φ : G →* G') (hφ : Continuous φ) :
    ptDiag (trivTopAct G).D ⟶ diagSing (topDiag (trivTopAct G')) :=
  (trivTopCoord φ hφ).Ψ.ptDiagHom ≫ csA (trivTopAct G')

variable {ι : Type} [Finite ι] (G : ι → Type) [∀ i, TopologicalSpace (G i)] [∀ i, Group (G i)] [∀ i, IsTopologicalGroup (G i)]

/-- The bar nerve space of a product is the product of the bar nerve spaces. -/
def barPiIso : topDiag (trivTopAct (∀ i, G i)) ≅ topPi fun i => topDiag (trivTopAct (G i)) :=
  NatIso.ofComponents (fun s =>
    { hom := TopCat.ofHom ⟨fun p i => (PUnit.unit, fun k => p.2 k i),
        continuous_pi fun i => continuous_const.prodMk
          (continuous_pi fun k => (continuous_apply i).comp ((continuous_apply k).comp continuous_snd))⟩
      inv := TopCat.ofHom ⟨fun p => (PUnit.unit, fun k i => (p i).2 k),
        continuous_const.prodMk (continuous_pi fun k => continuous_pi fun i =>
          (continuous_apply k).comp (continuous_snd.comp (continuous_apply i)))⟩
      hom_inv_id := rfl
      inv_hom_id := rfl })
    fun {s t} α => ConcreteCategory.hom_ext _ _ fun p => funext fun i => by
      apply Prod.ext
      · rfl
      funext k
      change ((prefixProd p.2 (α.unop.toOrderHom k.castSucc))⁻¹ * prefixProd p.2 (α.unop.toOrderHom k.succ)) i =
        (prefixProd (fun k => p.2 k i) (α.unop.toOrderHom k.castSucc))⁻¹ *
          prefixProd (fun k => p.2 k i) (α.unop.toOrderHom k.succ)
      rw [Pi.mul_apply, Pi.inv_apply, prefixProd_apply, prefixProd_apply]

/-- The underlying nerve isomorphism. -/
def barPiNerveIso : ptDiag (trivTopAct (∀ i, G i)).D ≅ piSSet fun i => ptDiag (trivTopAct (G i)).D :=
  Functor.isoWhiskerRight (barPiIso G) (forget TopCat)

/-- The diagonal singular isomorphism. -/
def barPiSingIso : diagSing (topDiag (trivTopAct (∀ i, G i))) ≅ piSSet fun i => diagSing (topDiag (trivTopAct (G i))) :=
  bisimplicialDiag.mapIso (Functor.isoWhiskerRight (barPiIso G) TopCat.toSSet) ≪≫ diagSingPiIso _

variable {G} {G' : ι → Type} [∀ i, TopologicalSpace (G' i)] [∀ i, Group (G' i)] [∀ i, IsTopologicalGroup (G' i)]
  (φ : ∀ i, G i →* G' i) (hφ : ∀ i, Continuous (φ i))

omit [Finite ι] in
/-- **The bar comparison of a product is the product of the bar comparisons.** -/
theorem barCmp_pi :
    barCmp (MonoidHom.piMap φ) (continuous_pi fun i => (hφ i).comp (continuous_apply i)) ≫ (barPiSingIso G').hom =
      (barPiNerveIso G).hom ≫ piMap fun i => barCmp (φ i) (hφ i) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

variable (R : Type) [CommRing R]

theorem chainQI_barCmp_pi (h : ∀ i, ChainQI R (barCmp (φ i) (hφ i))) :
    ChainQI R (barCmp (MonoidHom.piMap φ) (continuous_pi fun i => (hφ i).comp (continuous_apply i))) := by
  have e : barCmp (MonoidHom.piMap φ) (continuous_pi fun i => (hφ i).comp (continuous_apply i)) =
      (barPiNerveIso G).hom ≫ (piMap fun i => barCmp (φ i) (hφ i)) ≫ (barPiSingIso G').inv := by
    rw [← Category.assoc, ← barCmp_pi, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact chainQI_comp R (chainQI_of_isIso R _)
    (chainQI_comp R (chainQI_piMap R _ h) (chainQI_of_isIso R _))

/-- **`B((F̄_qˣ)^j) → diag Sing B((ℂˣ)^j)` is a mod-`p` chain quasi-isomorphism** for `p ≠ q`. -/
theorem chainQI_teichBar_pow {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (p : ℕ) [Fact p.Prime] (hpq : p ≠ q)
    (j : ℕ) :
    ChainQI (ZMod p) (barCmp (MonoidHom.piMap fun _ : Fin j => teichDisc E)
      (continuous_pi fun _ => (continuous_of_discreteTopology (f := teichDisc E)).comp (continuous_apply _))) :=
  chainQI_barCmp_pi (fun _ : Fin j => teichDisc E) (fun _ => continuous_of_discreteTopology) (ZMod p)
    fun _ => chainQI_teichBar E p hpq

end StableAdams.ArithmeticFractureSquare.PointNerve
