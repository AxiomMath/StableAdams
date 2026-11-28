module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.Basic
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.MonoidContinuity
import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `P = ρ⁻¹ Q` (`rigid-equivalence-subspace-fibrations`, part 2)

* `pr_zero`, `bK_rhoSet`: `ρ` preserves the selected point.
* `fSing_rhoSet`: the singleton maps of `ρ p` are `p_{0,i} ∘ ins_i`.
* **`mem_PSet_iff`**: `p ∈ P ⟺ ρ p ∈ Q`. If all `p_S` are pointed homotopy equivalences, their singleton
  cases give `ρ p ∈ Q`. Conversely `r_S ∘ p_S` on fibres is the product of the singleton maps (through
  `thetaHomeo`), a pointed homotopy equivalence; `r_S` is weak on fibres; so `p_S` is weak, hence a
  pointed homotopy equivalence (pointed CW-type Whitehead). `S = {0}` is included.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
theorem pr_zero (e : Bse E) : pr E (zero n) e = e := by
  show (E.map (retr0 (zero n))) e = e
  rw [show retr0 (zero n) = 𝟙 _ from RigidSubset.hom_ext rfl, E.map_id]; rfl

theorem bK_rhoSet (p : NatSet Yf E) : bK (rhoSet p) = bF p := pr_zero _

theorem fSing_rhoSet (p : NatSet Yf E) (i : Fin n) (y : Yf.Y i) :
    fSing (rhoSet p) i y = p.1 (sing i) (ins Yf i y) := by
  change E.map (𝟙 (sing i)) (p.1 (sing i) (ins Yf i y)) = _
  rw [E.map_id]; rfl

/-- The singleton component of `p`, through the insertion. -/
def sComp (p : NatSet Yf E) (i : Fin n) : C(Yf.Y i, Fib E (sing i) (bF p)) :=
  (compF p (sing i)).comp (insHomeo Yf i : C(Yf.Y i, Fobj Yf (sing i)))

theorem sComp_ptd_iff (p : NatSet Yf E) (i : Fin n) :
    IsPtdHE (sComp p i) (Yf.y₀ i) (secF E (sing i) (bF p)) ↔
      IsPtdHE (fSingF (rhoSet p) i) (Yf.y₀ i) (secF E (sing i) (bK (rhoSet p))) :=
  ⟨fun h => isPtdHE_fib_congr _ (sing i) (bK_rhoSet p).symm _ _ (fun y => (fSing_rhoSet p i y).symm) h,
    fun h => isPtdHE_fib_congr _ (sing i) (bK_rhoSet p) _ _ (fun y => fSing_rhoSet p i y) h⟩

/-- **`p ∈ P ⟺ ρ p ∈ Q`.** -/
theorem mem_PSet_iff (H : RigidHyp Yf E) (p : NatSet Yf E) : p ∈ PSet Yf E ↔ rhoSet p ∈ QSet Yf E := by
  constructor
  · intro hp i
    exact (sComp_ptd_iff p i).1 ((isPtdHE_ins i).comp (hp (sing i)))
  · intro hq S
    have hs : ∀ j : Crd S, IsPtdHE (sComp p j.1) (Yf.y₀ j.1) (secF E (sing j.1) (bF p)) :=
      fun j => (sComp_ptd_iff p j.1).2 (hq j.1)
    -- the product of the singleton maps
    have hprod := isPtdHE_piK (X := fun j : Crd S => Yf.Y j.1) (Y := fun j : Crd S => Fib E (sing j.1) (bF p))
      (fun j => sComp p j.1) (fun j => Yf.y₀ j.1) (fun j => secF E (sing j.1) (bF p)) hs
    let Θ := thetaHomeo (H.wh (zero n)) S (bF p)
    let π : C(Fobj Yf S, StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ j : Crd S, Fib E (sing j.1) (bF p))) :=
      piK (X := fun j : Crd S => Yf.Y j.1) (Y := fun j : Crd S => Fib E (sing j.1) (bF p))
        fun j => sComp p j.1
    have hΨ : IsCubicalWeakEquivalence ((Θ : C(_, fiber (kBase E S) (bF p))).comp π) :=
      cweak_comp hprod.isCubicalWeakEquivalence (cweak_homeo Θ)
    let c : C(Fobj Yf S, fiber (pr E S) (bF p)) := compF p S
    have heq : (Θ : C(_, fiber (kBase E S) (bF p))).comp π =
        (fiberMap (rmap E S) (kBase_comp_rmap E S) (bF p)).comp c := by
      ext x
      apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := KSet E S)).injective
      apply Subtype.ext
      refine Prod.ext (pr_eval p S x).symm (funext fun j => ?_)
      show p.1 (sing j.1) (ins Yf j.1 (coord Yf x j)) = E.map (retrS S j) (p.1 S x)
      rw [p.2 (retrS S j) x, Fmap_retrS]
    rw [heq] at hΨ
    have hc : IsCubicalWeakEquivalence c := cweak_of_comp_left (H.fibW S (bF p)) hΨ
    exact weak_to_ptd H (compF p S) (compF_ptF p S) hc

end StableAdams.ConnectiveComplexKTheory.Principalization
