module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.RegularBar
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMapWeakEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre bar, its evaluation augmentation and the orbit functor

For `b ∈ B` the strict fibre `P_b` is a closed (hence CGWH) subspace of `P`, and `G` acts on it by
`g · p = p ∘ g` (`leftFib`). The bar `B(F(S), G, P_b)` (`fibBar`) has the evaluation augmentation
`fibEv : (x, g₁, …, g_q, p) ↦ p_S(x g₁ ⋯ g_q) ∈ E(S)_b` (`fibEv_app`).

For `p ∈ P_b`, the component `p_S : F(S) → E(S)_b` is a pointed homotopy equivalence (`pS_ptd`), and
the orbit functor `(x, g, h) ↦ (x, g, h · p)` (`orbFun`) from `B(F(S), G, G)` to `B(F(S), G, P_b)`
is levelwise `1 × 1 × α_p` on `F(S) ×ₖ Gᵠ ×ₖ G` (`ofLevel₂_orbFun`, `orbFun_levelMap_eq`), a weak
homotopy equivalence in every level (`isWeak_orbFun_level`).
-/

open CategoryTheory Opposite Topology Simplicial StableAdams.SimplicialSpaceRealization StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
  (H : RigidHyp Yf E)

/-! ### The coefficient `P_b` -/

theorem cg_PFib (b : Bse E) : UCompactlyGeneratedSpace.{u} (PFib H b) := by
  have : T1Space (Bse E) := (H.wh (zero n)).t1Space
  exact StableAdams.SimplicialSpaceRealization.uCompactlyGeneratedSpace_of_isClosed_subtype
    (isClosed_singleton.preimage ((bQ Yf E).comp (rhoP H)).continuous)

theorem wh_PFib (b : Bse E) : StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (PFib H b) :=
  (isWeakHausdorff_PE H.wh).subtype _

/-- The map `G ×ₖ P_b → G ×ₖ P`. -/
def kIncl (b : Bse E) : C(StableAdams.SectionedFibrationClassification.KSpace (GK Yf × PFib H b), kProd.{u} (GK Yf) (PE Yf E)) :=
  (kifyMap.{u} (ContinuousMap.prodMap (ContinuousMap.id (GK Yf)) ⟨Subtype.val, continuous_subtype_val⟩)).comp
    ⟨kspK _ _, (kspK _ _).continuous⟩

/-- **`G` acting on `P_b`** by `g · p = p ∘ g`. -/
def leftFib (b : Bse E) : ContLeftAction (GK Yf) (PFib H b) where
  act g p := ⟨actP g p.1, (bPP_actP H g p.1).trans p.2⟩
  one_act _ := rfl
  mul_act _ _ _ := rfl
  cgY := cg_PFib H b
  whY := wh_PFib H b
  continuous_act := (continuous_actPk.comp (kIncl H b).continuous).subtype_mk _

variable (S : Rig n) (b : Bse E)

/-- **The fibre bar `B(F(S), G, P_b)`.** -/
abbrev fibBar : ContArrowCat.{u} := (rightAct Yf S).twoSidedCat (leftFib H b)

/-- The value of a transformation in `E(S)_b`. -/
def fibOb : C(StableAdams.SectionedFibrationClassification.KSpace (Fobj Yf S × PFib H b), Fib E S b) :=
  ⟨fun o => ⟨(pNat (show Fobj Yf S × PFib H b from o).2).1 S (show Fobj Yf S × PFib H b from o).1,
      (pr_eval _ _ _).trans (bF_pNat H _)⟩, by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun o : StableAdams.SectionedFibrationClassification.KSpace (Fobj Yf S × PFib H b) =>
        (show StableAdams.SectionedFibrationClassification.KSpace (Fobj Yf S × PE Yf E) from
          ((show Fobj Yf S × PFib H b from o).1, (show Fobj Yf S × PFib H b from o).2.1)) :=
      StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{u, u}
        (ContinuousMap.prodMap (ContinuousMap.id _) ⟨Subtype.val, continuous_subtype_val⟩)
    exact (evalOb (E := E) S).continuous.comp hc⟩

/-- **The fibre evaluation augmentation** `B(F(S), G, P_b) ⟶ const E(S)_b`. -/
def fibEv : (fibBar H S b).internalNerve ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of (Fib E S b)) :=
  invAug (fibBar H S b) (Z := TopCat.of (Fib E S b)) (fibOb H S b) fun _ => rfl

/-- The fibre evaluation formula `(x, g₁, …, g_q, p) ↦ p_S(x g₁ ⋯ g_q)` on vertex `0`. -/
theorem fibEv_app (q : SimplexCategory) (F : (fibBar H S b).Level q.len) :
    ((fibEv H S b).app (op q) F).1 =
      (pNat (show Fobj Yf S × PFib H b from F.obj 0).2).1 S (show Fobj Yf S × PFib H b from F.obj 0).1 := rfl

/-! ### The orbit functor -/

variable {H b}

/-- The component `p_S : F(S) → E(S)_b` of a point `p ∈ P_b`. -/
def pS (p : PFib H b) : C(Fobj Yf S, Fib E S b) :=
  ⟨fun x => ⟨(pNat p).1 S x, (pr_eval _ _ _).trans (bF_pNat H p)⟩,
    (toCM ((pNat p).1 S)).continuous.subtype_mk _⟩

theorem pS_ptd (p : PFib H b) : IsPtdHE (pS S p) (ptF Yf S) (secF E S b) :=
  isPtdHE_fib_congr _ S (bF_pNat H p) (compF (pNat p) S) (pS S p) (fun _ => rfl)
    ((WithGeneratedByTopology.equiv p.1).2 S)

/-- **The orbit functor** `B(F(S), G, G) → B(F(S), G, P_b)`, `(x, g, h) ↦ (x, g, h · p)`. -/
def orbFun (p : PFib H b) : ContArrowFunctor (regBar (rightAct Yf S)) (fibBar H S b) where
  obMap o := show Fobj Yf S × PFib H b from ((show Fobj Yf S × GK Yf from o).1, alphaP H p (show Fobj Yf S × GK Yf from o).2)
  morMap m := show Fobj Yf S × (GK Yf × PFib H b) from
    ((show Fobj Yf S × (GK Yf × GK Yf) from m).1, (show Fobj Yf S × (GK Yf × GK Yf) from m).2.1,
      alphaP H p (show Fobj Yf S × (GK Yf × GK Yf) from m).2.2)
  continuous_obMap := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{u, u}
    (ContinuousMap.prodMap (ContinuousMap.id _) (alphaP H p))
  continuous_morMap := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{u, u}
    (ContinuousMap.prodMap (ContinuousMap.id _) (ContinuousMap.prodMap (ContinuousMap.id _) (alphaP H p)))
  src_morMap m := by
    change (((show Fobj Yf S × (GK Yf × GK Yf) from m).1, (leftFib H b).act _ (alphaP H p _)) :
      Fobj Yf S × PFib H b) = (_, alphaP H p (_ * _))
    exact Prod.ext rfl (Subtype.ext (alphaP_mul H p _ _).symm)
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- The level formula `1 × 1 × α_p`. -/
theorem ofLevel₂_orbFun (p : PFib H b) {q : ℕ} (F : (regBar (rightAct Yf S)).Level q) :
    (rightAct Yf S).ofLevel₂ (leftFib H b) ((orbFun S p).levelMap q F) =
      (((rightAct Yf S).ofLevel₂ (leftReg (rightAct Yf S)) F).1,
        ((rightAct Yf S).ofLevel₂ (leftReg (rightAct Yf S)) F).2.1,
        alphaP H p ((rightAct Yf S).ofLevel₂ (leftReg (rightAct Yf S)) F).2.2) := rfl

/-- The `k`-product map `1 × 1 × α_p`. -/
def levelK (p : PFib H b) (q : ℕ) :
    C(StableAdams.SectionedFibrationClassification.KSpace (Fobj Yf S × (Fin q → GK Yf) × GK Yf),
      StableAdams.SectionedFibrationClassification.KSpace (Fobj Yf S × (Fin q → GK Yf) × PFib H b)) :=
  (⟨(StableAdams.SimplicialSpaceRealization.BarLatch.kspaceKifyHomeo _).symm, (StableAdams.SimplicialSpaceRealization.BarLatch.kspaceKifyHomeo _).symm.continuous⟩ :
      C(kify.{u} (Fobj Yf S × (Fin q → GK Yf) × PFib H b), _)).comp
    ((kifyMap.{u} (ContinuousMap.prodMap (ContinuousMap.id _)
      (ContinuousMap.prodMap (ContinuousMap.id _) (alphaP H p)))).comp
    ⟨StableAdams.SimplicialSpaceRealization.BarLatch.kspaceKifyHomeo _, (StableAdams.SimplicialSpaceRealization.BarLatch.kspaceKifyHomeo _).continuous⟩)

theorem isWeak_levelK (p : PFib H b) (q : ℕ) : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (levelK S p q) := by
  have hα : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (alphaP H p) :=
    (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical _).2
      ((rigid_fiber_orbit_weak_equivalences H b).2 p).1
  refine (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph _).comp
    (((isWeak_kifyMap_iff _).2 (isWeak_prodMap StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id
      (isWeak_prodMap StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id hα))).comp
      (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph _))

theorem orbFun_levelMap_eq (p : PFib H b) (q : ℕ) :
    (⟨(orbFun S p).levelMap q, (orbFun S p).continuous_levelMap q⟩ :
        C((regBar (rightAct Yf S)).Level q, (fibBar H S b).Level q)) =
      (((rightAct Yf S).levelHomeomorph₂ (leftFib H b) q).symm : C(_, _)).comp
        ((levelK S p q).comp ((rightAct Yf S).levelHomeomorph₂ (leftReg (rightAct Yf S)) q : C(_, _))) := by
  ext F
  change (orbFun S p).levelMap q F = (rightAct Yf S).toLevel₂ (leftFib H b) _
  rw [← (rightAct Yf S).toLevel₂_ofLevel₂ (leftFib H b) ((orbFun S p).levelMap q F), ofLevel₂_orbFun]
  rfl

theorem isWeak_orbFun_level (p : PFib H b) (q : SimplexCategoryᵒᵖ) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (((orbFun S p).nerveMap.app q).hom) := by
  have h := orbFun_levelMap_eq S p q.unop.len
  have hw : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      (⟨(orbFun S p).levelMap q.unop.len, (orbFun S p).continuous_levelMap _⟩ :
        C((regBar (rightAct Yf S)).Level q.unop.len, (fibBar H S b).Level q.unop.len)) := by
    rw [h]
    exact (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph _).comp
      ((isWeak_levelK S p _).comp (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph _))
  exact hw

end StableAdams.ConnectiveComplexKTheory.Principalization
