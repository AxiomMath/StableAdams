module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.Comparison
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Kan replacement comparison for the unpointed `𝒫_p`

* `vPt K x`: the realized vertex of an arbitrary simplicial set (equal to `realPt` for Kan
  complexes, `vPt_eq_realPt`), natural in all maps (`vPt_natural`);
* `weq_completion_map`, `weq_ratCompletion_map`: `C_p` and `ℚ_∞` send weak equivalences of
  arbitrary simplicial sets (with a vertex) to weak equivalences (homology invariance);
* **`weq_PUMap`**: for a weak equivalence `f : K → K'` into a simply connected Kan complex of finite
  type (no Kan condition on `K`), `𝒫_p f` is a weak equivalence; in particular the natural map
  `𝒫_p K → 𝒫_p (Sing |K|)` induced by the unit (`weq_PUMap_unit`);
* `transfer_of_target`: for a map of cospans of weak homotopy equivalences, Mayer–Vietoris
  surjectivity and simple connectivity transfer backward from the target, and the induced map of
  homotopy pullbacks is a weak equivalence.
-/

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Totalization
  StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open scoped Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

/-! ### The realized vertex of an arbitrary simplicial set -/

/-- The point of `|K|` of a vertex `x`, for any simplicial set. -/
def vPt (K : SSet.{u}) (x : K _⦋0⦌) : SSet.toTop.obj K :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app K).app _ x)

lemma vPt_eq_realPt (K : SSet.{u}) [KanComplex K] (x : K _⦋0⦌) : vPt K x = realPt K x :=
  (realPt_eq_unit K x).symm

lemma vPt_natural {K K' : SSet.{u}} (f : K ⟶ K') (x : K _⦋0⦌) :
    (SSet.toTop.map f).hom (vPt K x) = vPt K' (f.app _ x) := by
  have := congrArg (fun φ => φ.app _ x) (sSetTopAdj.unit.naturality f)
  change TopCat.toSSetObj₀Equiv ((TopCat.toSSet.map (SSet.toTop.map f)).app _
    ((sSetTopAdj.unit.app K).app _ x)) = _
  exact congrArg TopCat.toSSetObj₀Equiv this.symm

/-! ### Homology invariance of the completions -/

section Invariance

variable (p : ℕ) [hp : _root_.Fact p.Prime] {K K' : SSet.{u}} (f : K ⟶ K')
  (hf : SSetW.IsWeakEquivalence f) (x : K _⦋0⦌)

include hf x in
theorem weq_completion_map : SSetW.IsWeakEquivalence ((completionFunctor p).map f) :=
  BKModP.tot_resolutionMap_isWeakEquivalence_of_homology (Fp.{u} p) f x fun n =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).1
      ((StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence f hf (Fp.{u} p)).quasiIsoAt n)

omit hp in
include hf x in
theorem weq_ratCompletion_map : SSetW.IsWeakEquivalence (ratCompletionFunctor.map f) :=
  (rat_completion_map_isWeakEquivalence f x (isRatHomologyEquiv_of_isWeakEquivalence f hf)).2

include hf x in
theorem weq_ratCompletion_completion_map :
    SSetW.IsWeakEquivalence (ratCompletionFunctor.map ((completionFunctor p).map f)) :=
  (rat_completion_map_isWeakEquivalence _ ((completionUnit p K).app _ x)
    (isRatHomologyEquiv_of_isWeakEquivalence _ (weq_completion_map p f hf x))).2

end Invariance

/-! ### Weak homotopy equivalences into simply connected spaces -/

lemma conn_of_weakHE {Y Y' : Type u} [TopologicalSpace Y] [TopologicalSpace Y'] {g : C(Y, Y')}
    (hg : IsWeakHomotopyEquivalence g) [SimplyConnectedSpace Y'] :
    PathConnectedSpace Y ∧ ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y) := by
  have h' := (pathConnectedSpace_iff_zerothHomotopy.1 (inferInstance : PathConnectedSpace Y'))
  refine ⟨pathConnectedSpace_iff_zerothHomotopy.2 ⟨?_, hg.1.1.subsingleton⟩, fun y => ?_⟩
  · obtain ⟨c⟩ := h'.1
    obtain ⟨d, -⟩ := hg.1.2 c
    exact ⟨d⟩
  · have : Subsingleton (HomotopyGroup (Fin 1) Y' (g y)) :=
      SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
    exact (hg.2 0 y).1.subsingleton

/-! ### `𝒫_p` of a weak equivalence -/

lemma MVSurj.congr_yc {Y B C : Type*} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]
    {r : C(Y, B)} {l : C(C, B)} {y₀ y₀' : Y} {c₀ c₀' : C} {h₀ : r y₀ = l c₀}
    (h₀' : r y₀' = l c₀') (ey : y₀ = y₀') (ec : c₀ = c₀') {m : ℕ} (H : MVSurj r l y₀ c₀ h₀ m) :
    MVSurj r l y₀' c₀' h₀' m := by
  subst ey ec
  exact H

section WeqMap

variable (p : ℕ) [hp : _root_.Fact p.Prime] (K' : SSet.{u}) [KanComplex K'] (x' : K' _⦋0⦌)
  (h0 : Subsingleton K'.π₀) (h1 : ∀ y, Subsingleton (KanCx.π K' 1 y))

include x' h0 h1 in
lemma sc_PU_spaces :
    SimplyConnectedSpace (SSet.toTop.obj (ratCompletionFunctor.obj K')) ∧
    SimplyConnectedSpace (SSet.toTop.obj (ratCompletionFunctor.obj ((completionFunctor p).obj K'))) ∧
    SimplyConnectedSpace (SSet.toTop.obj ((completionFunctor p).obj K')) := by
  let _ := kanComplex_ratCompletion K' x'
  let _ : KanComplex (ratCompletionFunctor.obj K') := kanComplex_ratCompletion K' x'
  let _ : KanComplex ((completionFunctor p).obj K') := kanComplex_affineCompletion (Fp.{u} p) K' x'
  let _ : KanComplex ((Cp.{u} p).obj K') := kanComplex_affineCompletion (Fp.{u} p) K' x'
  let xC := (completionUnit p K').app _ x'
  let _ : KanComplex (ratCompletionFunctor.obj ((completionFunctor p).obj K')) :=
    kanComplex_ratCompletion _ xC
  let _ : KanComplex (ratCompletion ((completionFunctor p).obj K')) := kanComplex_ratCompletion _ xC
  have hc := completion_conn p K' x' 1 h0 fun j hj y => by
    obtain rfl : j = 0 := by omega
    exact h1 y
  obtain ⟨q0, q1, -⟩ := ratCompletion_simplyConnected_rational K' x'
    (reducedHomology_vanish_of_simplyConnected K' x' h0 h1)
  obtain ⟨c0, c1, -⟩ := ratCompletion_simplyConnected_rational ((completionFunctor p).obj K') xC
    (reducedHomology_vanish_of_simplyConnected _ xC hc.1 (hc.2 0 (by omega)))
  exact ⟨simplyConnectedSpace_realization ((ratCompletionUnit K').app _ x') q0 (q1 _),
    simplyConnectedSpace_realization ((ratCompletionUnit _).app _ xC) c0 (c1 _),
    simplyConnectedSpace_realization xC hc.1 (hc.2 0 (by omega) _)⟩

variable {K : SSet.{u}} (f : K ⟶ K') (hf : SSetW.IsWeakEquivalence f) (x : K _⦋0⦌)
  (hfg : ∀ i, FGπ K' (f.app _ x) i)

include hf h0 h1 hfg in
/-- **`𝒫_p` of a weak equivalence into a simply connected Kan complex of finite type is a weak
equivalence** (no Kan condition on the source). -/
theorem weq_PUMap : IsCubicalWeakEquivalence (PUMap p f).hom := by
  let _ : KanComplex (completion p K') := kanComplex_affineCompletion (Fp.{u} p) K' (f.app _ x)
  obtain ⟨sY, sB, sC⟩ := sc_PU_spaces p K' (f.app _ x) h0 h1
  have wa := weq_ratCompletion_map f hf x
  have wc := weq_completion_map p f hf x
  have wb := weq_ratCompletion_completion_map p f hf x
  obtain ⟨pY, πY⟩ := conn_of_weakHE (g := aUMap f) wa
  obtain ⟨pB, πB⟩ := conn_of_weakHE (g := bUMap p f) wb
  obtain ⟨pC, πC⟩ := conn_of_weakHE (g := cUMap p f) wc
  set q := vPt K x
  have hq : (SSet.toTop.map f).hom q = realPt K' (f.app _ x) :=
    (vPt_natural f x).trans (vPt_eq_realPt K' _)
  have ey : aU K' (realPt K' (f.app _ x)) = aUMap f (aU K q) := by
    have h := congrArg (fun ψ => (SSet.toTop.map ψ).hom q) (ratCompletionUnit_naturality f)
    rw [← hq]
    exact ((congrArg (fun φ => φ q) (toTop_map_comp_hom f (ratCompletionUnit K'))).symm.trans h).trans
      (congrArg (fun φ => φ q) (toTop_map_comp_hom _ _))
  have ec : κU p K' (realPt K' (f.app _ x)) = cUMap p f (κU p K q) := by
    have h := congrArg (fun ψ => (SSet.toTop.map ψ).hom q) (completionUnit_naturality p f)
    rw [← hq]
    exact ((congrArg (fun φ => φ q) (toTop_map_comp_hom f (completionUnit p K'))).symm.trans h).trans
      (congrArg (fun φ => φ q) (toTop_map_comp_hom _ _))
  have hT : ∀ m, MVSurj (rU p K') (lU p K') (aUMap f (aU K q)) (cUMap p f (κU p K q))
      (hoBase' (aUMap f) (bUMap p f) (cUMap p f) (rU_square f) (lU_square f)
        (DFunLike.congr_fun (sqU p K) q)) m := fun m =>
    MVSurj.congr_yc _ ey ec (mvSurj_N p K' (f.app _ x) h0 h1 hfg m)
  have hS : ∀ m, MVSurj (rU p K) (lU p K) (aU K q) (κU p K q) (DFunLike.congr_fun (sqU p K) q) m :=
    fun m => MVSurj.of_target (aUMap f) (bUMap p f) (cUMap p f) (rU_square f) (lU_square f) _
      (bij_sffc01_of_weq wa (m + 1) _).2 (bij_sffc01_of_weq wc (m + 1) _).2
      (bijective_sffc01_transport _ _ _ (bij_sffc01_of_weq wb (m + 1) _)).1 (hT m)
  have : SimplyConnectedSpace (PUp p K) :=
    (ho_simplyConnected _ _ _ πY πB πC (hS 0) : SimplyConnectedSpace (hoPullback (rU p K) (lU p K)))
  have : SimplyConnectedSpace (PUp p K') := simplyConnected_PU p K' (f.app _ x) h0 h1 hfg
  refine isCubicalWeakEquivalence_of_simplyConnected (PUMap p f).hom
    (hoPoint (rU p K) (lU p K) (κU p K q) (aU K q) (DFunLike.congr_fun (sqU p K) q)) fun k => ?_
  exact bij_sffc01_rfl _ (hoPbMap_hoPoint (aUMap f) (bUMap p f) (cUMap p f) (rU_square f)
    (lU_square f) _) (bijective_hoPbMap (aUMap f) (bUMap p f) (cUMap p f) (rU_square f)
    (lU_square f) _ (k + 1) (bij_sffc01_of_weq wa (k + 1) _) (bij_sffc01_of_weq wc (k + 1) _)
    (bijective_sffc01_transport _ _ _ (bij_sffc01_of_weq wb (k + 1) _)).1 (hS (k + 1)) (hT (k + 1)))

end WeqMap

/-! ### The Kan replacement -/

/-- **The natural Kan replacement comparison** `𝒫_p K → 𝒫_p (Sing |K|)`, induced by the unit, is a
weak equivalence whenever `Sing |K|` is simply connected of finite type (no Kan condition on
`K`). -/
theorem weq_PUMap_unit (p : ℕ) [hp : _root_.Fact p.Prime] (K : SSet.{u}) (x : K _⦋0⦌)
    (h0 : Subsingleton (TopCat.toSSet.obj (SSet.toTop.obj K)).π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π (TopCat.toSSet.obj (SSet.toTop.obj K)) 1 y))
    (hfg : ∀ i, FGπ (TopCat.toSSet.obj (SSet.toTop.obj K)) ((sSetTopAdj.unit.app K).app _ x) i) :
    IsCubicalWeakEquivalence (PUMap p (sSetTopAdj.unit.app K)).hom :=
  weq_PUMap p _ h0 h1 _ (KanQuillen.isWeakEquivalence_unit K) x hfg

/-! ### Transfer along cospan maps of weak homotopy equivalences -/

section Transfer

variable {Y B C Y' B' C' : Type u} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace Y'] [TopologicalSpace B'] [TopologicalSpace C']
  {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l' : C(C', B')}
  (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r)
  (h2 : l'.comp c = b.comp l) (ha : IsWeakHomotopyEquivalence a)
  (hb : IsWeakHomotopyEquivalence b) (hc : IsWeakHomotopyEquivalence c)
  {y₀ : Y} {c₀ : C} (h₀ : r y₀ = l c₀)

include ha hb hc in
/-- **Backward transfer**: from Mayer–Vietoris surjectivity and simple connectivity of the target
(spaces and homotopy pullback), the source homotopy pullback is simply connected, has
Mayer–Vietoris surjectivity, and the induced map is a weak equivalence. -/
theorem transfer_of_target [SimplyConnectedSpace Y'] [SimplyConnectedSpace B']
    [SimplyConnectedSpace C'] [SimplyConnectedSpace (hoPullback r' l')]
    (hT : ∀ m, MVSurj r' l' (a y₀) (c c₀) (hoBase' a b c h1 h2 h₀) m) :
    (∀ m, MVSurj r l y₀ c₀ h₀ m) ∧ SimplyConnectedSpace (hoPullback r l) ∧
      IsCubicalWeakEquivalence (hoPbMap a b c h1 h2) := by
  obtain ⟨pY, πY⟩ := conn_of_weakHE ha
  obtain ⟨pB, πB⟩ := conn_of_weakHE hb
  obtain ⟨pC, πC⟩ := conn_of_weakHE hc
  have hS : ∀ m, MVSurj r l y₀ c₀ h₀ m := fun m =>
    MVSurj.of_target a b c h1 h2 h₀ (bij_sffc01_of_weakHE ha (m + 1) _).2
      (bij_sffc01_of_weakHE hc (m + 1) _).2
      (bijective_sffc01_transport _ _ _ (bij_sffc01_of_weakHE hb (m + 1) _)).1 (hT m)
  have hsc : SimplyConnectedSpace (hoPullback r l) := ho_simplyConnected _ _ _ πY πB πC (hS 0)
  refine ⟨hS, hsc, isCubicalWeakEquivalence_of_simplyConnected _ (hoPoint r l c₀ y₀ h₀)
    fun k => bij_sffc01_rfl _ (hoPbMap_hoPoint a b c h1 h2 h₀) (bijective_hoPbMap a b c h1 h2 h₀
      (k + 1) (bij_sffc01_of_weakHE ha (k + 1) _) (bij_sffc01_of_weakHE hc (k + 1) _)
      (bijective_sffc01_transport _ _ _ (bij_sffc01_of_weakHE hb (k + 1) _)).1 (hS (k + 1))
      (hT (k + 1)))⟩

end Transfer

end StableAdams.ArithmeticFractureSquare.ModP
