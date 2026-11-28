module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.SectionedFibrationClassification Opposite Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr


/-!
# The fibre type of the actual zero-section projection over every point

* `ActConn.pathConnectedSpace_of_transitive` (generic): the singular action bar of a transitive continuous action is
  path connected (an explicit edge `x ⟶ x · g` joins any two vertices);
* **`pathConnectedSpace_rigidGL_empty`**, `pathConnectedSpace_rigidGLU_empty`: the zero-section bar `E_I^∅` is path
  connected (`GL_I^+` acts transitively on its objects);
* **`topWE_fiber_projR`**: every homotopy fibre of the realized zero-section projection `|E(I, S)| → |E(I, ∅)|` is
  weakly equivalent to `∏_t V_t` (`isCubicalWeakEquivalence_rigidFiberComparison` at the base vertex, transported
  along paths).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.ActConn

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G] [T2Space G]
  {X : Type} [TopologicalSpace X] (α : ContRightAction X G)

instance : Subsingleton (Simp 0) := ⟨fun a b => Subtype.ext (funext fun i => by
  have ha := a.2.2; have hb := b.2.2
  rw [Fin.sum_univ_one] at ha hb
  rw [Subsingleton.elim i 0, ha, hb])⟩

/-- A point of the topological `0`-simplex. -/
def t₀ : Simp 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

variable {α}

/-- Vertices of the action bar are determined by their object. -/
theorem vertex_ext {e e' : α.actionCat.singNerve _⦋0⦌} (h : x0 e t₀ = x0 e' t₀) : e = e' :=
  action_ext (ContinuousMap.ext fun t => by rw [Subsingleton.elim t t₀]; exact h)
    (bar_ext fun _ => funext fun i => i.elim0)

variable (G) in
/-- The constant `1`-simplex of `B_sing G` with label `g`. -/
def bar1 (g : G) : singBar G _⦋1⦌ :=
  (sEquiv (barCat G) 1).symm (ContinuousMap.const _ ((pointAction G).toLevel (PUnit.unit, fun _ => g)))

theorem labs_bar1 (g : G) (t : Simp 1) : labs G (bar1 G g) t = fun _ => g := by
  unfold labs bar1
  rw [Equiv.apply_symm_apply]
  change ((pointAction G).ofLevel ((pointAction G).toLevel (PUnit.unit, fun _ => g))).2 = _
  rw [ContRightAction.ofLevel_toLevel]

/-- **The edge `x ⟶ x · g`** of the action bar. -/
def edge (x : X) (g : G) : α.actionCat.singNerve _⦋1⦌ := mkE (ContinuousMap.const _ x) (bar1 G g)

theorem x0_δ_edge (x : X) (g : G) (i : Fin 2) (t : Simp 0) :
    x0 (α.actionCat.singNerve.map (SimplexCategory.δ i).op (edge x g)) t =
      α.act x (ActionLevel.H (fun _ : Fin 1 => g) ((SimplexCategory.δ i).toOrderHom 0)) := by
  rw [x0_map, edge, x0_mkE, bundleProj_mkE, labs_bar1]
  rfl

/-- **Vertices related by the action are joined by an edge.** -/
theorem pi0_mk_eq {e e' : α.actionCat.singNerve _⦋0⦌} (g : G) (hg : α.act (x0 e t₀) g = x0 e' t₀) :
    SSet.π₀.mk e = SSet.π₀.mk e' :=
  SSet.π₀.sound (SSet.Edge.mk (edge (α := α) (x0 e t₀) g)
    (vertex_ext (by
      change x0 (α.actionCat.singNerve.map (SimplexCategory.δ 1).op _) t₀ = _
      rw [x0_δ_edge]
      change α.act _ (ContRightAction.pprod _ 0) = _
      rw [ContRightAction.pprod_zero, α.act_one]))
    (vertex_ext (by
      change x0 (α.actionCat.singNerve.map (SimplexCategory.δ 0).op _) t₀ = _
      rw [x0_δ_edge]
      change α.act _ (ContRightAction.pprod _ 1) = _
      rw [← hg]
      congr 1
      exact (ContRightAction.pprod_succ _ 0).trans (by rw [Fin.castSucc_zero, ContRightAction.pprod_zero, one_mul]))))

/-- **The action bar of a transitive action is path connected.** -/
theorem pathConnectedSpace_of_transitive (x : X) (htr : ∀ x y : X, ∃ g, α.act x g = y) :
    PathConnectedSpace (SSet.toTop.obj α.actionCat.singNerve) := by
  refine StableAdams.ArithmeticFractureSquare.BKCompleteness.pathConnectedSpace_realization (α.actionCat.singBase x (op ⦋0⦌)) ⟨?_⟩
  intro a b
  obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨e', rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨g, hg⟩ := htr (x0 e t₀) (x0 e' t₀)
  exact pi0_mk_eq g hg

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.ActConn

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

open ActConn

variable (n : ℕ) (I : Fin n → ℕ)

instance subsingleton_rigidFam_empty (t : Fin n) : Subsingleton ((rigidFam n I ∅).X t) :=
  ⟨fun a b => Subtype.ext (by
    have ha := a.2; have hb := b.2
    simp only [Finset.notMem_empty, decide_false, sphSet, Bool.false_eq_true, ite_false,
      Set.mem_singleton_iff] at ha hb
    rw [ha, hb])⟩

/-- **The zero-section bar `B_I = E_I^∅` is path connected**: `GL_I^+` acts transitively on its objects. -/
theorem pathConnectedSpace_rigidGL_empty :
    PathConnectedSpace (SSet.toTop.obj (rigidGL n I ∅).actionCat.singNerve) :=
  pathConnectedSpace_of_transitive (baseObj n I) fun x y =>
    ⟨(1, x.2⁻¹ * y.2), Prod.ext (funext fun _ => Subsingleton.elim _ _) (mul_inv_cancel_left x.2 y.2)⟩

/-- The universe-one version. -/
theorem pathConnectedSpace_rigidGLU_empty :
    PathConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj (rigidGL n I ∅).actionCat.singNerve)) :=
  haveI := pathConnectedSpace_rigidGL_empty n I
  (hU _).symm.surjective.pathConnectedSpace (hU _).symm.continuous


variable (S : Finset (Fin n))

/-- The realized zero-section projection `|E(I, S)| → |E(I, ∅)|`. -/
abbrev projR : C(SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj (rigidGL n I S).actionCat.singNerve),
    SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj (rigidGL n I ∅).actionCat.singNerve)) :=
  (SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := I) S ∅))).hom

/-- **The homotopy fibre of the actual zero-section projection over the base vertex** is weakly equivalent to
`∏_t V_t` (`V_t = 𝕊^{2 i_t}` for `t ∈ S`, a point otherwise). -/
theorem topWE_fiber_projR_base :
    TopWE (TopCat.of (fiber (endpointMap (projR n I S)) (Bpt n I).base)) (TopCat.of (ULift.{1} (FibX n I S))) := by
  have e1 := TopWE.of_homeo (A := TopCat.of (pathFiber (projR n I S) (Bpt n I).base))
    (B := TopCat.of (fiber (endpointMap (projR n I S)) (Bpt n I).base)) (endpointFiberHomeomorph _ _)
  have e2 := TopWE.of_weq (A := TopCat.of (Fpt n I S).carrier) (B := TopCat.of (pathFiber (projR n I S) (Bpt n I).base))
    _ (isCubicalWeakEquivalence_rigidFiberComparison n I S)
  have e3 := TopWE.of_weq (A := TopCat.of (Fpt n I S).carrier) (B := TopCat.of (ULift.{1} (FibX n I S)))
    (((Homeomorph.ulift.{1, 0} (X := FibX n I S)).symm : C(FibX n I S, ULift.{1} (FibX n I S))).comp (fibCounit n I S))
    ((isCubicalWeakEquivalence_homeomorph _).comp (isCubicalWeakEquivalence_fibCounit n I S))
  exact (e1.symm.trans e2.symm).trans e3

/-- **The fibre type of the actual zero-section projection**: every homotopy fibre of `|E(I, S)| → |E(I, ∅)|` is
weakly equivalent to `∏_t V_t` (the base is path connected). -/
theorem topWE_fiber_projR (b) :
    TopWE (TopCat.of (fiber (endpointMap (projR n I S)) b)) (TopCat.of (ULift.{1} (FibX n I S))) :=
  haveI := pathConnectedSpace_rigidGLU_empty n I
  (topWE_fiber_of_joined _ (PathConnectedSpace.joined b (Bpt n I).base)).trans (topWE_fiber_projR_base n I S)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
