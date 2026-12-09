module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.SpecField
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Separation.CompletelyRegular
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.TrivialFibration.CechNerve
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.Morphisms.Etale.ConnectedOverAlgClosed
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid Cech type of `Spec k` is `EGal`
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Topology Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable {k : Type u} [Field k] [IsAlgClosed k] {Ω : Type u} [Field Ω]

namespace RigidCover

variable (A : RigidCover Ω (Spec (.of k)))

/-- The summand index of a point of the total space. -/
noncomputable def idx (t : A.total) : Spec (.of Ω) ⟶ Spec (.of k) :=
  ((sigmaMk fun x => (A.nbhd x).U).symm t).1

omit [IsAlgClosed k] in
lemma idx_ι (x : Spec (.of Ω) ⟶ Spec (.of k)) (u : (A.nbhd x).U) :
    A.idx (Sigma.ι (fun x => (A.nbhd x).U) x u) = x := by
  rw [idx, ← sigmaMk_mk, Homeomorph.symm_apply_apply]

omit [IsAlgClosed k] in
lemma eq_ι_idx (t : A.total) :
    ∃ x u, t = Sigma.ι (fun x => (A.nbhd x).U) x u ∧ A.idx t = x :=
  ⟨_, _, ((sigmaMk _).apply_symm_apply t).symm.trans (sigmaMk_mk _ _ _), rfl⟩

instance (x : Spec (.of Ω) ⟶ Spec (.of k)) : IsIso (A.nbhd x).p :=
  isIso_of_etale_of_connected k _ _

/-- The `(n+1)`-fold fiber power of the total cover. -/
noncomputable abbrev fiberPow (n : ℕ) : Scheme.{u} :=
  widePullback (Spec (.of k)) (fun _ : Fin (n + 1) => A.total) fun _ => A.totalMap

/-- The tuple of summand indices of a point of the fiber power. -/
noncomputable def tupleOf {n : ℕ} (w : A.fiberPow n) : Fin (n + 1) → (Spec (.of Ω) ⟶ Spec (.of k)) :=
  fun i => A.idx ((WidePullback.π (fun _ => A.totalMap) i) w)

/-- The section `Spec k ⟶ U_{t_0} ×_k ⋯ ×_k U_{t_n}` of a tuple. -/
noncomputable def tupleLift {n : ℕ} (t : Fin (n + 1) → (Spec (.of Ω) ⟶ Spec (.of k))) :
    Spec (.of k) ⟶ A.fiberPow n :=
  WidePullback.lift (𝟙 _) (fun i => inv (A.nbhd (t i)).p ≫ Sigma.ι (fun x => (A.nbhd x).U) (t i))
    (fun i => by simp)

/-- The point of the fiber power attached to a tuple. -/
noncomputable def ptOf {n : ℕ} (t : Fin (n + 1) → (Spec (.of Ω) ⟶ Spec (.of k))) : A.fiberPow n :=
  A.tupleLift t (Classical.arbitrary _)

lemma tupleOf_ptOf {n : ℕ} (t : Fin (n + 1) → (Spec (.of Ω) ⟶ Spec (.of k))) :
    A.tupleOf (A.ptOf t) = t := by
  funext i
  rw [tupleOf, ptOf, ← Scheme.Hom.comp_apply, tupleLift, WidePullback.lift_π,
    Scheme.Hom.comp_apply, idx_ι]

lemma eq_ptOf_tupleOf {n : ℕ} (w : A.fiberPow n) : w = A.ptOf (A.tupleOf w) := by
  set ψ := (A.fiberPow n).fromSpecResidueField w
  set t := A.tupleOf w
  have hrange : ∀ i, Set.range (ψ ≫ WidePullback.π _ i) ⊆
      Set.range (Sigma.ι (fun x => (A.nbhd x).U) (t i)) := by
    rintro i _ ⟨s, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    obtain ⟨x, u, hu, hx⟩ := A.eq_ι_idx (WidePullback.π (fun _ => A.totalMap) i w)
    show _ ∈ Set.range (Sigma.ι (fun x => (A.nbhd x).U) (A.idx _))
    rw [hx]
    exact ⟨u, hu.symm⟩
  have hψ : ψ = (ψ ≫ WidePullback.base _) ≫ A.tupleLift t := by
    apply WidePullback.hom_ext
    · intro i
      have hfac := IsOpenImmersion.lift_fac _ _ (hrange i)
      set a := IsOpenImmersion.lift (Sigma.ι (fun x => (A.nbhd x).U) (t i)) _ (hrange i)
      have ha : a = (ψ ≫ WidePullback.base _) ≫ inv (A.nbhd (t i)).p := by
        rw [IsIso.eq_comp_inv, ← ι_totalMap, ← Category.assoc, hfac, Category.assoc,
          WidePullback.π_arrow]
      rw [Category.assoc, tupleLift, WidePullback.lift_π, ← hfac, ha, Category.assoc]
    · rw [Category.assoc, tupleLift, WidePullback.lift_base, Category.comp_id]
  obtain ⟨s⟩ : Nonempty (Spec ((A.fiberPow n).residueField w)) := inferInstance
  have := congrArg (fun f => f s) hψ
  simp only [ψ, Scheme.fromSpecResidueField_apply] at this
  rw [this, Scheme.Hom.comp_apply, ptOf]
  congr 1
  exact Subsingleton.elim _ _

/-- `π₀` of the `(n+1)`-fold fiber power is the set of `(n+1)`-tuples of geometric points. -/
noncomputable def pi0FiberPowEquiv (n : ℕ) :
    _root_.ConnectedComponents (A.fiberPow n) ≃ (Fin (n + 1) → (Spec (.of Ω) ⟶ Spec (.of k))) :=
  letI : TopologicalSpace (Spec (.of Ω) ⟶ Spec (.of k)) := ⊥
  haveI : DiscreteTopology (Spec (.of Ω) ⟶ Spec (.of k)) := ⟨rfl⟩
  have hc : Continuous (A.tupleOf (n := n)) := by
    refine continuous_pi fun i => ?_
    have h1 : Continuous (A.idx) :=
      (continuous_sigma fun _ => continuous_const).comp
        (sigmaMk fun x => (A.nbhd x).U).symm.continuous
    exact h1.comp (WidePullback.π (fun _ => A.totalMap) i).continuous
  { toFun := hc.connectedComponentsLift
    invFun := fun t => _root_.ConnectedComponents.mk (A.ptOf t)
    left_inv := fun c => by
      obtain ⟨w, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
      rw [hc.connectedComponentsLift_apply_coe]
      change _root_.ConnectedComponents.mk (A.ptOf (A.tupleOf w)) = _
      rw [← eq_ptOf_tupleOf]
    right_inv := fun t => by
      change hc.connectedComponentsLift (A.ptOf t : _root_.ConnectedComponents _) = t
      rw [hc.connectedComponentsLift_apply_coe, tupleOf_ptOf] }

end RigidCover

namespace RigidCover

omit [IsAlgClosed k] in
lemma idx_total {A B : RigidCover Ω (Spec (.of k))} {f : Spec (.of k) ⟶ Spec (.of k)}
    (φ : HomOver f A B) (t : A.total) : B.idx (φ.total t) = A.idx t ≫ f := by
  obtain ⟨x, u, rfl, -⟩ := A.eq_ι_idx t
  rw [← Scheme.Hom.comp_apply, ι_HomOver_total, Scheme.Hom.comp_apply, idx_ι, idx_ι]

end RigidCover


/-- The diagonal simplicial operator on fiber powers. -/
noncomputable abbrev diagOp (S : SimplicialRigidCover Ω (constSpec k)) {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :=
  (Functor.uncurry.obj (((Functor.whiskeringRight SimplexCategoryᵒᵖ (Arrow Scheme.{u})
    (SimplicialObject Scheme.{u})).obj SimplicialObject.cechNerve).obj
      (SimplicialRigidCover.arrowsFunctor.obj S))).map ((α.op, α.op) : (op ⦋n⦌, op ⦋n⦌) ⟶ (op ⦋m⦌, op ⦋m⦌))

omit [IsAlgClosed k] in
lemma rigidCechType_map_eq (S : SimplicialRigidCover Ω (constSpec k)) {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    ((SimplicialRigidCover.rigidCechType Ω (constSpec k)).obj S).map α.op = pi0.map (diagOp S α) :=
  rfl

omit [IsAlgClosed k] in
lemma diagOp_π (S : SimplicialRigidCover Ω (constSpec k)) {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (j : Fin (m + 1)) :
    diagOp S α ≫ WidePullback.π _ j =
      WidePullback.π _ (α.toOrderHom j) ≫ (S.str α).total := by
  simp [diagOp, Functor.uncurry_obj_map, Arrow.mapCechNerve_app,
    SimplicialRigidCover.arrowsFunctor, SimplicialRigidCover.arrows]
  erw [Category.assoc, Arrow.cechNerve_map, WidePullback.lift_π, WidePullback.lift_π]
  rfl

omit [IsAlgClosed k] in
lemma tupleOf_diagOp (S : SimplicialRigidCover Ω (constSpec k)) {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (w : (S.cover ⦋n⦌).fiberPow n) :
    (S.cover ⦋m⦌).tupleOf (diagOp S α w) = (S.cover ⦋n⦌).tupleOf w ∘ α.toOrderHom := by
  funext j
  change (S.cover ⦋m⦌).idx
      ((WidePullback.π (fun _ => (S.cover ⦋m⦌).totalMap) j) (diagOp S α w)) =
    (S.cover ⦋n⦌).idx ((WidePullback.π (fun _ => (S.cover ⦋n⦌).totalMap) (α.toOrderHom j)) w)
  have h := congrArg (fun (f : _ ⟶ (S.cover ⦋m⦌).total) => (S.cover ⦋m⦌).idx (f w))
    (diagOp_π S α j)
  refine h.trans ?_
  erw [Scheme.Hom.comp_apply, RigidCover.idx_total]
  exact Category.comp_id _

/-- For `k` algebraically closed, the rigid Cech type of the
constant simplicial scheme `Spec k` at any simplicial rigid cover is `EGal`, the Cech nerve of the
set of geometric points `Spec Ω ⟶ Spec k` over the point: its `n`-simplices are the
`(n+1)`-tuples of geometric points. -/
noncomputable def rigidCechType_specField_iso (S : SimplicialRigidCover Ω (constSpec k)) :
    (SimplicialRigidCover.rigidCechType Ω (constSpec k)).obj S ≅
      cechSSet (fun _ : (Spec (.of Ω) ⟶ Spec (.of k)) => PUnit.unit.{u + 1}) :=
  NatIso.ofComponents
    (fun n => Equiv.toIso (((S.cover n.unop).pi0FiberPowEquiv n.unop.len).trans
      (Equiv.subtypeUnivEquiv (fun _ _ _ => rfl)).symm))
    (fun {n m} α => by
      obtain ⟨n⟩ := n
      obtain ⟨m⟩ := m
      induction n using SimplexCategory.rec with | _ n => ?_
      induction m using SimplexCategory.rec with | _ m => ?_
      ext c
      obtain ⟨w, rfl⟩ := _root_.ConnectedComponents.surjective_coe (α := (S.cover ⦋n⦌).fiberPow n) c
      apply Subtype.ext
      change (S.cover ⦋m⦌).pi0FiberPowEquiv m (_root_.ConnectedComponents.mk (diagOp S α.unop w)) =
        (S.cover ⦋n⦌).pi0FiberPowEquiv n (_root_.ConnectedComponents.mk w) ∘ α.unop.toOrderHom
      simp only [RigidCover.pi0FiberPowEquiv, Equiv.coe_fn_mk,
        Continuous.connectedComponentsLift_apply_coe]
      exact tupleOf_diagOp S α.unop w)

end StableAdams.AlgebraicPermutativeCategories
