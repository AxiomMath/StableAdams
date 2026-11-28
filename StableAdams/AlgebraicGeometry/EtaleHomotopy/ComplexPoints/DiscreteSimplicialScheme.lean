module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.DiscreteScheme
public import StableAdams.AlgebraicTopology.SimplicialSet.TrivialFibration.CechNerve
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid Čech type of a discrete simplicial scheme

For a simplicial set `X` and an algebraically closed field `k`, the discrete simplicial scheme
`X_k : n ↦ ∐_{X_n} Spec k`. At every simplicial rigid cover its rigid Čech type is naturally
isomorphic to `EGal ⊗ X`, where `EGal` is the Čech nerve of the set of geometric points of
`Spec k` over the point: an `n`-simplex is an `(n+1)`-tuple of geometric points of `Spec k`
together with an `n`-simplex of `X`.

This is the uncompleted identification `(X(ℂ)_ℂ)_ret ≅ EGal(ℂ) × X(ℂ)` used in the proof of
the natural comparison from complex points to the étale type.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories

variable (k : Type u) [Field k]

/-- The functor `T ↦ ∐_T Spec k`. -/
noncomputable abbrev discreteFunctor : Type u ⥤ Scheme.{u} where
  obj T := discreteScheme k T
  map f := Sigma.desc fun t => Sigma.ι (fun _ => Spec (.of k)) (f t)
  map_id T := Sigma.hom_ext _ _ fun t => by simp
  map_comp f g := Sigma.hom_ext _ _ fun t => by simp

variable {k}

@[reassoc (attr := simp)]
lemma ι_discreteFunctor_map {T T' : Type u} (f : T ⟶ T') (t : T) :
    Sigma.ι (fun _ : T => Spec (.of k)) t ≫ (discreteFunctor k).map f =
      Sigma.ι (fun _ : T' => Spec (.of k)) (f t) :=
  Sigma.ι_desc _ _

variable {Ω : Type u} [Field Ω]

lemma comp_discreteFunctor_map {T T' : Type u} (f : T ⟶ T')
    (x : Spec (.of Ω) ⟶ discreteScheme k T) :
    x ≫ (discreteFunctor k).map f =
      ptSpec x ≫ Sigma.ι (fun _ : T' => Spec (.of k)) (f (ptIdx Ω x)) := by
  conv_lhs => rw [← ptSpec_ι x]
  erw [Category.assoc, ι_discreteFunctor_map]

lemma ptIdx_comp_discreteFunctor_map {T T' : Type u} (f : T ⟶ T')
    (x : Spec (.of Ω) ⟶ discreteScheme k T) :
    ptIdx Ω (x ≫ (discreteFunctor k).map f) = f (ptIdx Ω x) := by
  rw [comp_discreteFunctor_map, ptIdx_comp_ι]

lemma ptSpec_comp_discreteFunctor_map {T T' : Type u} (f : T ⟶ T')
    (x : Spec (.of Ω) ⟶ discreteScheme k T) :
    ptSpec (x ≫ (discreteFunctor k).map f) = ptSpec x := by
  rw [comp_discreteFunctor_map, ptSpec_comp_ι]

variable (k) in
/-- The discrete simplicial scheme `n ↦ ∐_{X_n} Spec k` of a simplicial set. -/
noncomputable abbrev discreteSimplicial (X : SSet.{u}) : SimplicialObject Scheme.{u} :=
  X ⋙ discreteFunctor k

/-- The diagonal simplicial operator on fiber powers, for an arbitrary simplicial scheme.
(`StableAdams.AlgebraicPermutativeCategories.diagOp` is the case of a constant simplicial scheme.) -/
noncomputable abbrev diagOpGen {X : SimplicialObject Scheme.{u}} (S : SimplicialRigidCover Ω X)
    {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :=
  (Functor.uncurry.obj (((Functor.whiskeringRight SimplexCategoryᵒᵖ (Arrow Scheme.{u})
    (SimplicialObject Scheme.{u})).obj SimplicialObject.cechNerve).obj
      (SimplicialRigidCover.arrowsFunctor.obj S))).map
    ((α.op, α.op) : (op ⦋n⦌, op ⦋n⦌) ⟶ (op ⦋m⦌, op ⦋m⦌))

lemma rigidCechType_map_eq_gen {X : SimplicialObject Scheme.{u}} (S : SimplicialRigidCover Ω X)
    {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    ((SimplicialRigidCover.rigidCechType Ω X).obj S).map α.op = pi0.map (diagOpGen S α) :=
  rfl

/-- Same statement and proof as `StableAdams.AlgebraicPermutativeCategories.diagOp_π`, for an arbitrary
simplicial scheme. -/
lemma diagOpGen_π {X : SimplicialObject Scheme.{u}} (S : SimplicialRigidCover Ω X) {m n : ℕ}
    (α : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1)) :
    diagOpGen S α ≫ WidePullback.π _ j =
      WidePullback.π _ (α.toOrderHom j) ≫ (S.str α).total := by
  simp [diagOpGen, Functor.uncurry_obj_map, Arrow.mapCechNerve_app,
    SimplicialRigidCover.arrowsFunctor, SimplicialRigidCover.arrows]
  erw [Category.assoc, Arrow.cechNerve_map, WidePullback.lift_π, WidePullback.lift_π]
  rfl

lemma DiscreteRigid.idx_total {T T' : Type u} {A : RigidCover Ω (discreteScheme k T)}
    {B : RigidCover Ω (discreteScheme k T')} {f : discreteScheme k T ⟶ discreteScheme k T'}
    (φ : RigidCover.HomOver f A B) (t : A.total) :
    DiscreteRigid.idx B (φ.total t) = DiscreteRigid.idx A t ≫ f := by
  obtain ⟨x, y, rfl, -⟩ := DiscreteRigid.eq_ι_idx A t
  rw [← Scheme.Hom.comp_apply, RigidCover.ι_HomOver_total, Scheme.Hom.comp_apply,
    DiscreteRigid.idx_ι, DiscreteRigid.idx_ι]

variable (k Ω) in
/-- The simplicial set of tuples of geometric points over a common summand: `n`-simplices are
`(n+1)`-tuples of geometric points of `∐_{X_n} Spec k` lying over one summand. -/
noncomputable def tupleSSet (X : SSet.{u}) : SSet.{u} where
  obj n := DiscreteRigid.Tuples (k := k) (T := X.obj n) (Ω := Ω) n.unop.len
  map α := TypeCat.ofHom fun a => ⟨fun j => a.1 (α.unop.toOrderHom j) ≫
      (discreteFunctor k).map (X.map α), fun i j => by
        rw [ptIdx_comp_discreteFunctor_map, ptIdx_comp_discreteFunctor_map, a.2]⟩
  map_id n := by
    ext a j
    change a.1 j ≫ (discreteFunctor k).map (X.map (𝟙 n)) = a.1 j
    rw [X.map_id, (discreteFunctor k).map_id, Category.comp_id]
  map_comp α β := by
    ext a j
    change a.1 (α.unop.toOrderHom (β.unop.toOrderHom j)) ≫
        (discreteFunctor k).map (X.map (α ≫ β)) =
      (a.1 (α.unop.toOrderHom (β.unop.toOrderHom j)) ≫ (discreteFunctor k).map (X.map α)) ≫
        (discreteFunctor k).map (X.map β)
    rw [X.map_comp, (discreteFunctor k).map_comp, Category.assoc]

variable [IsAlgClosed k]

/-- **The rigid Čech type of a discrete simplicial scheme is the tuple simplicial set**, at every
simplicial rigid cover. -/
noncomputable def rigidCechType_discrete_iso_tupleSSet (X : SSet.{u})
    (S : SimplicialRigidCover Ω (discreteSimplicial k X)) :
    (SimplicialRigidCover.rigidCechType Ω (discreteSimplicial k X)).obj S ≅ tupleSSet k Ω X :=
  NatIso.ofComponents
    (fun n => Equiv.toIso (DiscreteRigid.pi0FiberPowEquiv (S.cover n.unop) n.unop.len))
    (fun {n m} α => by
      obtain ⟨n⟩ := n
      obtain ⟨m⟩ := m
      induction n using SimplexCategory.rec with | _ n => ?_
      induction m using SimplexCategory.rec with | _ m => ?_
      ext c
      obtain ⟨w, rfl⟩ := _root_.ConnectedComponents.surjective_coe
        (α := DiscreteRigid.fiberPow (S.cover ⦋n⦌) n) c
      apply Subtype.ext
      funext j
      change DiscreteRigid.idx (S.cover ⦋m⦌)
          ((WidePullback.π (fun _ => (S.cover ⦋m⦌).totalMap) j) (diagOpGen S α.unop w)) =
        DiscreteRigid.idx (S.cover ⦋n⦌)
          ((WidePullback.π (fun _ => (S.cover ⦋n⦌).totalMap) (α.unop.toOrderHom j)) w) ≫
            (discreteFunctor k).map (X.map α)
      have h := congrArg (fun (f : _ ⟶ (S.cover ⦋m⦌).total) => DiscreteRigid.idx _ (f w))
        (diagOpGen_π S α.unop j)
      refine h.trans ?_
      erw [Scheme.Hom.comp_apply, DiscreteRigid.idx_total]
      rfl)

variable (k Ω) in
/-- `EGal`: the Čech nerve of the set of geometric points of `Spec k` over the point. Its
`n`-simplices are `(n+1)`-tuples of geometric points `Spec Ω ⟶ Spec k`. -/
noncomputable abbrev egal : SSet.{u} :=
  cechSSet (fun _ : (Spec (.of Ω) ⟶ Spec (.of k)) => PUnit.unit.{u + 1})

omit [IsAlgClosed k] in
/-- Tuples over a common summand of `∐_{X_n} Spec k` are pairs of a tuple of geometric points of
`Spec k` and an `n`-simplex of `X`. -/
noncomputable def tupleSSetIso (X : SSet.{u}) : tupleSSet k Ω X ≅ egal k Ω ⊗ X :=
  NatIso.ofComponents
    (fun n => Equiv.toIso
      { toFun := fun a => (⟨fun j => ptSpec (a.1 j), fun _ _ => rfl⟩, ptIdx Ω (a.1 0))
        invFun := fun p => ⟨fun j => p.1.1 j ≫ Sigma.ι (fun _ : X.obj n => Spec (.of k)) p.2,
          fun i j => by rw [ptIdx_comp_ι, ptIdx_comp_ι]⟩
        left_inv := fun a => Subtype.ext (funext fun j => by
          change ptSpec (a.1 j) ≫ Sigma.ι (fun _ : X.obj n => Spec (.of k)) (ptIdx Ω (a.1 0)) = _
          rw [a.2 0 j]
          exact ptSpec_ι _)
        right_inv := fun p => Prod.ext (Subtype.ext (funext fun j => ptSpec_comp_ι _ _))
          (ptIdx_comp_ι _ _) })
    (fun {n m} α => by
      ext a
      refine Prod.ext ?_ ?_
      · apply Subtype.ext
        funext j
        exact ptSpec_comp_discreteFunctor_map _ _
      · change ptIdx Ω (a.1 (α.unop.toOrderHom 0) ≫ (discreteFunctor k).map (X.map α)) =
          X.map α (ptIdx Ω (a.1 0))
        rw [ptIdx_comp_discreteFunctor_map, a.2])

/-- **`(X_k)_ret ≅ EGal ⊗ X`.** At every simplicial rigid cover, the rigid Čech type of the
discrete simplicial scheme `n ↦ ∐_{X_n} Spec k` is isomorphic to `EGal ⊗ X`. -/
noncomputable def rigidCechType_discrete_iso (X : SSet.{u})
    (S : SimplicialRigidCover Ω (discreteSimplicial k X)) :
    (SimplicialRigidCover.rigidCechType Ω (discreteSimplicial k X)).obj S ≅ egal k Ω ⊗ X :=
  rigidCechType_discrete_iso_tupleSSet X S ≪≫ tupleSSetIso X

/-! ### Rigid covers of discrete schemes form a contractible indexing category -/

/-- Any two rigid covers of a discrete scheme admit a (unique) map. -/
noncomputable def DiscreteRigid.homOf {T : Type u} (A B : RigidCover Ω (discreteScheme k T)) :
    A ⟶ B :=
  ⟨fun x => DiscreteRigid.nbhdSpec A x ≫ inv (DiscreteRigid.nbhdSpec B x),
    fun x => by
      rw [← DiscreteRigid.nbhdSpec_ι B x, Category.assoc, IsIso.inv_hom_id_assoc,
        DiscreteRigid.nbhdSpec_ι],
    fun x => by
      rw [← Category.assoc, IsIso.comp_inv_eq, ← cancel_mono
        (Sigma.ι (fun _ : T => Spec (.of k)) (ptIdx Ω x)), Category.assoc,
        DiscreteRigid.nbhdSpec_ι, Category.assoc, DiscreteRigid.nbhdSpec_ι, SepEtaleNbhd.fac,
        SepEtaleNbhd.fac]⟩

omit [IsAlgClosed k] in
/-- The canonical rigid cover of a discrete scheme: each geometric point has its summand as
neighborhood. -/
noncomputable def DiscreteRigid.canonical (T : Type u) : RigidCover Ω (discreteScheme k T) where
  nbhd x :=
    { U := Spec (.of k)
      p := Sigma.ι (fun _ : T => Spec (.of k)) (ptIdx Ω x)
      etale := inferInstance
      separated := inferInstance
      connected := inferInstance
      u := ptSpec x
      fac := ptSpec_ι x }

omit [IsAlgClosed k] in
/-- The canonical simplicial rigid cover of a discrete simplicial scheme. -/
noncomputable def DiscreteRigid.canonicalSimplicial (X : SSet.{u}) :
    SimplicialRigidCover Ω (discreteSimplicial k X) where
  cover n := DiscreteRigid.canonical (X.obj (op n))
  str {m n} α :=
    { a x := 𝟙 _
      w x := by
        change 𝟙 _ ≫ Sigma.ι (fun _ : X.obj (op m) => Spec (.of k))
            (ptIdx Ω (x ≫ (discreteFunctor k).map (X.map α.op))) =
          Sigma.ι (fun _ : X.obj (op n) => Spec (.of k)) (ptIdx Ω x) ≫
            (discreteFunctor k).map (X.map α.op)
        rw [Category.id_comp, ι_discreteFunctor_map, ptIdx_comp_discreteFunctor_map]
      pt x := by
        change ptSpec x ≫ 𝟙 _ = ptSpec (x ≫ (discreteFunctor k).map (X.map α.op))
        rw [Category.comp_id, ptSpec_comp_discreteFunctor_map] }

end StableAdams.EtaleHomotopyType
