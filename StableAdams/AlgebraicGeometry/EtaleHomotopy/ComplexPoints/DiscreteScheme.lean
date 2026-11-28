module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Separation.CompletelyRegular
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Morphisms.Etale.ConnectedOverAlgClosed
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Discrete schemes `∐_T Spec k`

For a field `k` and a type `T`, the discrete scheme `∐_{t : T} Spec k`. A map from a nonempty
connected scheme to it lands in a single summand; hence its geometric points are pairs of an
index and a geometric point of `Spec k`, and for `k` algebraically closed every pointed
connected étale neighborhood is an isomorphism onto its summand.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Topology

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories

variable (k : Type u) [Field k] (T : Type u)

/-- The discrete scheme `∐_{t : T} Spec k`. -/
noncomputable abbrev discreteScheme : Scheme.{u} := ∐ fun _ : T => Spec (.of k)

variable {k T}

/-- The summand index of a point of the discrete scheme. -/
noncomputable def summandIdx (z : discreteScheme k T) : T :=
  ((sigmaMk fun _ : T => Spec (.of k)).symm z).1

lemma summandIdx_ι (t : T) (z : Spec (.of k)) :
    summandIdx (Sigma.ι (fun _ : T => Spec (.of k)) t z) = t := by
  rw [summandIdx, ← sigmaMk_mk, Homeomorph.symm_apply_apply]

lemma continuous_summandIdx :
    letI : TopologicalSpace T := ⊥
    Continuous (summandIdx (k := k) (T := T)) := by
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  exact (continuous_sigma fun _ => continuous_const).comp
    (sigmaMk fun _ : T => Spec (.of k)).symm.continuous

lemma mem_range_ι_summandIdx (z : discreteScheme k T) :
    z ∈ Set.range (Sigma.ι (fun _ : T => Spec (.of k)) (summandIdx z)) := by
  refine ⟨((sigmaMk fun _ : T => Spec (.of k)).symm z).2, ?_⟩
  rw [← sigmaMk_mk]
  exact (sigmaMk fun _ : T => Spec (.of k)).apply_symm_apply z

/-- On a preconnected scheme, the summand index of a map to a discrete scheme is constant. -/
lemma summandIdx_eq_of_preconnected {U : Scheme.{u}} [PreconnectedSpace U]
    (g : U ⟶ discreteScheme k T) (a b : U) : summandIdx (g a) = summandIdx (g b) := by
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  exact (PreconnectedSpace.constant inferInstance
    (continuous_summandIdx.comp g.continuous) : _)

/-- A map from a nonempty preconnected scheme to a discrete scheme lands in one summand. -/
lemma range_subset_range_ι {U : Scheme.{u}} [PreconnectedSpace U]
    (g : U ⟶ discreteScheme k T) (a : U) :
    Set.range g ⊆ Set.range (Sigma.ι (fun _ : T => Spec (.of k)) (summandIdx (g a))) := by
  rintro _ ⟨b, rfl⟩
  rw [summandIdx_eq_of_preconnected g a b]
  exact mem_range_ι_summandIdx _

/-- The factorization of a map from a preconnected scheme through the summand of a point. -/
noncomputable def summandLift {U : Scheme.{u}} [PreconnectedSpace U]
    (g : U ⟶ discreteScheme k T) (a : U) : U ⟶ Spec (.of k) :=
  IsOpenImmersion.lift _ g (range_subset_range_ι g a)

@[reassoc (attr := simp)]
lemma summandLift_fac {U : Scheme.{u}} [PreconnectedSpace U]
    (g : U ⟶ discreteScheme k T) (a : U) :
    summandLift g a ≫ Sigma.ι (fun _ : T => Spec (.of k)) (summandIdx (g a)) = g :=
  IsOpenImmersion.lift_fac _ _ _

variable (Ω : Type u) [Field Ω]

/-- The summand index of a geometric point of a discrete scheme. -/
noncomputable def ptIdx (x : Spec (.of Ω) ⟶ discreteScheme k T) : T :=
  summandIdx (x (Classical.arbitrary _))

variable {Ω}

lemma summandIdx_eq_ptIdx (x : Spec (.of Ω) ⟶ discreteScheme k T) (s : Spec (.of Ω)) :
    summandIdx (x s) = ptIdx Ω x :=
  summandIdx_eq_of_preconnected x s _

/-- The `Spec k`-component of a geometric point of a discrete scheme. -/
noncomputable def ptSpec (x : Spec (.of Ω) ⟶ discreteScheme k T) : Spec (.of Ω) ⟶ Spec (.of k) :=
  summandLift x (Classical.arbitrary _)

@[reassoc (attr := simp)]
lemma ptSpec_ι (x : Spec (.of Ω) ⟶ discreteScheme k T) :
    ptSpec x ≫ Sigma.ι (fun _ : T => Spec (.of k)) (ptIdx Ω x) = x :=
  summandLift_fac _ _

lemma ptIdx_comp_ι (e : Spec (.of Ω) ⟶ Spec (.of k)) (t : T) :
    ptIdx Ω (e ≫ Sigma.ι (fun _ : T => Spec (.of k)) t) = t := by
  rw [ptIdx, Scheme.Hom.comp_apply, summandIdx_ι]

lemma ptSpec_comp_ι (e : Spec (.of Ω) ⟶ Spec (.of k)) (t : T) :
    ptSpec (e ≫ Sigma.ι (fun _ : T => Spec (.of k)) t) = e := by
  have h := ptSpec_ι (e ≫ Sigma.ι (fun _ : T => Spec (.of k)) t)
  rw [ptIdx_comp_ι] at h
  exact (cancel_mono (Sigma.ι (fun _ : T => Spec (.of k)) t)).1 h

/-! ### Rigid covers of a discrete scheme -/

namespace DiscreteRigid

variable (A : RigidCover Ω (discreteScheme k T))

lemma summandIdx_nbhd (x : Spec (.of Ω) ⟶ discreteScheme k T) (y : (A.nbhd x).U) :
    summandIdx ((A.nbhd x).p y) = ptIdx Ω x := by
  rw [summandIdx_eq_of_preconnected (A.nbhd x).p y ((A.nbhd x).u (Classical.arbitrary _)),
    ← Scheme.Hom.comp_apply, SepEtaleNbhd.fac, summandIdx_eq_ptIdx]

/-- The neighborhood of `x`, mapped to the summand of `x`. -/
noncomputable def nbhdSpec (x : Spec (.of Ω) ⟶ discreteScheme k T) :
    (A.nbhd x).U ⟶ Spec (.of k) :=
  summandLift (A.nbhd x).p ((A.nbhd x).u (Classical.arbitrary _))

@[reassoc (attr := simp)]
lemma nbhdSpec_ι (x : Spec (.of Ω) ⟶ discreteScheme k T) :
    nbhdSpec A x ≫ Sigma.ι (fun _ : T => Spec (.of k)) (ptIdx Ω x) = (A.nbhd x).p := by
  have h := summandLift_fac (A.nbhd x).p ((A.nbhd x).u (Classical.arbitrary _))
  rw [summandIdx_nbhd] at h
  exact h

instance (x : Spec (.of Ω) ⟶ discreteScheme k T) : Etale (nbhdSpec A x) := by
  have : Etale (nbhdSpec A x ≫ Sigma.ι (fun _ : T => Spec (.of k)) (ptIdx Ω x)) := by
    rw [nbhdSpec_ι]; infer_instance
  exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _
    (Sigma.ι (fun _ : T => Spec (.of k)) (ptIdx Ω x)) inferInstance this

/-- Every pointed connected étale neighborhood of a discrete scheme over an algebraically closed
field is an isomorphism onto the summand of its point. -/
instance [IsAlgClosed k] (x : Spec (.of Ω) ⟶ discreteScheme k T) : IsIso (nbhdSpec A x) :=
  isIso_of_etale_of_connected k _ _

/-- The geometric point indexing the summand of the total space containing a point. -/
noncomputable def idx (t : A.total) : Spec (.of Ω) ⟶ discreteScheme k T :=
  ((sigmaMk fun x => (A.nbhd x).U).symm t).1

lemma idx_ι (x : Spec (.of Ω) ⟶ discreteScheme k T) (y : (A.nbhd x).U) :
    idx A (Sigma.ι (fun x => (A.nbhd x).U) x y) = x := by
  rw [idx, ← sigmaMk_mk, Homeomorph.symm_apply_apply]

lemma eq_ι_idx (t : A.total) :
    ∃ x y, t = Sigma.ι (fun x => (A.nbhd x).U) x y ∧ idx A t = x :=
  ⟨_, _, ((sigmaMk _).apply_symm_apply t).symm.trans (sigmaMk_mk _ _ _), rfl⟩

lemma ptIdx_idx (t : A.total) : ptIdx Ω (idx A t) = summandIdx (A.totalMap t) := by
  obtain ⟨x, y, rfl, hx⟩ := eq_ι_idx A t
  rw [hx, ← Scheme.Hom.comp_apply, RigidCover.ι_totalMap, summandIdx_nbhd]

/-- The `(n+1)`-fold fiber power of the total space over the discrete scheme. -/
noncomputable abbrev fiberPow (n : ℕ) : Scheme.{u} :=
  widePullback (discreteScheme k T) (fun _ : Fin (n + 1) => A.total) fun _ => A.totalMap

/-- Tuples of geometric points lying over a common summand. -/
abbrev Tuples (n : ℕ) :=
  {a : Fin (n + 1) → (Spec (.of Ω) ⟶ discreteScheme k T) // ∀ i j, ptIdx Ω (a i) = ptIdx Ω (a j)}

lemma ptIdx_idx_π {n : ℕ} (w : fiberPow A n) (i : Fin (n + 1)) :
    ptIdx Ω (idx A ((WidePullback.π (fun _ => A.totalMap) i) w)) =
      summandIdx ((WidePullback.base (fun _ : Fin (n + 1) => A.totalMap)) w) := by
  rw [ptIdx_idx, ← Scheme.Hom.comp_apply, WidePullback.π_arrow]

/-- The tuple of summand indices of a point of the fiber power. -/
noncomputable def tupleOf {n : ℕ} (w : fiberPow A n) : Tuples (k := k) (T := T) (Ω := Ω) n :=
  ⟨fun i => idx A ((WidePullback.π (fun _ => A.totalMap) i) w),
    fun i j => by rw [ptIdx_idx_π, ptIdx_idx_π]⟩

variable [IsAlgClosed k]

/-- The section `Spec k ⟶ U_{a_0} ×_D ⋯ ×_D U_{a_n}` of a tuple over a common summand. -/
noncomputable def tupleLift {n : ℕ} (a : Tuples (k := k) (T := T) (Ω := Ω) n) :
    Spec (.of k) ⟶ fiberPow A n :=
  WidePullback.lift (Sigma.ι (fun _ : T => Spec (.of k)) (ptIdx Ω (a.1 0)))
    (fun i => inv (nbhdSpec A (a.1 i)) ≫ Sigma.ι (fun x => (A.nbhd x).U) (a.1 i))
    (fun i => by
      rw [Category.assoc, RigidCover.ι_totalMap, ← nbhdSpec_ι, IsIso.inv_hom_id_assoc, a.2 i 0])

/-- The point of the fiber power attached to a tuple. -/
noncomputable def ptOf {n : ℕ} (a : Tuples (k := k) (T := T) (Ω := Ω) n) : fiberPow A n :=
  tupleLift A a (Classical.arbitrary _)

lemma tupleOf_ptOf {n : ℕ} (a : Tuples (k := k) (T := T) (Ω := Ω) n) :
    tupleOf A (ptOf A a) = a := by
  apply Subtype.ext
  funext i
  change idx A ((WidePullback.π (fun _ => A.totalMap) i) (tupleLift A a _)) = a.1 i
  rw [← Scheme.Hom.comp_apply, tupleLift, WidePullback.lift_π, Scheme.Hom.comp_apply, idx_ι]

lemma eq_ptOf_tupleOf {n : ℕ} (w : fiberPow A n) : w = ptOf A (tupleOf A w) := by
  set ψ := (fiberPow A n).fromSpecResidueField w
  set a := tupleOf A w
  set β := WidePullback.base (fun _ : Fin (n + 1) => A.totalMap)
  obtain ⟨s₀⟩ : Nonempty (Spec ((fiberPow A n).residueField w)) := inferInstance
  have hs₀ : summandIdx ((ψ ≫ β) s₀) = ptIdx Ω (a.1 0) := by
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, ← ptIdx_idx_π A w 0]
    rfl
  let ψ' : Spec ((fiberPow A n).residueField w) ⟶ Spec (.of k) := summandLift (ψ ≫ β) s₀
  have hψ' : ψ' ≫ Sigma.ι (fun _ : T => Spec (.of k)) (ptIdx Ω (a.1 0)) = ψ ≫ β := by
    have h := summandLift_fac (ψ ≫ β) s₀
    rw [hs₀] at h
    exact h
  have hrange : ∀ i, Set.range (ψ ≫ WidePullback.π _ i) ⊆
      Set.range (Sigma.ι (fun x => (A.nbhd x).U) (a.1 i)) := by
    rintro i _ ⟨s, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    obtain ⟨x, y, hy, hx⟩ := eq_ι_idx A (WidePullback.π (fun _ => A.totalMap) i w)
    change _ ∈ Set.range (Sigma.ι (fun x => (A.nbhd x).U) (idx A _))
    rw [hx]
    exact ⟨y, hy.symm⟩
  have hψ : ψ = ψ' ≫ tupleLift A a := by
    apply WidePullback.hom_ext
    · intro i
      have hfac := IsOpenImmersion.lift_fac _ _ (hrange i)
      set b := IsOpenImmersion.lift (Sigma.ι (fun x => (A.nbhd x).U) (a.1 i)) _ (hrange i)
      have hb : b = ψ' ≫ inv (nbhdSpec A (a.1 i)) := by
        rw [IsIso.eq_comp_inv, ← cancel_mono (Sigma.ι (fun _ : T => Spec (.of k))
          (ptIdx Ω (a.1 i))), Category.assoc, nbhdSpec_ι, ← RigidCover.ι_totalMap,
          ← Category.assoc, hfac, Category.assoc, WidePullback.π_arrow, a.2 i 0, hψ']
      rw [Category.assoc, tupleLift, WidePullback.lift_π, ← hfac, hb, Category.assoc]
    · rw [Category.assoc, tupleLift, WidePullback.lift_base, hψ']
  have := congrArg (fun f => f s₀) hψ
  simp only [ψ, Scheme.fromSpecResidueField_apply] at this
  rw [this, Scheme.Hom.comp_apply, ptOf]
  congr 1
  exact Subsingleton.elim _ _

/-- `π₀` of the `(n+1)`-fold fiber power over a discrete scheme is the set of `(n+1)`-tuples of
geometric points lying over a common summand. -/
noncomputable def pi0FiberPowEquiv (n : ℕ) :
    _root_.ConnectedComponents (fiberPow A n) ≃ Tuples (k := k) (T := T) (Ω := Ω) n :=
  letI : TopologicalSpace (Spec (.of Ω) ⟶ discreteScheme k T) := ⊥
  haveI : DiscreteTopology (Spec (.of Ω) ⟶ discreteScheme k T) := ⟨rfl⟩
  have hc : Continuous (tupleOf A (n := n)) := by
    have h1 : Continuous (idx A) :=
      (continuous_sigma fun _ => continuous_const).comp
        (sigmaMk fun x => (A.nbhd x).U).symm.continuous
    have h2 : Continuous fun w : fiberPow A n =>
        fun i => idx A ((WidePullback.π (fun _ => A.totalMap) i) w) :=
      continuous_pi fun i => h1.comp (WidePullback.π (fun _ => A.totalMap) i).continuous
    exact h2.subtype_mk _
  { toFun := hc.connectedComponentsLift
    invFun := fun t => _root_.ConnectedComponents.mk (ptOf A t)
    left_inv := fun c => by
      obtain ⟨w, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
      rw [hc.connectedComponentsLift_apply_coe]
      change _root_.ConnectedComponents.mk (ptOf A (tupleOf A w)) = _
      rw [← eq_ptOf_tupleOf]
    right_inv := fun t => by
      change hc.connectedComponentsLift (ptOf A t : _root_.ConnectedComponents _) = t
      rw [hc.connectedComponentsLift_apply_coe, tupleOf_ptOf] }

@[simp]
lemma pi0FiberPowEquiv_mk {n : ℕ} (w : fiberPow A n) :
    pi0FiberPowEquiv A n (_root_.ConnectedComponents.mk w) = tupleOf A w :=
  rfl

end DiscreteRigid

end StableAdams.EtaleHomotopyType
