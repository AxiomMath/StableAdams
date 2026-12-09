module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Components of the geometric realization

For a simplicial set `K`, the path components of `|K|` are the simplicial components `π₀ K`
(`piZeroRealizationEquiv`), naturally in `K`, and compatibly with vertices. Consequently a weak
equivalence of simplicial sets is a bijection on `π₀`. We also identify the components of a
degreewise power: `π₀ (Xⁿ) ≃ (π₀ X)ⁿ` (`piZeroPowEquiv`).
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace RealizationPiZero

variable {K : SSet.{u}}

/-- The point of `|K|` given by a vertex. -/
noncomputable def vertex (x : K _⦋0⦌) : |K| :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app K).app _ x)

/-- The realization of an `n`-simplex, as a map from the topological `n`-simplex. -/
noncomputable def simplex {n : ℕ} (s : K _⦋n⦌) : C(stdSimplex ℝ (Fin (n + 1)), |K|) :=
  TopCat.toSSetObjEquivSet _ _ ((sSetTopAdj.unit.app K).app _ s)

lemma vertex_map {n : ℕ} (s : K _⦋n⦌) (f : ⦋0⦌ ⟶ ⦋n⦌) :
    vertex (K.map f.op s) = simplex s (stdSimplex.map f default) := by
  have h := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app K).naturality f.op) s
  simp only [ConcreteCategory.comp_apply] at h
  unfold vertex simplex
  erw [h]
  rw [TopCat.toSSetObj₀Equiv_apply_set]
  exact TopCat.toSSetObjEquivSet_naturality_apply f _ _

lemma mk_map_const (m : SimplexCategory) (s : K.obj (op m)) (i : Fin (m.len + 1)) :
    SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ m i).op s) =
      SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ m 0).op s) := by
  obtain ⟨n⟩ := m
  symm
  refine SSet.π₀.sound (SSet.Edge.mk
    (K.map (SimplexCategory.mkOfLe (n := n) 0 i (Fin.zero_le _)).op s) ?_ ?_)
  · change K.map (SimplexCategory.δ 1).op (K.map _ s) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 3
    rw [SimplexCategory.eq_const_of_zero (_ ≫ _)]
    rfl
  · change K.map (SimplexCategory.δ 0).op (K.map _ s) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 3
    rw [SimplexCategory.eq_const_of_zero (_ ≫ _)]
    rfl

variable (K) in
/-- The map from a simplicial set to the constant simplicial set on its components, sending a
simplex to the component of its `0`-th vertex. -/
def toConstπ₀ : K ⟶ (Functor.const _).obj K.π₀ where
  app n := TypeCat.ofHom fun s =>
    SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op s)
  naturality n m θ := by
    ext s
    change SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op (K.map θ s)) =
      SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op s)
    rw [← Functor.map_comp_apply, show θ ≫ (SimplexCategory.const ⦋0⦌ m.unop 0).op =
      (SimplexCategory.const ⦋0⦌ m.unop 0 ≫ θ.unop).op from rfl, SimplexCategory.const_comp]
    exact mk_map_const _ _ _

variable (K) in
/-- The continuous map from the realization to the (discrete) set of components. -/
noncomputable def toπ₀ : |K| ⟶ TopCat.discrete.obj K.π₀ :=
  (sSetTopAdj.homEquiv _ _).symm
    (toConstπ₀ K ≫ (TopCat.toSSetIsoConst (TopCat.discrete.obj K.π₀)).inv)

lemma toπ₀_vertex (x : K _⦋0⦌) : toπ₀ K (vertex x) = SSet.π₀.mk x := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((sSetTopAdj.homEquiv _ _).apply_symm_apply
      (toConstπ₀ K ≫ (TopCat.toSSetIsoConst (TopCat.discrete.obj K.π₀)).inv))
    (op ⦋0⦌)) x
  rw [Adjunction.homEquiv_unit] at h
  have h2 := congrArg TopCat.toSSetObj₀Equiv h
  have h3 : K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
    rw [← SimplexCategory.eq_const_to_zero (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  exact h2.trans (congrArg SSet.π₀.mk h3)

lemma toπ₀_eq_of_joined {p q : |K|} (h : Joined p q) : toπ₀ K p = toπ₀ K q := by
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := fun t => toπ₀ K (h.somePath t))
    ((toπ₀ K).hom.continuous.comp h.somePath.continuous) (x := 0) (y := 1)
  simpa using this

/-- Every point of the realization is joined by a path to the realization of a vertex. -/
lemma exists_joined_vertex (p : |K|) : ∃ x : K _⦋0⦌, Joined p (vertex x) := by
  let Y : TopCat.{u} := TopCat.trivial.obj (ULift.{u} Prop)
  let f : |K| ⟶ Y := @TopCat.ofHom _ _ _ ⊤ (@ContinuousMap.mk _ _ _ ⊤
    (fun p => ⟨∃ x, Joined p (vertex x)⟩) continuous_top)
  let g : |K| ⟶ Y := @TopCat.ofHom _ _ _ ⊤
    (@ContinuousMap.mk _ _ _ ⊤ (fun _ => ⟨True⟩) continuous_top)
  have hfg : f = g := by
    apply (sSetTopAdj.homEquiv _ _).injective
    ext n s
    induction n using Opposite.rec with | op n => ?_
    obtain ⟨k⟩ := n
    apply (TopCat.toSSetObjEquivSet _ _).injective
    ext z
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    change ULift.up (∃ x, Joined (simplex s z) (vertex x)) = ULift.up True
    refine congrArg ULift.up (propext ⟨fun _ => trivial, fun _ => ⟨K.map
      (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op s, ?_⟩⟩)
    rw [vertex_map]
    exact (PathConnectedSpace.joined _ _).map (simplex s).continuous
  have := congrArg (fun h : |K| ⟶ Y => (h p).down) hfg
  have h : (∃ x, Joined p (vertex x)) = True := this
  exact h ▸ trivial

variable (K) in
/-- The map on components induced by the vertex inclusion `K₀ → |K|`. -/
noncomputable def ofπ₀ (a : K.π₀) : ZerothHomotopy |K| :=
  TopCat.zerothHomotopyEquiv.symm (SSet.mapπ₀ (sSetTopAdj.unit.app K) a)

@[simp] lemma ofπ₀_mk (x : K _⦋0⦌) :
    ofπ₀ K (SSet.π₀.mk x) = ZerothHomotopy.mk (vertex x) :=
  rfl

lemma vertex_naturality {L : SSet.{u}} (f : K ⟶ L) (x : K _⦋0⦌) :
    vertex (f.app _ x) = SSet.toTop.map f (vertex x) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sSetTopAdj.unit.naturality f)
    (op ⦋0⦌)) x
  unfold vertex
  erw [h]
  rfl

end RealizationPiZero

open RealizationPiZero

/-- Path components of the geometric realization are the simplicial components. -/
noncomputable def piZeroRealizationEquiv (K : SSet.{u}) : ZerothHomotopy |K| ≃ K.π₀ where
  toFun := ZerothHomotopy.lift (toπ₀ K) fun _ _ γ => toπ₀_eq_of_joined ⟨γ⟩
  invFun := ofπ₀ K
  left_inv a := by
    induction a with | mk p => ?_
    obtain ⟨x, hx⟩ := exists_joined_vertex p
    change ofπ₀ K (toπ₀ K p) = _
    rw [toπ₀_eq_of_joined hx, toπ₀_vertex, ofπ₀_mk]
    exact (ZerothHomotopy.sound hx.somePath).symm
  right_inv a := by
    induction a with | mk x => ?_
    exact toπ₀_vertex x

@[simp] lemma piZeroRealizationEquiv_symm_mk {K : SSet.{u}} (x : K _⦋0⦌) :
    (piZeroRealizationEquiv K).symm (SSet.π₀.mk x) = ZerothHomotopy.mk (vertex x) := rfl

lemma piZeroRealizationEquiv_symm_naturality {K L : SSet.{u}} (f : K ⟶ L) (a : K.π₀) :
    (piZeroRealizationEquiv L).symm (SSet.mapπ₀ f a) =
      zerothMap (SSet.toTop.map f).hom ((piZeroRealizationEquiv K).symm a) := by
  induction a with | mk x => ?_
  rw [SSet.mapπ₀_mk, piZeroRealizationEquiv_symm_mk, piZeroRealizationEquiv_symm_mk,
    zerothMap_mk, vertex_naturality]

lemma piZeroRealizationEquiv_naturality {K L : SSet.{u}} (f : K ⟶ L)
    (a : ZerothHomotopy |K|) :
    piZeroRealizationEquiv L (zerothMap (SSet.toTop.map f).hom a) =
      SSet.mapπ₀ f (piZeroRealizationEquiv K a) := by
  obtain ⟨b, rfl⟩ := (piZeroRealizationEquiv K).symm.surjective a
  rw [← piZeroRealizationEquiv_symm_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma mapπ₀_eq_comp {K L : SSet.{u}} (f : K ⟶ L) :
    SSet.mapπ₀ f = piZeroRealizationEquiv L ∘ zerothMap (SSet.toTop.map f).hom ∘
      (piZeroRealizationEquiv K).symm := by
  funext b
  simp only [Function.comp_apply, piZeroRealizationEquiv_naturality, Equiv.apply_symm_apply]

/-- A weak equivalence of simplicial sets is a bijection on components. -/
theorem SSetW.IsWeakEquivalence.bijective_mapπ₀ {K L : SSet.{u}} {f : K ⟶ L}
    (hf : SSetW.IsWeakEquivalence f) : Function.Bijective (SSet.mapπ₀ f) := by
  rw [mapπ₀_eq_comp]
  exact (piZeroRealizationEquiv L).bijective.comp (hf.1.comp
    (piZeroRealizationEquiv K).symm.bijective)


/-! ### Components of degreewise powers -/

namespace PiZeroPow

variable {X : SSet.{u}} {n : ℕ}

variable (X n) in
/-- The `i`-th projection `Xⁿ → X`. -/
def powProj (i : Fin n) : SSetPow X n ⟶ X where
  app K := TypeCat.ofHom fun x => x i

lemma mk_update_eq (x : Fin n → X _⦋0⦌) (i : Fin n) {a b : X _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    SSet.π₀.mk (X := SSetPow X n) (Function.update x i a) =
      SSet.π₀.mk (Function.update x i b) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    refine SSet.π₀.sound (SSet.Edge.mk (X := SSetPow X n)
      (Function.update (fun j => X.σ 0 (x j)) i e.edge) ?_ ?_)
    · funext j
      change X.δ 1 (Function.update (fun j => X.σ 0 (x j)) i e.edge j) = Function.update x i a j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (SSet.Edge.id (x j)).src_eq
    · funext j
      change X.δ 0 (Function.update (fun j => X.σ 0 (x j)) i e.edge j) = Function.update x i b j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (SSet.Edge.id (x j)).tgt_eq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Two tuples of vertices with componentwise equal components lie in the same component. -/
lemma mk_eq_of_forall (x y : Fin n → X _⦋0⦌)
    (h : ∀ i, SSet.π₀.mk (x i) = SSet.π₀.mk (y i)) :
    SSet.π₀.mk (X := SSetPow X n) x = SSet.π₀.mk y := by
  have key : ∀ k ≤ n, SSet.π₀.mk (X := SSetPow X n) x =
      SSet.π₀.mk (X := SSetPow X n) (fun j : Fin n => if (j : ℕ) < k then y j else x j) := by
    intro k hk
    induction k with
    | zero => exact congrArg _ (funext fun j => by simp)
    | succ k ih =>
      rw [ih (by omega)]
      have e1 : (fun j : Fin n => if (j : ℕ) < k then y j else x j) =
          Function.update (fun j : Fin n => if (j : ℕ) < k then y j else x j) ⟨k, hk⟩
            (x ⟨k, hk⟩) := by
        funext j
        rcases eq_or_ne j ⟨k, hk⟩ with rfl | hj
        · simp
        · rw [Function.update_of_ne hj]
      have e2 : (fun j : Fin n => if (j : ℕ) < k + 1 then y j else x j) =
          Function.update (fun j : Fin n => if (j : ℕ) < k then y j else x j) ⟨k, hk⟩
            (y ⟨k, hk⟩) := by
        funext j
        rcases eq_or_ne j ⟨k, hk⟩ with rfl | hj
        · simp
        · rw [Function.update_of_ne hj]
          have : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          by_cases hjk : (j : ℕ) < k
          · simp [hjk, show (j : ℕ) < k + 1 by omega]
          · simp [hjk, show ¬ (j : ℕ) < k + 1 by omega]
      rw [e1, e2]
      exact mk_update_eq _ _ (h _)
  rw [key n le_rfl]
  exact congrArg _ (funext fun j => by simp)

end PiZeroPow

open PiZeroPow

/-- Components of a degreewise power are tuples of components. -/
noncomputable def piZeroPowEquiv (X : SSet.{u}) (n : ℕ) :
    (SSetPow X n).π₀ ≃ (Fin n → X.π₀) where
  toFun a i := SSet.mapπ₀ (powProj X n i) a
  invFun c := SSet.π₀.mk (X := SSetPow X n) fun i => (SSet.π₀.mk_surjective (c i)).choose
  left_inv a := by
    induction a with | mk x => ?_
    exact mk_eq_of_forall _ _ fun i => (SSet.π₀.mk_surjective _).choose_spec
  right_inv c := funext fun i => (SSet.π₀.mk_surjective (c i)).choose_spec

lemma piZeroPowEquiv_apply (X : SSet.{u}) (n : ℕ) (a : (SSetPow X n).π₀) (i : Fin n) :
    piZeroPowEquiv X n a i = SSet.mapπ₀ (powProj X n i) a := rfl

@[simp] lemma piZeroPowEquiv_mk (X : SSet.{u}) (n : ℕ) (x : (SSetPow X n) _⦋0⦌) :
    piZeroPowEquiv X n (SSet.π₀.mk x) = fun i => SSet.π₀.mk (x i) := rfl

end StableAdams.GammaSpaceHomotopyTheory
