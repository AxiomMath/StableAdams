module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.Rows
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Shapiro's lemma for a transitive action with simplex lifting

Let `G` act continuously on `X` (on the right), `x₀ ∈ X` with stabilizer `K`, and suppose every
singular simplex `τ : Δ^q → X` lifts through the orbit map, `τ(t) = x₀ · γ(t)` for a continuous
`γ : Δ^q → G`.  Then the map `B_sing K ⟶ B(G, X)` induced by the inclusion of `K` at the object `x₀`
is a rational homology isomorphism (`quasiIso_stabIncl`).

The proof is by rows: the `q`-th row is the bar construction of the discrete group `C(Δ^q, G)`
acting on `C(Δ^q, X)`, which acts transitively (lifting) with stabilizer `C(Δ^q, K)` of the
constant simplex at `x₀`; there the map is a homotopy equivalence by the discrete Shapiro lemma.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory

open Bar

/-! ### Functoriality of the bar construction -/

section Functoriality

variable {M M' Γ Γ' : Type} [Group Γ] [Group Γ'] (ρ : RightAction M Γ) (ρ' : RightAction M' Γ')
  (f : M → M') (φ : Γ →* Γ') (hf : ∀ m γ, f (ρ.act m γ) = ρ'.act (f m) (φ γ))

theorem H_map {n : ℕ} (g : Fin n → Γ) (j : Fin (n + 1)) : Bar.H (fun i => φ (g i)) j = φ (Bar.H g j) := by
  induction j using Fin.induction with
  | zero => rw [pprod_one', pprod_one', map_one]
  | succ i ih => rw [H_succ, H_succ, ih, map_mul]

/-- The map of bar constructions induced by an equivariant map. -/
def barSetMapOf : barSet ρ ⟶ barSet ρ' where
  app p := ↾fun q => (f q.1, fun i => φ (q.2 i))
  naturality p p' θ := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    change (f (barMap ρ θ.unop q).1, fun i => φ ((barMap ρ θ.unop q).2 i)) =
      barMap ρ' θ.unop (f q.1, fun i => φ (q.2 i))
    refine Prod.ext ?_ (funext fun i => ?_)
    · change f (ρ.act q.1 (Bar.H q.2 _)) = ρ'.act (f q.1) (Bar.H (fun i => φ (q.2 i)) _)
      rw [hf, H_map]
    · change φ ((Bar.H q.2 _)⁻¹ * Bar.H q.2 _) =
        (Bar.H (fun i => φ (q.2 i)) _)⁻¹ * Bar.H (fun i => φ (q.2 i)) _
      rw [H_map, H_map, map_mul, map_inv]

end Functoriality

/-! ### Homology isomorphisms -/

section HomologyIso

variable {A B C : SSet.{0}}

theorem isIso_homologyMap_iso (e : A ≅ B) (n : ℕ) : IsIso (SSet.homologyMap e.hom ratCoeff n) :=
  ⟨SSet.homologyMap e.inv ratCoeff n, by rw [← SSet.homologyMap_comp, e.hom_inv_id,
    SSet.homologyMap_id], by rw [← SSet.homologyMap_comp, e.inv_hom_id, SSet.homologyMap_id]⟩

theorem isIso_homologyMap_comp (f : A ⟶ B) (g : B ⟶ C) (n : ℕ)
    (hf : IsIso (SSet.homologyMap f ratCoeff n)) (hg : IsIso (SSet.homologyMap g ratCoeff n)) :
    IsIso (SSet.homologyMap (f ≫ g) ratCoeff n) := by
  rw [SSet.homologyMap_comp]
  infer_instance

theorem isIso_homologyMap_of_comp (f : A ⟶ B) (g : B ⟶ C) (n : ℕ)
    [hg : IsIso (SSet.homologyMap g ratCoeff n)] (h : IsIso (SSet.homologyMap (f ≫ g) ratCoeff n)) :
    IsIso (SSet.homologyMap f ratCoeff n) := by
  rw [SSet.homologyMap_comp] at h
  exact IsIso.of_isIso_comp_right _ (SSet.homologyMap g ratCoeff n)

end HomologyIso

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]
variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2)
  (x₀ : X) (K : Subgroup G) [SequentialSpace K]
  (hstab : ∀ g, α.act x₀ g = x₀ ↔ g ∈ K)

/-- The functor `* ⋊ K ⟶ X ⋊ G` at the object `x₀`. -/
def stabFunctor : ContArrowFunctor (barCat K) α.actionCat where
  obMap _ := x₀
  morMap p := show X × G from (x₀, ((show PUnit × K from p).2 : G))
  continuous_obMap := continuous_const
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (PUnit.{1} × K)) (X × G) _).1
      (continuous_const.prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_kspace_val)))
  src_morMap _ := rfl
  tgt_morMap p := (hstab _).2 (show PUnit × K from p).2.2
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

theorem continuous_pointAct : Continuous fun p : PUnit.{1} × K => (pointAction K).act p.1 p.2 :=
  continuous_const

/-- The stabilizer subgroup `{γ | ∀ t, γ t ∈ K}` of `C(Δ^q, G)`. -/
def stabSub (q : ℕ) : Subgroup C(Simp q, G) where
  carrier := {γ | ∀ t, γ t ∈ K}
  mul_mem' ha hb t := K.mul_mem (ha t) (hb t)
  one_mem' _ := K.one_mem
  inv_mem' ha t := K.inv_mem (ha t)

/-- `C(Δ^q, K) ≃* stabSub K q`. -/
def stabSubEquiv (q : ℕ) : C(Simp q, K) →* stabSub K q where
  toFun k := ⟨⟨fun t => (k t : G), continuous_subtype_val.comp k.continuous⟩, fun t => (k t).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

include hstab in
theorem rowAction_stab (q : ℕ) (γ : C(Simp q, G)) :
    (rowAction α hact q).act (ContinuousMap.const _ x₀) γ = ContinuousMap.const _ x₀ ↔
      γ ∈ stabSub K q := by
  constructor
  · intro h t
    rw [← hstab]
    exact congrArg (fun c => c t) h
  · intro h
    ext t
    exact (hstab _).2 (h t)

/-- The row map of `stabFunctor`, as a map of bar constructions. -/
theorem rowSSetMap_stab (q : ℕ) :
    rowSSetMap (Functor.whiskerRight (stabFunctor α x₀ K hstab).nerveMap TopCat.toSSet) q ≫
        (actionRowIso α hact q).hom =
      (actionRowIso (pointAction K) (continuous_pointAct K) q).hom ≫
        barSetMapOf (rowAction (pointAction K) (continuous_pointAct K) q) (rowAction α hact q)
          (fun _ => ContinuousMap.const _ x₀)
          ((stabSub K q).subtype.comp (stabSubEquiv K q)) (fun _ γ => by
            ext t
            exact ((hstab _).2 (γ t).2).symm) := by
  ext p e
  induction p using Opposite.rec with | op p =>
  obtain ⟨n⟩ := p
  refine Prod.ext ?_ (funext fun i => ?_)
  · ext t
    rfl
  · ext t
    rfl

/-- The bar map of `stabFunctor` factors through the discrete Shapiro inclusion. -/
theorem barSetMapOf_stab_eq (q : ℕ) :
    barSetMapOf (rowAction (pointAction K) (continuous_pointAct K) q) (rowAction α hact q)
        (fun _ => ContinuousMap.const _ x₀)
        ((stabSub K q).subtype.comp (stabSubEquiv K q)) (fun _ γ => by
          ext t
          exact ((hstab _).2 (γ t).2).symm) =
      barSetMapOf (rowAction (pointAction K) (continuous_pointAct K) q) (ptAction (stabSub K q))
          (fun _ => PUnit.unit) (stabSubEquiv K q) (fun _ _ => rfl) ≫
        shIncl (rowAction α hact q) (ContinuousMap.const _ x₀) (stabSub K q)
          (rowAction_stab α hact x₀ K hstab q) := by
  ext p e
  rfl

theorem isIso_homologyMap_barSetMapOf_stab (q : ℕ) (n : ℕ) :
    IsIso (SSet.homologyMap (barSetMapOf (rowAction (pointAction K) (continuous_pointAct K) q)
      (ptAction (stabSub K q)) (fun _ => PUnit.unit) (stabSubEquiv K q) (fun _ _ => rfl))
        ratCoeff n) := by
  have hbij : Function.Bijective (stabSubEquiv K q) := by
    refine ⟨fun a b h => ?_, fun γ => ⟨⟨fun t => ⟨γ.1 t, γ.2 t⟩, ?_⟩, rfl⟩⟩
    · ext t
      exact congrArg (fun c : stabSub K q => (c : C(Simp q, G)) t) h
    · exact (γ.1.continuous.subtype_mk _)
  let e : C(Simp q, K) ≃* stabSub K q := MulEquiv.ofBijective _ hbij
  let inv : barSet (ptAction (stabSub K q)) ⟶
      barSet (rowAction (pointAction K) (continuous_pointAct K) q) :=
    barSetMapOf (ptAction (stabSub K q)) (rowAction (pointAction K) (continuous_pointAct K) q)
      (fun _ => ContinuousMap.const _ PUnit.unit) e.symm.toMonoidHom (fun _ _ => by ext)
  refine ⟨SSet.homologyMap inv ratCoeff n, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp]
    have h : barSetMapOf (rowAction (pointAction K) (continuous_pointAct K) q)
        (ptAction (stabSub K q)) (fun _ => PUnit.unit) (stabSubEquiv K q) (fun _ _ => rfl) ≫ inv =
          𝟙 _ := by
      ext p x
      refine Prod.ext ?_ (funext fun i => ?_)
      · ext t
      · change e.symm (e (x.2 i)) = x.2 i
        exact e.symm_apply_apply _
    rw [h, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp]
    have h : inv ≫ barSetMapOf (rowAction (pointAction K) (continuous_pointAct K) q)
        (ptAction (stabSub K q)) (fun _ => PUnit.unit) (stabSubEquiv K q) (fun _ _ => rfl) =
          𝟙 _ := by
      ext p x
      refine Prod.ext rfl (funext fun i => ?_)
      change e (e.symm (x.2 i)) = x.2 i
      exact e.apply_symm_apply _
    rw [h, SSet.homologyMap_id]

variable (hlift : ∀ (q : ℕ) (τ : C(Simp q, X)), ∃ γ : C(Simp q, G), ∀ t, α.act x₀ (γ t) = τ t)

/-- A choice of lifts, normalized at the constant simplex. -/
def liftSection (q : ℕ) (m : C(Simp q, X)) : C(Simp q, G) := by
  classical
  exact if m = ContinuousMap.const _ x₀ then 1 else (hlift q m).choose

theorem liftSection_spec (q : ℕ) (m : C(Simp q, X)) :
    (rowAction α hact q).act (ContinuousMap.const _ x₀) (liftSection α x₀ hlift q m) = m := by
  classical
  ext t
  unfold liftSection
  split_ifs with h
  · subst h
    exact α.act_one _
  · exact (hlift q m).choose_spec t

theorem liftSection_const (q : ℕ) :
    liftSection α x₀ hlift q (ContinuousMap.const _ x₀) = 1 := by
  classical
  unfold liftSection
  exact ite_eq_left rfl

include hact hlift in
/-- **Each row of `B_sing K ⟶ B(G, X)` is a rational homology isomorphism.** -/
theorem quasiIso_rowSSetMap_stab (q : ℕ) :
    QuasiIso (SSet.chainComplexMap
      (rowSSetMap (Functor.whiskerRight (stabFunctor α x₀ K hstab).nerveMap TopCat.toSSet) q)
        ratCoeff) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (SSet.homologyMap _ ratCoeff n)
  have hsh := shapiro_isIso_homologyMap (rowAction α hact q) (ContinuousMap.const _ x₀)
    (stabSub K q) (rowAction_stab α hact x₀ K hstab q) (liftSection α x₀ hlift q)
    (liftSection_spec α hact x₀ hlift q) (liftSection_const α x₀ hlift q) ratCoeff n
  have hb := isIso_homologyMap_barSetMapOf_stab K q n
  have h1 := isIso_homologyMap_iso (actionRowIso α hact q) n
  have h2 := isIso_homologyMap_iso (actionRowIso (pointAction K) (continuous_pointAct K) q) n
  refine isIso_homologyMap_of_comp _ (actionRowIso α hact q).hom n ?_
  have e := congrArg (fun f => IsIso (SSet.homologyMap f ratCoeff n))
    ((rowSSetMap_stab α hact x₀ K hstab q).trans
      (congrArg (fun g => (actionRowIso (pointAction K) (continuous_pointAct K) q).hom ≫ g)
        (barSetMapOf_stab_eq α hact x₀ K hstab q)))
  exact e.mpr (isIso_homologyMap_comp (actionRowIso (pointAction K) (continuous_pointAct K) q).hom
    _ n h2 (isIso_homologyMap_comp _ _ n hb hsh))

include hact hlift in
/-- **Shapiro for a transitive action with simplex lifting**: `B_sing K ⟶ B(G, X)` is a rational
homology isomorphism. -/
theorem quasiIso_stabIncl :
    QuasiIso (SSet.chainComplexMap (stabFunctor α x₀ K hstab).singNerveMap ratCoeff) :=
  quasiIso_diagSSetMap_of_rows _ fun q => quasiIso_rowSSetMap_stab α hact x₀ K hstab hlift q

end StableAdams.ConnectiveComplexKTheory
