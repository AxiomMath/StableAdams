module

public import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.LocalContraction
public import StableAdams.Topology.CWComplex.HomotopyType.Domination
public import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.TriadEquivalence
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.NerveDomination
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Endpoint path spaces of simplicial realizations have CW type

For an arbitrary abstract simplicial
complex `K` (no local finiteness, countability, connectedness or nonemptiness hypothesis) and
complexes `L₀, L₁` (the subcomplexes are the points whose support is a face of `Lᵢ`), the ordinary
compact-open endpoint path spaces of `P_m(K)` and of `P_w(K)` with endpoints in the corresponding
subcomplexes have Hausdorff CW homotopy type, and the singular counit of each is a homotopy
equivalence.

* `metric_triad_counit_and_hasCWType`, `metric_triad_hasCWType`: the metric case, from the open
  convex interpolation cover (`exists_convex_nbhd`), the nerve domination and the CW domination
  theorem.
* `weakMetricTriadEquiv`: the threshold-coordinate triad homotopy equivalence
  `(P_w K; P_w L₀, P_w L₁) ≃ (P_m K; P_m L₀, P_m L₁)` built from `toPmC`, `pOf`, `homW`, `homM`.
* `weakTriadPathEquiv`: the induced homotopy equivalence of the ordinary endpoint path spaces.
* `weak_triad_hasCWType`: the weak case; its singular counit is then a homotopy equivalence by
  `counit_of_hasCWType`.
-/

open Set Topology CategoryTheory
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.MetricTriadPathCW

open StableAdams.ArithmeticFractureSquare.Realization StableAdams.ArithmeticFractureSquare.Triad

/-! ### Generic transport of CW type -/

/-- CW type transports backwards along a homotopy equivalence. -/
theorem hasCWType_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (hY : StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType Y) :
    StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType X := by
  obtain ⟨Z, _, _, C, _, ⟨e'⟩⟩ := hY
  exact ⟨Z, inferInstance, inferInstance, C, inferInstance, ⟨e.trans e'⟩⟩

/-- A space of Hausdorff CW type has its singular counit `|Sing X| → X` as the forward map of a
homotopy equivalence. -/
theorem counit_of_hasCWType {X : Type u} [TopologicalSpace X]
    (hX : StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType X) :
    ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of X)))
      (TopCat.of X), e.toFun = StableAdams.ArithmeticFractureSquare.CWDomination.counit (TopCat.of X) := by
  obtain ⟨Z, _, _, C, _, ⟨e⟩⟩ := hX
  have h : (e.invFun.comp e.toFun).Homotopic (ContinuousMap.id X) := e.left_inv
  exact (StableAdams.ArithmeticFractureSquare.CWDomination.cw_domination_actual_cw_type (TopCat.of X) e.toFun e.invFun
    h.some).1

/-! ### The metric endpoint path space -/

variable {J : Type u} (K L₀ L₁ : SimplicialFiltration.AbstractSimplicialComplex J)

/-- The subcomplex `P_m(L) ⊆ P_m(K)`: points whose support is a face of `L`. -/
def metricSub (L : SimplicialFiltration.AbstractSimplicialComplex J) : Set (Pm K) :=
  {x | (val x).support ∈ L.faces}

/-- The subcomplex `P_w(L) ⊆ P_w(K)`: points whose support is a face of `L`. -/
def weakSub (L : SimplicialFiltration.AbstractSimplicialComplex J) : Set (Pw K) :=
  {x | x.1.support ∈ L.faces}

/-- For `L ≤ K`, `weakSub K L` is the image of the subcomplex inclusion `P_w(L) → P_w(K)`. -/
theorem weakSub_eq_range_incl {L : SimplicialFiltration.AbstractSimplicialComplex J}
    (hLK : L.faces ⊆ K.faces) : weakSub K L = range (incl hLK) :=
  (range_incl hLK).symm

/-- The triad path set `triadSet K L₀ L₁` is the ordinary endpoint path space. -/
theorem triadSet_eq_pathSpace :
    triadSet K L₀ L₁ = PathSpace (metricSub K L₀) (metricSub K L₁) := rfl

/-- The identification of the two (identical) endpoint path spaces, as a homeomorphism of
compact-open subspaces. -/
def triadHomeomorph : Triad K L₀ L₁ ≃ₜ PathSpace (metricSub K L₀) (metricSub K L₁) :=
  Homeomorph.setCongr (triadSet_eq_pathSpace K L₀ L₁)

/-- The open `lamT`-convex cover of the metric triad space, indexed by its points. -/
def convexCover (f : Triad K L₀ L₁) : Set (Triad K L₀ L₁) := (exists_convex_nbhd f).choose

/-- The metric endpoint path space is dominated by the weak realization of a nerve, a Hausdorff
CW complex. -/
theorem metric_triad_domination :
    ∃ (J' : Type u) (K' : SimplicialFiltration.AbstractSimplicialComplex J')
      (a : C(Triad K L₀ L₁, Pw K')) (q : C(Pw K', Triad K L₀ L₁)),
      Nonempty (ContinuousMap.Homotopy (q.comp a) (ContinuousMap.id (Triad K L₀ L₁))) :=
  nerve_domination (WT K L₀ L₁) isOpen_WT (lamT K L₀ L₁) lamT_zero lamT_one lamT_diag
    (convexCover K L₀ L₁) (fun f => (exists_convex_nbhd f).choose_spec.1)
    (eq_univ_of_forall fun f => mem_iUnion.2 ⟨f, (exists_convex_nbhd f).choose_spec.2.1⟩)
    (fun f => (exists_convex_nbhd f).choose_spec.2.2)

/-- **Metric case, counit form and CW type.** The singular counit of the metric endpoint path
space is a homotopy equivalence, and the space has Hausdorff CW homotopy type. -/
theorem metric_triad_counit_and_hasCWType :
    (∃ e : ContinuousMap.HomotopyEquiv
        (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of (Triad K L₀ L₁))))
        (TopCat.of (Triad K L₀ L₁)),
      e.toFun = StableAdams.ArithmeticFractureSquare.CWDomination.counit (TopCat.of (Triad K L₀ L₁))) ∧
    StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType (Triad K L₀ L₁) := by
  obtain ⟨J', K', a, q, ⟨H⟩⟩ := metric_triad_domination K L₀ L₁
  let a' : C(TopCat.of (Triad K L₀ L₁), (univ : Set (Pw K'))) :=
    ⟨fun x => ⟨a x, mem_univ _⟩, (a.continuous).subtype_mk _⟩
  let q' : C((univ : Set (Pw K')), TopCat.of (Triad K L₀ L₁)) :=
    q.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hqa : ContinuousMap.Homotopy (q'.comp a') (ContinuousMap.id (TopCat.of (Triad K L₀ L₁))) :=
    H.cast rfl rfl
  exact StableAdams.ArithmeticFractureSquare.CWDomination.cw_domination_actual_cw_type (TopCat.of (Triad K L₀ L₁)) a' q'
    hqa

theorem metric_triad_hasCWType : StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType (Triad K L₀ L₁) :=
  (metric_triad_counit_and_hasCWType K L₀ L₁).2

/-! ### The weak endpoint path space -/

/-- The threshold-coordinate triad homotopy equivalence
`(P_w K; P_w L₀, P_w L₁) ≃ (P_m K; P_m L₀, P_m L₁)`: forward map the identity `toPmC`, inverse
`pOf`, homotopies the straight homotopies `homW`, `homM`, all preserving both subcomplexes at every
time. -/
def weakMetricTriadEquiv :
    TriadHtpyEquiv (weakSub K L₀) (weakSub K L₁) (metricSub K L₀) (metricSub K L₁) where
  f := toPmC K
  g := pOf K
  f_U _ hx := (weakMetricEquiv_preserves L₀).1 _ hx
  f_V _ hx := (weakMetricEquiv_preserves L₁).1 _ hx
  g_U _ hx := (weakMetricEquiv_preserves L₀).2.1 _ hx
  g_V _ hx := (weakMetricEquiv_preserves L₁).2.1 _ hx
  left := homW
  right := homM
  left_U t _ hx := (weakMetricEquiv_preserves L₀).2.2.1 t _ hx
  left_V t _ hx := (weakMetricEquiv_preserves L₁).2.2.1 t _ hx
  right_U t _ hx := (weakMetricEquiv_preserves L₀).2.2.2 t _ hx
  right_V t _ hx := (weakMetricEquiv_preserves L₁).2.2.2 t _ hx

/-- The induced homotopy equivalence of ordinary compact-open endpoint path spaces, weak to
metric. -/
def weakTriadPathEquiv :
    ContinuousMap.HomotopyEquiv (PathSpace (weakSub K L₀) (weakSub K L₁)) (Triad K L₀ L₁) :=
  (weakMetricTriadEquiv K L₀ L₁).pathHomotopyEquiv.trans
    (triadHomeomorph K L₀ L₁).symm.toHomotopyEquiv

theorem weakTriadPathEquiv_apply (γ : PathSpace (weakSub K L₀) (weakSub K L₁)) (t : I) :
    (weakTriadPathEquiv K L₀ L₁ γ).1 t = toPm K (γ.1 t) := rfl

/-- **Weak case.** The weak endpoint path space has Hausdorff CW homotopy type. -/
theorem weak_triad_hasCWType :
    StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType (PathSpace (weakSub K L₀) (weakSub K L₁)) :=
  hasCWType_of_homotopyEquiv (weakTriadPathEquiv K L₀ L₁) (metric_triad_hasCWType K L₀ L₁)

end StableAdams.ArithmeticFractureSquare.MetricTriadPathCW
