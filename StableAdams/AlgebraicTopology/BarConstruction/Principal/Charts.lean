module

public import StableAdams.AlgebraicTopology.BarConstruction.Principal.OneSidedBar
public import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Convenient.OpenClosed
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.Topology.Compactness.CompactlyGenerated.OpenSubspace
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Principal bundles, the augmentation `|B(E, H, *)| → B` and its local CGWH charts

A locally trivial principal right `H`-bundle in the CGWH model (`PrincipalBundle`) is a
continuous `π : E → B` with a CGWH right action `α` of the CGWH group `H` on `E` preserving the
fibers, and principal charts covering `B`. A principal chart (`PrincipalChart`) over an open
`U ⊆ B` is a continuous section `σ : U → E` and a fiber coordinate `τ : π⁻¹U → H`, continuous on
`π⁻¹U`, with `σ(π e) · τ(e) = e` and `τ(σ(b) · h) = h`; equivalently the equivariant chart
`U ×ₖ H ≃ π⁻¹U`, `(b, h) ↦ σ(b) h` (`PrincipalChart.ofTrivialization` builds one from an
equivariant Mathlib `Trivialization`).

* `aug P : C(|B(E, H, *)|, B)`, `[x; g₁, …, gₙ | t] ↦ π x`.
* `barChart P c : aug⁻¹(U) ≃ₜ U ×ₖ V_H` for every principal chart, with `V_H = |B(H, H, *)|`,
  inverse `(b, [h₀; g | t]) ↦ [σ(b) h₀; g | t]`, over `U` (`aug_barChart_symm`).

No local compactness of `U` or of `V_H` is used; the chart is a homeomorphism onto the
compact-test `k`-product.
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open scoped Simplicial

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Bar

variable {E B H : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H] [Group H]

/-- A **principal chart** over an open `U ⊆ B`: a continuous section `σ` and a fiber coordinate
`τ`, continuous on `π⁻¹U`, identifying `π⁻¹U` with `U × H` equivariantly. -/
structure PrincipalChart (π : C(E, B)) (α : ContRightAction E H) where
  /-- The chart domain. -/
  U : Set B
  isOpen_U : IsOpen U
  /-- The local section. -/
  sec : U → E
  continuous_sec : Continuous sec
  π_sec : ∀ b, π (sec b) = b
  /-- The fiber coordinate. -/
  coord : E → H
  continuousOn_coord : ContinuousOn coord (π ⁻¹' U)
  sec_act_coord : ∀ e (he : π e ∈ U), α.act (sec ⟨π e, he⟩) (coord e) = e
  coord_sec_act : ∀ b h, coord (α.act (sec b) h) = h

/-- A **locally trivial principal right `H`-bundle** in the CGWH model: `E` and `H` are CGWH
(the fields of `ContRightAction`), the action preserves the fibers, and principal charts cover
`B`. -/
structure PrincipalBundle (E B H : Type u) [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace H] [Group H] where
  /-- The projection. -/
  π : C(E, B)
  /-- The right action. -/
  α : ContRightAction E H
  π_act : ∀ e h, π (α.act e h) = π e
  exists_chart : ∀ b, ∃ c : PrincipalChart π α, b ∈ c.U

namespace PrincipalChart

variable {π : C(E, B)} {α : ContRightAction E H} (c : PrincipalChart π α)

theorem coord_act {e : E} (he : π e ∈ c.U) (h : H) :
    c.coord (α.act e h) = c.coord e * h := by
  conv_lhs => rw [← c.sec_act_coord e he, ← α.act_mul]
  exact c.coord_sec_act _ _

/-- A principal chart from an equivariant Mathlib trivialization `π⁻¹U ≃ U × H`,
`e(x h) = (π x, (e x).2 h)`. -/
def ofTrivialization (e : Bundle.Trivialization H π)
    (heq : ∀ x ∈ e.source, ∀ h, e (α.act x h) = (π x, (e x).2 * h))
    (hπ : ∀ x h, π (α.act x h) = π x) : PrincipalChart π α where
  U := e.baseSet
  isOpen_U := e.open_baseSet
  sec b := e.toOpenPartialHomeomorph.symm (b, 1)
  continuous_sec := by
    have := e.toOpenPartialHomeomorph.continuousOn_symm
    refine (continuousOn_iff_continuous_domRestrict.1 this).comp
      (f := fun b : e.baseSet => (⟨((b : B), (1 : H)), e.mem_target.2 b.2⟩ :
        e.toOpenPartialHomeomorph.target)) ?_
    exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  π_sec b := e.proj_symm_apply' b.2
  coord x := (e x).2
  continuousOn_coord := by
    rw [← e.source_eq]
    exact continuous_snd.comp_continuousOn e.toOpenPartialHomeomorph.continuousOn
  sec_act_coord x hx := by
    have hxs : x ∈ e.source := e.mem_source.2 hx
    have hy : e.toOpenPartialHomeomorph.symm (π x, 1) ∈ e.source :=
      e.map_target (e.mem_target.2 hx)
    have hz : α.act (e.toOpenPartialHomeomorph.symm (π x, 1)) (e x).2 ∈ e.source := by
      rw [e.mem_source, hπ, e.proj_symm_apply' hx]; exact hx
    have h1 : e (α.act (e.toOpenPartialHomeomorph.symm (π x, 1)) (e x).2) = (π x, (e x).2) := by
      rw [heq _ hy, e.apply_symm_apply' hx, e.proj_symm_apply' hx, one_mul]
    rw [← e.toOpenPartialHomeomorph.left_inv hz]
    change e.toOpenPartialHomeomorph.symm (e _) = x
    rw [h1, e.symm_apply_mk_proj hxs]
  coord_sec_act b h := by
    have hy : e.toOpenPartialHomeomorph.symm ((b : B), 1) ∈ e.source :=
      e.map_target (e.mem_target.2 b.2)
    show (e (α.act (e.toOpenPartialHomeomorph.symm ((b : B), 1)) h)).2 = h
    rw [heq _ hy, e.apply_symm_apply' b.2, one_mul]

end PrincipalChart

namespace PrincipalBundle

variable (P : PrincipalBundle E B H)

/-- The CGWH group `H` acting on itself by right multiplication. -/
abbrev Hmul : ContRightAction H H := rightMul H P.α.cgG P.α.whG P.α.continuous_mul

/-- **The fiber** `V_H = |B(H, H, *)|`. -/
abbrev VH : Type u := Real (bar P.Hmul)

/-- **The total space** `|B(E, H, *)|`. -/
abbrev Tot : Type u := Real (bar P.α)

theorem free : ∀ (x : E) (g g' : H), P.α.act x g = P.α.act x g' → g = g' := by
  intro x g g' h
  obtain ⟨c, hc⟩ := P.exists_chart (P.π x)
  have := congrArg c.coord h
  rwa [c.coord_act hc, c.coord_act hc, mul_right_inj] at this

theorem π_vx {n : ℕ} (F : BarLev P.α n) (i : Fin (n + 1)) : P.π (vx F i) = P.π (vx F 0) := by
  rw [vx_eq F i, P.π_act]

/-- **The augmentation** `a : |B(E, H, *)| → B`, induced by `E × Hⁿ → B`, `(x; g) ↦ π x`. -/
def aug : C(P.Tot, B) where
  toFun := Real.lift (fun n F _ => P.π (vx F 0)) fun θ F t => by
    show P.π (vx F (θ.toOrderHom 0)) = P.π (vx F 0)
    exact P.π_vx F _
  continuous_toFun := Real.continuous_lift _ _ fun n =>
    P.π.continuous.comp ((continuous_vx 0).comp continuous_fst)

@[simp] theorem aug_ι {n : ℕ} (F : BarLev P.α n) (t : Simp.{u} n) :
    P.aug (Real.ι n F t) = P.π (vx F 0) := rfl

instance : IsGeneratedBy tests.{u} P.VH := Real.isGeneratedBy
instance : IsGeneratedBy tests.{u} P.Tot := Real.isGeneratedBy

/-! ### The levelwise chart maps -/

variable {P} (c : PrincipalChart P.π P.α)

/-- `Ψ_b : B(H, H, *)_n → B(E, H, *)_n`, `(h₀; g) ↦ (σ(b) h₀; g)`. -/
def chartInv (b : c.U) {n : ℕ} (F : BarLev P.Hmul n) : BarLev P.α n :=
  mkLev P.α (P.α.act (c.sec b) (vx F 0)) (barLabels F)

theorem vx_chartInv (b : c.U) {n : ℕ} (F : BarLev P.Hmul n) (i : Fin (n + 1)) :
    vx (chartInv c b F) i = P.α.act (c.sec b) (vx F i) := by
  rw [chartInv, vx_mkLev, ← P.α.act_mul, vx_eq F i]
  rfl

theorem chartInv_op' (b : c.U) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (F : BarLev P.Hmul n) :
    chartInv c b (op' (bar P.Hmul) θ F) = op' (bar P.α) θ (chartInv c b F) :=
  lev_ext P.free fun i => by rw [vx_chartInv, vx_op', vx_op', vx_chartInv]

/-- The junk simplex `(1; 1, …, 1)` of `B(H, H, *)`. -/
def junk (n : ℕ) : BarLev P.Hmul n := mkLev _ 1 fun _ => 1

theorem vx_junk (n : ℕ) (i : Fin (n + 1)) : vx (junk (P := P) n) i = 1 := by
  rw [junk, vx_mkLev]
  show 1 * ContRightAction.pprod (fun _ : Fin n => (1 : H)) i = 1
  simp [ContRightAction.pprod]

open Classical in
/-- `Φ : B(E, H, *)_n → B(H, H, *)_n`, `(x; g) ↦ (τ(x); g)` over `U` (junk elsewhere). -/
def chartFun {n : ℕ} (F : BarLev P.α n) : BarLev P.Hmul n :=
  if P.π (vx F 0) ∈ c.U then mkLev _ (c.coord (vx F 0)) (barLabels F) else junk n

theorem vx_chartFun {n : ℕ} (F : BarLev P.α n) (hF : P.π (vx F 0) ∈ c.U) (i : Fin (n + 1)) :
    vx (chartFun c F) i = c.coord (vx F i) := by
  rw [chartFun, ite_eq_left hF, vx_mkLev, vx_eq F i, c.coord_act hF]
  rfl

theorem chartFun_op' {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (F : BarLev P.α n) :
    chartFun c (op' (bar P.α) θ F) = op' (bar P.Hmul) θ (chartFun c F) := by
  by_cases hF : P.π (vx F 0) ∈ c.U
  · have hF' : P.π (vx (op' (bar P.α) θ F) 0) ∈ c.U := by rwa [vx_op', P.π_vx]
    refine lev_ext rightMul_free fun i => ?_
    rw [vx_chartFun c _ hF', vx_op', vx_op', vx_chartFun c _ hF]
  · have hF' : P.π (vx (op' (bar P.α) θ F) 0) ∉ c.U := by rwa [vx_op', P.π_vx]
    rw [chartFun, ite_eq_right hF', chartFun, ite_eq_right hF]
    refine lev_ext rightMul_free fun i => ?_
    rw [vx_op', vx_junk, vx_junk]

theorem chartFun_chartInv (b : c.U) {n : ℕ} (F : BarLev P.Hmul n) :
    chartFun c (chartInv c b F) = F := by
  have hb : P.π (vx (chartInv c b F) 0) ∈ c.U := by
    rw [vx_chartInv, P.π_act, c.π_sec]; exact b.2
  refine lev_ext rightMul_free fun i => ?_
  rw [vx_chartFun c _ hb, vx_chartInv, c.coord_sec_act]

theorem chartInv_chartFun {n : ℕ} (F : BarLev P.α n) (hF : P.π (vx F 0) ∈ c.U) :
    chartInv c ⟨_, hF⟩ (chartFun c F) = F := by
  refine lev_ext P.free fun i => ?_
  have hi : P.π (vx F i) ∈ c.U := by rwa [P.π_vx]
  rw [vx_chartInv, vx_chartFun c _ hF]
  have : (⟨P.π (vx F 0), hF⟩ : c.U) = ⟨P.π (vx F i), hi⟩ := Subtype.ext (P.π_vx F i).symm
  rw [this, c.sec_act_coord _ hi]

/-! ### The realization chart -/

/-- `aug⁻¹(U) → V_H`. -/
def chartFunReal : P.Tot → P.VH := Real.map (fun _ => chartFun c) fun θ F => chartFun_op' c θ F

/-- `(b, v) ↦ Ψ_b(v)`. -/
def chartInvReal (b : c.U) : P.VH → P.Tot :=
  Real.map (fun _ => chartInv c b) fun θ F => chartInv_op' c b θ F

theorem aug_chartInvReal (b : c.U) (v : P.VH) : P.aug (chartInvReal c b v) = b := by
  induction v using Real.ind with
  | h n F t =>
    show P.π (vx (chartInv c b F) 0) = b
    rw [vx_chartInv, P.π_act, c.π_sec]

theorem chartFunReal_chartInvReal (b : c.U) (v : P.VH) : chartFunReal c (chartInvReal c b v) = v := by
  induction v using Real.ind with
  | h n F t =>
    show Real.ι n (chartFun c (chartInv c b F)) t = _
    rw [chartFun_chartInv]

theorem chartInvReal_chartFunReal (z : P.Tot) (hz : P.aug z ∈ c.U) :
    chartInvReal c ⟨_, hz⟩ (chartFunReal c z) = z := by
  induction z using Real.ind with
  | h n F t =>
    exact congrArg (fun F => Real.ι n F t) (chartInv_chartFun c F hz)

theorem continuous_chartInvReal_kProd :
    Continuous fun p : kProd.{u} c.U P.VH =>
      chartInvReal c (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2 := by
  refine continuous_kProd_real (X := bar P.Hmul) _ fun n => ?_
  have hb : Continuous fun p : kProd.{u} c.U (Lev (bar P.Hmul) n × Simp.{u} n) =>
      (WithGeneratedByTopology.equiv p).1 := continuous_kProd_fst
  have hF : Continuous fun p : kProd.{u} c.U (Lev (bar P.Hmul) n × Simp.{u} n) =>
      (WithGeneratedByTopology.equiv p).2.1 := continuous_fst.comp continuous_kProd_snd
  have ht : Continuous fun p : kProd.{u} c.U (Lev (bar P.Hmul) n × Simp.{u} n) =>
      (WithGeneratedByTopology.equiv p).2.2 := continuous_snd.comp continuous_kProd_snd
  have hact : Continuous fun p : kProd.{u} c.U (Lev (bar P.Hmul) n × Simp.{u} n) =>
      P.α.act (c.sec (WithGeneratedByTopology.equiv p).1) (vx (WithGeneratedByTopology.equiv p).2.1 0) := by
    have hk : Continuous fun p : kProd.{u} c.U (Lev (bar P.Hmul) n × Simp.{u} n) =>
        (show KSpace (E × H) from (c.sec (WithGeneratedByTopology.equiv p).1,
          vx (WithGeneratedByTopology.equiv p).2.1 0)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (E × H) _).1
        ((c.continuous_sec.comp hb).prodMk ((continuous_vx 0).comp hF))
    exact P.α.continuous_act.comp hk
  have hlev : Continuous fun p : kProd.{u} c.U (Lev (bar P.Hmul) n × Simp.{u} n) =>
      chartInv c (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2.1 :=
    continuous_mkLev hact (continuous_labels.comp hF)
  exact (Real.continuous_ι n).comp (hlev.prodMk ht)

theorem continuous_chartFunReal_on :
    Continuous fun z : (P.aug ⁻¹' c.U) => chartFunReal c z := by
  refine Real.continuous_of_isOpen (c.isOpen_U.preimage P.aug.continuous) _ fun n => ?_
  have hO : IsOpen {p : Lev (bar P.α) n × Simp.{u} n | Real.ι n p.1 p.2 ∈ P.aug ⁻¹' c.U} :=
    c.isOpen_U.preimage (P.aug.continuous.comp (Real.continuous_ι n))
  have : IsGeneratedBy tests.{u} (Lev (bar P.α) n × Simp.{u} n) := isGeneratedBy_prod _
  have : IsGeneratedBy tests.{u} {p : Lev (bar P.α) n × Simp.{u} n // Real.ι n p.1 p.2 ∈ P.aug ⁻¹' c.U} :=
    hO.isGeneratedBy
  have hF : Continuous fun p : {p : Lev (bar P.α) n × Simp.{u} n // Real.ι n p.1 p.2 ∈ P.aug ⁻¹' c.U} =>
      p.1.1 := continuous_fst.comp continuous_subtype_val
  have hx : Continuous fun p : {p : Lev (bar P.α) n × Simp.{u} n // Real.ι n p.1 p.2 ∈ P.aug ⁻¹' c.U} =>
      c.coord (vx p.1.1 0) :=
    c.continuousOn_coord.comp_continuous ((continuous_vx 0).comp hF) fun p => p.2
  have hlev : Continuous fun p : {p : Lev (bar P.α) n × Simp.{u} n // Real.ι n p.1 p.2 ∈ P.aug ⁻¹' c.U} =>
      (mkLev P.Hmul (c.coord (vx p.1.1 0)) (barLabels p.1.1) : BarLev P.Hmul n) :=
    continuous_mkLev hx (continuous_labels.comp hF)
  refine ((Real.continuous_ι n).comp (hlev.prodMk
    (continuous_snd.comp continuous_subtype_val))).congr fun p => ?_
  change _ = Real.ι n (chartFun c p.1.1) p.1.2
  rw [chartFun, ite_eq_left (show P.π (vx p.1.1 0) ∈ c.U from p.2)]
  rfl

end PrincipalBundle

namespace PrincipalBundle

variable (P : PrincipalBundle E B H) (c : PrincipalChart P.π P.α)

/-- The underlying bijection of the chart. -/
def barChartEquiv : (P.aug ⁻¹' c.U) ≃ kProd.{u} c.U P.VH where
  toFun z := WithGeneratedByTopology.equiv.symm (⟨P.aug z.1, z.2⟩, chartFunReal c z.1)
  invFun p := ⟨chartInvReal c (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2,
    show P.aug _ ∈ c.U by
      rw [aug_chartInvReal]; exact ((WithGeneratedByTopology.equiv p).1).2⟩
  left_inv z := Subtype.ext (chartInvReal_chartFunReal c z.1 z.2)
  right_inv p := by
    refine WithGeneratedByTopology.equiv.injective ?_
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact aug_chartInvReal c _ _
    · exact chartFunReal_chartInvReal c _ _

theorem continuous_barChartEquiv : Continuous (barChartEquiv P c) := by
  have hU : Continuous fun z : (P.aug ⁻¹' c.U) => (⟨P.aug z.1, z.2⟩ : c.U) :=
    (P.aug.continuous.comp continuous_subtype_val).subtype_mk _
  have : IsGeneratedBy tests.{u} (P.aug ⁻¹' c.U) :=
    isGeneratedBy_of_isOpen (c.isOpen_U.preimage P.aug.continuous)
  exact (kProdLift (A := c.U) (T := P.VH) ⟨_, hU⟩ ⟨_, continuous_chartFunReal_on c⟩).continuous

/-- **The local CGWH chart** `aug⁻¹(U) ≃ₜ U ×ₖ V_H` of the augmentation over a principal chart. -/
def barChart : (P.aug ⁻¹' c.U) ≃ₜ kProd.{u} c.U P.VH :=
  { barChartEquiv P c with
    continuous_toFun := continuous_barChartEquiv P c
    continuous_invFun := (continuous_chartInvReal_kProd c).subtype_mk _ }

variable {P}

theorem aug_barChart_symm (p : kProd.{u} c.U P.VH) :
    P.aug (P.barChart c |>.symm p) = (WithGeneratedByTopology.equiv p).1 :=
  aug_chartInvReal c _ _

theorem barChart_apply_fst (z : P.aug ⁻¹' c.U) :
    ((WithGeneratedByTopology.equiv (P.barChart c z)).1 : B) = P.aug z := rfl

end PrincipalBundle

end StableAdams.ArithmeticFractureSquare.Bar
