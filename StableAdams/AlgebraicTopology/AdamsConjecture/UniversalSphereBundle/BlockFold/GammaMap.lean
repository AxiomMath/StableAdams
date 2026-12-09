module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.BlockRestriction
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.FoldAssociativity
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.NAryFold
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BlockInclusion
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BlockRetraction
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.FoldSymmetry
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# General Γ maps `d : 𝐦₊ → 𝐧₊` on the actual rigid bars and quotients

A pointed map `d : 𝐦₊ → 𝐧₊` is encoded as `d : Fin m → Option (Fin n)` (`none` is the basepoint). For a grade
`I : Fin m → ℕ`:

* `gPre d s = d⁻¹{s}`, **`gamI d I`** with `gamI d I s = j_s = Σ_{t ∈ d⁻¹ s} i_t` (increasing order of the fibre),
  `gamX` (iterated block smash over each fibre), `gamGrp` (block sums over the fibres, `blockIt`),
  equivariant by `gam_equiv`, and `baseGam` on the bases;
* `baseDs`: the singleton projection of the bases (`basePull` along `0 ↦ s`);
* `barGamRes : E_I^{T_s}(𝐦) ⟶ E_{d(I)}^{{s}}(𝐧)`, `T_s = d⁻¹ s` (the restriction `barRes` of the map
  of bars given by `gamX` and `gamGrp`, empty fibres included), with projection and zero-section
  squares `barGamRes_proj`, `barGamRes_zsec`; **`gamPiece_zsec`**: every corrected collapse piece
  of `T_s` goes to the zero section;
* **`quotGam : Q_{I,T_s}(𝐦) ⟶ Q_{d(I),{s}}(𝐧)`**, with the quotient, section and projection squares
  `quotMap_quotGam`, `quotSec_quotGam`, `quotGam_proj`;
* `barDsS`: the singleton projection `E_{d(I)}^{{s}}(𝐧) ⟶ E_{(j_s)}(𝟏)` on the block `{s}`
  (`barPull` along `0 ↦ s`), which carries the collapse union into the collapse union
  (`collapseUnion_le_preimage_ds`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {m n : ℕ} (d : Fin m → Option (Fin n)) (I : Fin m → ℕ)

/-- The fibre `d⁻¹ s`. -/
def gPre (s : Fin n) : Finset (Fin m) := Finset.univ.filter fun t => d t = some s

theorem mem_gPre {s : Fin n} {t : Fin m} : t ∈ gPre d s ↔ d t = some s := by simp [gPre]

/-- **The pushed-forward grade** `d(I)_s = Σ_{t ∈ d⁻¹ s} i_t`. -/
abbrev gamI : Fin n → ℕ := fun s => rkSum (gPre d s).card (blkI I (gPre d s))

/-- The fibre map of `d`: the iterated actual block smash over each fibre. -/
def gamX (x : FibX m I Finset.univ) : FibX n (gamI d I) Finset.univ :=
  fun s => ⟨smashIt _ (blkI I (gPre d s)) (fun u => (x (blkE (gPre d s) u)).1), mem_sphSet_univ s _ _⟩

theorem continuous_gamX : Continuous (gamX d I) :=
  continuous_pi fun _ => Continuous.subtype_mk ((continuous_smashIt _ _).comp
    (continuous_pi fun _ => (continuous_apply _).subtype_val)) _

/-- The label map of `d`: the iterated block sum over each fibre. -/
def gamGrp : (∀ t, MatrixUnits (I t)) →* ∀ s, MatrixUnits (gamI d I s) :=
  MonoidHom.pi fun s => (blockIt _ (blkI I (gPre d s))).comp
    (MonoidHom.pi fun u => Pi.evalMonoidHom (fun t => MatrixUnits (I t)) (blkE (gPre d s) u))

theorem continuous_gamGrp : Continuous (gamGrp d I) :=
  continuous_pi fun _ => (continuous_blockIt _ _).comp (continuous_pi fun _ => continuous_apply _)

theorem continuous_one_plus : Continuous (1 : GLPlus m I →* GLPlus n (gamI d I)) := continuous_const

theorem gam_equiv (p : FibX m I Finset.univ × GLPlus m I) (g : (∀ t, MatrixUnits (I t)) × GLPlus m I) :
    Prod.map (gamX d I) (1 : GLPlus m I →* GLPlus n (gamI d I)) ((rigidGL m I Finset.univ).act p g) =
      (rigidGL n (gamI d I) Finset.univ).act (Prod.map (gamX d I) (1 : GLPlus m I →* GLPlus n (gamI d I)) p)
        ((gamGrp d I).prodMap 1 g) :=
  Prod.ext (funext fun s => Subtype.ext (smashIt_act _ _ (fun u => (p.1 (blkE (gPre d s) u)).1)
    (fun u => g.1 (blkE (gPre d s) u)))) (mul_one (1 : GLPlus n (gamI d I))).symm

theorem baseGam_equiv (p : FibX m I ∅ × GLPlus m I) (g : (∀ t, MatrixUnits (I t)) × GLPlus m I) :
    Prod.map (fun _ => bpt n (gamI d I) ∅) (1 : GLPlus m I →* GLPlus n (gamI d I)) ((rigidGL m I ∅).act p g) =
      (rigidGL n (gamI d I) ∅).act (Prod.map (fun _ => bpt n (gamI d I) ∅) (1 : GLPlus m I →* GLPlus n (gamI d I)) p)
        ((gamGrp d I).prodMap 1 g) :=
  Prod.ext (Subsingleton.elim _ _) (mul_one (1 : GLPlus n (gamI d I))).symm

/-- **The Γ map of the bases** `d^B : B_I(𝐦) ⟶ B_{d(I)}(𝐧)`. -/
abbrev baseGam : (rigidGL m I ∅).actionCat.singNerve ⟶ (rigidGL n (gamI d I) ∅).actionCat.singNerve :=
  actMap _ _ (Prod.map (fun _ => bpt n (gamI d I) ∅) 1) (continuous_const.prodMap (continuous_one_plus d I))
    ((gamGrp d I).prodMap 1) ((continuous_gamGrp d I).prodMap (continuous_one_plus d I)) (baseGam_equiv d I)

/-! ### The singleton projection of the bases -/

/-- The singleton projection of the bases. -/
abbrev baseDs (s : Fin n) := basePull (gamI d I) (fun _ : Fin 1 => s)

/-! ### The restriction `E_I^{T_s}(𝐦) ⟶ E_{d(I)}^{{s}}(𝐧)` and the quotient factorization -/

theorem gam_base_of {x : FibX m I Finset.univ} {s' : Fin n}
    (h : (∀ t ∈ gPre d s', (x t).1 = sphBase (I t)) ∨ (∃ t ∈ gPre d s', 0 < I t ∧ (x t).1 = sphBase (I t))) :
    (gamX d I x s').1 = sphBase (gamI d I s') := by
  change smashIt _ (blkI I (gPre d s')) (fun u => (x (blkE (gPre d s') u)).1) = sphBase _
  rcases h with h | ⟨t, ht, hpos, hx⟩
  · rw [show (fun u => (x (blkE (gPre d s') u)).1) = fun u => sphBase (blkI I (gPre d s') u) from
      funext fun u => h _ (blkE_mem _ u)]
    exact smashIt_base _ _
  · obtain ⟨u, rfl⟩ := exists_blkE _ ht
    exact smashIt_base_of_pos _ _ _ u hpos hx

theorem gam_hP (s : Fin n) (x : FibX m I Finset.univ) (hx : ∀ t ∉ gPre d s, (x t).1 = sphBase (I t)) :
    ∀ s' ∉ ({s} : Finset (Fin n)), (gamX d I x s').1 = sphBase (gamI d I s') := by
  intro s' hs'
  refine gam_base_of d I (Or.inl fun t ht => hx t fun h => hs' ?_)
  rw [Finset.mem_singleton]
  have h1 := (mem_gPre d).1 ht
  have h2 := (mem_gPre d).1 h
  rw [h1] at h2
  exact Option.some_injective _ h2

/-- **The restriction of `d^E` to the block `T_s`** `E_I^{T_s}(𝐦) ⟶ E_{d(I)}^{{s}}(𝐧)`. -/
abbrev barGamRes (s : Fin n) :
    (rigidGL m I (gPre d s)).actionCat.singNerve ⟶ (rigidGL n (gamI d I) {s}).actionCat.singNerve :=
  barRes (gamX d I) (continuous_gamX d I) 1 (continuous_one_plus d I) (gamGrp d I) (continuous_gamGrp d I)
    (gam_equiv d I) (Finset.subset_univ _) (gam_hP d I s)

/-- **Projection square of the restriction.** -/
theorem barGamRes_proj (s : Fin n) :
    barGamRes d I s ≫ rigidRetrGL (I := gamI d I) {s} ∅ = rigidRetrGL (I := I) (gPre d s) ∅ ≫ baseGam d I :=
  actBar_ext _ _ (fun _ _ _ => Prod.ext (Subsingleton.elim _ _) rfl) (fun _ _ _ => rfl)

/-- **Every corrected collapse piece of `T_s` goes to the zero section** (the piece `∅` included). -/
theorem gamPiece_zsec (s : Fin n) {T : Finset (Fin m)} (hT : T ∈ rigidCollapse I (gPre d s)) :
    rigidInclGL (I := I) hT.1.1 ≫ barGamRes d I s =
      rigidRetrGL (I := I) T ∅ ≫ baseGam d I ≫ zsec (I := gamI d I) {s} := by
  refine actBar_ext _ _ (fun j e t => Prod.ext (funext fun s' => Subtype.ext ?_) rfl) (fun _ _ _ => rfl)
  change (gamX d I (rigidInclX (Finset.subset_univ _) (rigidInclX hT.1.1 (x0 e t).1)) s').1 = sphBase _
  have hbase : ∀ r ∉ T, (rigidInclX (Finset.subset_univ (gPre d s)) (rigidInclX hT.1.1 (x0 e t).1) r).1 =
      sphBase (I r) := fun r hr => val_eq_base_of_not_mem I hr ((x0 e t).1 r)
  by_cases hs : s' = s
  · subst hs
    rcases hT.2 with h0 | ⟨w, hw, hIw⟩
    · exact gam_base_of d I (Or.inl fun r _ => hbase r (by rw [h0]; exact Finset.notMem_empty r))
    · obtain ⟨hwA, hwT⟩ := Finset.mem_sdiff.1 hw
      exact gam_base_of d I (Or.inr ⟨w, hwA, Nat.pos_of_ne_zero hIw, hbase w hwT⟩)
  · refine gam_base_of d I (Or.inl fun r hr => hbase r fun h => hs ?_)
    have h1 := (mem_gPre d).1 hr
    have h2 := (mem_gPre d).1 (hT.1.1 h)
    rw [h1] at h2
    exact Option.some_injective _ h2

theorem barGamRes_zsec (s : Fin n) :
    zsec (I := I) (gPre d s) ≫ barGamRes d I s = baseGam d I ≫ zsec (I := gamI d I) {s} := by
  refine actBar_ext _ _ (fun j e t => Prod.ext (funext fun s' => Subtype.ext ?_) rfl) (fun _ _ _ => rfl)
  change (gamX d I (rigidInclX (Finset.subset_univ _) (rigidInclX (Finset.empty_subset _) (x0 e t).1)) s').1 = sphBase _
  exact gam_base_of d I (Or.inl fun r _ => val_eq_base_of_not_mem I (Finset.notMem_empty r) ((x0 e t).1 r))

/-- **The restriction carries `L_{T_s}` into the zero section of `E_{d(I)}^{{s}}`.** -/
theorem collapseUnion_le_preimage_gam (s : Fin n) :
    collapseUnion I (gPre d s) ≤
      (SSet.Subcomplex.range (zsec (I := gamI d I) {s})).preimage (barGamRes d I s) := by
  refine sup_le ?_ (iSup_le fun T => ?_)
  · refine range_le_preimage (zsec (I := I) (gPre d s)) (barGamRes d I s) ?_ rfl
    rw [barGamRes_zsec]
    exact range_comp_le' _ _
  · obtain ⟨T, hT⟩ := T
    refine range_le_preimage (rigidInclGL (I := I) hT.1.1) (barGamRes d I s) ?_ rfl
    rw [gamPiece_zsec d I s hT, ← Category.assoc]
    exact range_comp_le' _ _

theorem gam_on_union (s : Fin n) :
    (collapseUnion I (gPre d s)).ι ≫ barGamRes d I s =
      (collapseUnion I (gPre d s)).ι ≫ barGamRes d I s ≫ rigidRetrGL (I := gamI d I) {s} ∅ ≫
        zsec (I := gamI d I) {s} := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_)
  obtain ⟨b, hb⟩ := collapseUnion_le_preimage_gam d I s k z.2
  change (barGamRes d I s).app k z.1 =
    (zsec (I := gamI d I) {s}).app k ((rigidRetrGL (I := gamI d I) {s} ∅).app k ((barGamRes d I s).app k z.1))
  rw [← hb]
  exact (congrArg (fun y => (zsec (I := gamI d I) {s}).app k y)
    (congrArg (fun φ => φ.app k b) (zsec_proj (I := gamI d I) {s}))).symm

theorem quotGam_w (s : Fin n) :
    (collapseUnion I (gPre d s)).ι ≫ (barGamRes d I s ≫ quotMap (gamI d I) {s}) =
      unionRetr I (gPre d s) ≫ (baseGam d I ≫ quotSec (gamI d I) {s}) := by
  rw [← Category.assoc, gam_on_union]
  simp only [Category.assoc, zsec_quotMap, unionRetr]
  rw [reassoc_of% (barGamRes_proj d I s)]

/-- **The Γ map on the clause-(3) quotients** `Q_{I,T_s}(𝐦) ⟶ Q_{d(I),{s}}(𝐧)`. -/
def quotGam (s : Fin n) : rigidQuot I (gPre d s) ⟶ rigidQuot (gamI d I) {s} :=
  pushout.desc (barGamRes d I s ≫ quotMap (gamI d I) {s}) (baseGam d I ≫ quotSec (gamI d I) {s}) (quotGam_w d I s)

theorem quotMap_quotGam (s : Fin n) :
    quotMap I (gPre d s) ≫ quotGam d I s = barGamRes d I s ≫ quotMap (gamI d I) {s} := pushout.inl_desc _ _ _

theorem quotSec_quotGam (s : Fin n) :
    quotSec I (gPre d s) ≫ quotGam d I s = baseGam d I ≫ quotSec (gamI d I) {s} := pushout.inr_desc _ _ _

/-- **Projection square of the quotient Γ map.** -/
theorem quotGam_proj (s : Fin n) :
    quotGam d I s ≫ quotProj (gamI d I) {s} = quotProj I (gPre d s) ≫ baseGam d I := by
  refine pushout.hom_ext ?_ ?_
  · rw [reassoc_of% (quotMap_quotGam d I s), quotMap_proj, quotMap_proj_assoc, barGamRes_proj]
  · rw [reassoc_of% (quotSec_quotGam d I s), quotSec_proj, quotSec_proj_assoc, Category.comp_id]

/-! ### The singleton projection on the block `{s}` -/

theorem ds_single (s : Fin n) : ∀ u : Fin 1, (fun _ : Fin 1 => s) u ∈ ({s} : Finset (Fin n)) →
    u ∈ (Finset.univ : Finset (Fin 1)) := fun u _ => Finset.mem_univ u

/-- The singleton projection on the block `{s}`, `E_{d(I)}^{{s}}(𝐧) ⟶ E_{(j_s)}(𝟏)`. -/
abbrev barDsS (s : Fin n) := barPull (I := gamI d I) (e := fun _ : Fin 1 => s) (ds_single s)

theorem collapseUnion_le_preimage_ds (s : Fin n) :
    collapseUnion (gamI d I) {s} ≤
      (collapseUnion (pullI (gamI d I) fun _ : Fin 1 => s) Finset.univ).preimage (barDsS d I s) := by
  refine sup_le ?_ (iSup_le fun T => ?_)
  · refine range_le_preimage (zsec (I := gamI d I) {s}) (barDsS d I s) ?_ rfl
    rw [barPull_zsec]
    exact (range_comp_le' _ _).trans (le_collapseUnion_zsec _ _)
  · obtain ⟨T, hT⟩ := T
    obtain rfl : T = ∅ := Finset.ssubset_singleton_iff.1 hT.1
    refine range_le_preimage (rigidInclGL (I := gamI d I) hT.1.1) (barDsS d I s) ?_ rfl
    change SSet.Subcomplex.range (zsec (I := gamI d I) {s} ≫ barDsS d I s) ≤ _
    rw [barPull_zsec]
    exact (range_comp_le' _ _).trans (le_collapseUnion_zsec _ _)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
