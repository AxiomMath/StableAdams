module

public import StableAdams.Topology.FiberBundle.Join.SemidirectProduct
public import StableAdams.AlgebraicTopology.BarConstruction.Principal.Charts
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.AlgebraicTopology.BarConstruction.Principal.Augmentation
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The join bundles as principal bundles in the CGWH model

The bar–Borel bundles `E^J G → B^J G`, `E_N = (E^J G)^n → B_N = (B^J G)^n` (group `N = G^n`) and
`E_S = E_N ×ₖ E^J Σ_n → B_S` (group `S = G^n ⋊ Σ_n`) as instances of
`StableAdams.ArithmeticFractureSquare.Bar.PrincipalBundle` (CGWH total space, continuous right action out of the
`k`-product, principal charts covering the base), for a Hausdorff locally compact topological
group `G`, together with the equivariant bundle maps (`PrincipalBundle.Hom`) induced by a
continuous homomorphism `φ : G →* G'`.

The principal charts are the charts `chartB`, `chartN`, `phiS`, converted by the generic
constructor `chartOfHomeo`: a chart homeomorphism `χ : π⁻¹U ≃ₜ V × H` which is right
`H`-equivariant and whose first coordinate classifies fibres gives a principal chart, with
fibre coordinate `(χ e).2` and section obtained by descending `e ↦ χ⁻¹((χ e).1, 1)` along the
quotient map `π⁻¹U → U`.
-/

open Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest MulOpposite StableAdams.ArithmeticFractureSquare.TopJoin
  StableAdams.ArithmeticFractureSquare.ProductJoin StableAdams.ArithmeticFractureSquare.BorelGroups StableAdams.ArithmeticFractureSquare.Bar

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.BarBorel

/-! ### Generic constructors -/

section Generic

variable {E B H : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H] [Group H]

/-- A continuous right action of a Hausdorff locally compact topological group on a Hausdorff
`k`-space, as CGWH action data. -/
def contRightActionOf [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [T2Space E]
    [IsGeneratedBy tests.{u} E] (act : E → H → E) (h1 : ∀ e, act e 1 = e)
    (hm : ∀ e g h, act e (g * h) = act (act e g) h)
    (hc : Continuous fun p : E × H => act p.1 p.2) : ContRightAction E H where
  act := act
  act_one := h1
  act_mul := hm
  cgX := (isGeneratedBy_iff_uCompactlyGeneratedSpace E).1 inferInstance
  cgG := (cgwhGroup_of_locallyCompact H).1
  whX := fun _ f => (isCompact_range f.continuous).isClosed
  whG := (cgwhGroup_of_locallyCompact H).2.1
  continuous_mul := (cgwhGroup_of_locallyCompact H).2.2
  continuous_act := hc.comp continuous_kspace_val

variable {π : C(E, B)} {α : ContRightAction E H}

/-- A preimage point over `b ∈ U` for a surjective projection. -/
def preOf (hq : Function.Surjective π) (U : Set B) (b : U) : π ⁻¹' U :=
  ⟨Classical.choose (hq b.1), by
    show π _ ∈ U
    rw [Classical.choose_spec (hq b.1)]; exact b.2⟩

theorem π_preOf (hq : Function.Surjective π) (U : Set B) (b : U) : π (preOf hq U b).1 = b.1 :=
  Classical.choose_spec (hq b.1)

open Classical in
/-- **Principal chart from an equivariant chart homeomorphism.** -/
def chartOfHomeo (hπ : IsQuotientMap π) (hact : ∀ e h, π (α.act e h) = π e) (U : Set B)
    (hU : IsOpen U) {V : Type*} [TopologicalSpace V] (χ : (π ⁻¹' U) ≃ₜ V × H)
    (hχ : ∀ (e : π ⁻¹' U) (h : H),
      χ ⟨α.act e.1 h, show π _ ∈ U by rw [hact]; exact e.2⟩ = ((χ e).1, (χ e).2 * h))
    (hfst : ∀ e e' : π ⁻¹' U, (χ e).1 = (χ e').1 ↔ π e.1 = π e'.1) : PrincipalChart π α where
  U := U
  isOpen_U := hU
  sec b := (χ.symm ((χ (preOf hπ.surjective U b)).1, 1)).1
  continuous_sec := by
    have hq : IsQuotientMap (U.restrictPreimage π) := hπ.restrictPreimage_isOpen hU
    refine hq.continuous_iff.2 ?_
    have : (fun b : U => (χ.symm ((χ (preOf hπ.surjective U b)).1, 1)).1) ∘ U.restrictPreimage π =
        fun e => (χ.symm ((χ e).1, 1)).1 := by
      funext e
      have : (χ (preOf hπ.surjective U (U.restrictPreimage π e))).1 = (χ e).1 :=
        (hfst _ _).2 (π_preOf hπ.surjective U _)
      simp only [Function.comp_apply, this]
    rw [this]
    exact continuous_subtype_val.comp (χ.symm.continuous.comp
      ((continuous_fst.comp χ.continuous).prodMk continuous_const))
  π_sec b := by
    have h := (hfst (χ.symm ((χ (preOf hπ.surjective U b)).1, 1)) (preOf hπ.surjective U b)).1
      (by rw [Homeomorph.apply_symm_apply])
    rw [h, π_preOf]
  coord e := if he : π e ∈ U then (χ ⟨e, he⟩).2 else 1
  continuousOn_coord := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (π ⁻¹' U).domRestrict (fun e => if he : π e ∈ U then (χ ⟨e, he⟩).2 else 1) =
        fun e => (χ e).2 := by
      funext e; rw [domRestrict_apply, dite_eq_left (show π e.1 ∈ U from e.2)]
    rw [this]; exact continuous_snd.comp χ.continuous
  sec_act_coord e he := by
    set s := χ.symm ((χ (preOf hπ.surjective U ⟨π e, he⟩)).1, 1) with hs
    have h1 : χ s = ((χ ⟨e, he⟩).1, 1) := by
      rw [hs, Homeomorph.apply_symm_apply]
      congr 1
      exact (hfst _ _).2 (π_preOf hπ.surjective U _)
    have h2 := hχ s (χ ⟨e, he⟩).2
    rw [h1, one_mul] at h2
    rw [dite_eq_left he]
    exact congrArg Subtype.val (χ.injective h2)
  coord_sec_act b h := by
    set s := χ.symm ((χ (preOf hπ.surjective U b)).1, 1)
    have hmem : π (α.act s.1 h) ∈ U := by rw [hact]; exact s.2
    rw [dite_eq_left hmem, hχ s h, Homeomorph.apply_symm_apply, one_mul]

end Generic

/-! ### `E^J G → B^J G` -/

section Join

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G]

instance : IsGeneratedBy tests.{u} (EJ G) := isGeneratedBy_join
instance : IsGeneratedBy tests.{u} (BJ G) := isGeneratedBy_BJ
instance : T2Space (BJ G) := t2Space_BJ

/-- The right action of `G` on `E^J G` as CGWH action data. -/
def actJ : ContRightAction (EJ G) G :=
  contRightActionOf rightAct (fun e => by rw [rightAct, op_one, one_smul])
    (fun e g h => rightAct_mul e g h) continuous_rightAct

/-- The projection `E^J G → B^J G`. -/
def projJ : C(EJ G, BJ G) := ⟨projBJ, continuous_projBJ⟩

/-- **`E^J G → B^J G` is a locally trivial principal right `G`-bundle** (charts `chartB i`). -/
def bundleJ : PrincipalBundle (EJ G) (BJ G) G where
  π := projJ G
  α := actJ G
  π_act e h := projBJ_rightAct e h
  exists_chart b := by
    obtain ⟨i, hi⟩ := exists_mem_UB b
    refine ⟨chartOfHomeo (π := projJ G) (α := actJ G) isQuotientMap_projBJ
      (fun e h => projBJ_rightAct e h) (UB (G := G) i) (isOpen_UB i) (chartB i) ?_ ?_, hi⟩
    · intro e h
      refine Prod.ext (Subtype.ext (projBJ_rightAct e.1 h)) ?_
      change (labJ i ⟨rightAct e.1 h, _⟩)⁻¹ = (labJ i ⟨e.1, e.2⟩)⁻¹ * h
      rw [labJ_rightAct i _ e.2, mul_inv_rev, inv_inv]
    · intro e e'
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

@[simp] theorem bundleJ_π (z : EJ G) : (bundleJ G).π z = projBJ z := rfl
@[simp] theorem bundleJ_act (z : EJ G) (h : G) : (bundleJ G).α.act z h = rightAct z h := rfl

variable {G} {G' : Type u} [TopologicalSpace G'] [Group G'] [IsTopologicalGroup G'] [T2Space G']
  [LocallyCompactSpace G']

end Join

/-! ### `E_N → B_N` -/

/-! ### `E_S → B_S` -/

section Semidirect

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] (n : ℕ)

instance : T2Space (ES G n) := t2Space_ES
instance : IsGeneratedBy tests.{u} (ES G n) := isGeneratedBy_ES

variable {G n} {G' : Type u} [TopologicalSpace G'] [Group G'] [IsTopologicalGroup G'] [T2Space G']
  [LocallyCompactSpace G']

end Semidirect

end StableAdams.ArithmeticFractureSquare.BarBorel
