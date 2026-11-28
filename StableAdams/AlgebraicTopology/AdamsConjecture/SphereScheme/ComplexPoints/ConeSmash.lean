module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.IntervalCone
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.SpherePowerPoints
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.DegreewiseSmash
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic positive sphere powers as degreewise cone smashes

* `smashSumHomeo`: for a finite nonempty family of locally compact Hausdorff `Yⱼ`, the `k`-product
  smash of the based sums `* ⊔ Yⱼ` is `* ⊔ ∏ⱼ Yⱼ` (the fat wedge is clopen); the basepoint is `.inl ()`
  and `smashOf (inr ∘ y) ↦ .inr y`.
* `EConeIso m : (gradedE SpecC (m+1)).ptSimp ≅ coneSmash (fun _ : Fin (m+1) => punctIncl 1)` and
  `SPowConeIso m : (gradedS SpecC (m+1)).ptSimp ≅ coneSmash (fun _ : Fin (m+1) => sTerm)`, natural
  in all simplicial operators; a coordinate tuple `y` goes to `smashOf (inr ∘ κ ∘ y)`.
* `zgP`, `zhP`, `zSquareP`: the collapse square `(id_{ℂ∖0}, terminal_ℂ)` in every factor.

Only positive ranks: the paper's grade-zero `B` and the ordinary empty smash `B ⊔ B` are separate.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial Topology
  StableAdams.ArithmeticFractureSquare.CompactTest

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

/-! ### The smash of based sums -/

/-- Generic support: a sum of weakly locally compact spaces is weakly locally compact. -/
instance wlcSum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [WeaklyLocallyCompactSpace X]
    [WeaklyLocallyCompactSpace Y] : WeaklyLocallyCompactSpace (X ⊕ Y) where
  exists_compact_mem_nhds := by
    rintro (x | y)
    · obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
      exact ⟨Sum.inl '' K, hK.image continuous_inl,
        (IsOpenEmbedding.inl (X := X) (Y := Y)).map_nhds_eq x ▸ Filter.image_mem_map hKx⟩
    · obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds y
      exact ⟨Sum.inr '' K, hK.image continuous_inr,
        (IsOpenEmbedding.inr (X := X) (Y := Y)).map_nhds_eq y ▸ Filter.image_mem_map hKx⟩

lemma sum_elim_getRight {α β : Type*} (c : β) (x : α ⊕ β) (hx : x.isRight) :
    Sum.elim (fun _ => c) id x = x.getRight hx := by
  rcases x with a | b
  · simp at hx
  · rfl

lemma inr_getRight' {α β : Type*} (x : α ⊕ β) (hx : x.isRight) : Sum.inr (x.getRight hx) = x := by
  rcases x with a | b
  · simp at hx
  · rfl

section smashSum

variable {ι : Type} [Fintype ι] [Nonempty ι] (Y : ι → Type) [∀ j, TopologicalSpace (Y j)]
  [∀ j, WeaklyLocallyCompactSpace (Y j)] [∀ j, T2Space (Y j)]

/-- The tuples with no basepoint coordinate. -/
def allRight : Set (∀ j, Unit ⊕ Y j) := {p | ∀ j, (p j).isRight}

lemma isOpen_allRight : IsOpen (allRight Y) := by
  have : allRight Y = ⋂ j, (fun p : ∀ j, Unit ⊕ Y j => p j) ⁻¹' Set.range Sum.inr := by
    ext p
    simp only [allRight, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_range]
    refine forall_congr' fun j => ?_
    rcases p j with a | b <;> simp
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_range_inr.preimage (continuous_apply j)

variable {Y}

/-- Collapse the tuples with a basepoint coordinate. -/
def sumColl (p : ∀ j, Unit ⊕ Y j) : Unit ⊕ ∀ j, Y j :=
  if h : ∀ j, (p j).isRight then Sum.inr fun j => (p j).getRight (h j) else Sum.inl ()

lemma sumColl_inr (y : ∀ j, Y j) : sumColl (fun j => Sum.inr (y j)) = Sum.inr y := by
  simp [sumColl]

lemma sumColl_of_inl {p : ∀ j, Unit ⊕ Y j} {j : ι} (h : p j = Sum.inl ()) : sumColl p = Sum.inl () := by
  rw [sumColl, dite_eq_right]
  intro hp
  have := hp j
  rw [h] at this
  simp at this

lemma continuous_sumColl : Continuous (sumColl (Y := Y)) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : ∀ j, (p j).isRight
  · let y : ∀ j, Y j := fun j => (p j).getRight (hp j)
    have hc : Continuous fun q : ∀ j, Unit ⊕ Y j => (Sum.inr fun j => Sum.elim (fun _ => y j) id (q j) :
        Unit ⊕ ∀ j, Y j) :=
      continuous_inr.comp (continuous_pi fun j =>
        (Continuous.sumElim continuous_const continuous_id).comp (continuous_apply j))
    refine hc.continuousAt.congr ?_
    filter_upwards [(isOpen_allRight Y).mem_nhds hp] with q hq
    show _ = sumColl q
    rw [sumColl, dite_eq_left (show ∀ j, (q j).isRight = true from hq)]
    congr 1
    funext j
    exact sum_elim_getRight _ _ _
  · have hpw : p ∈ (allRight Y)ᶜ := hp
    have hcl : IsOpen (allRight Y)ᶜ := by
      have : (allRight Y)ᶜ = ⋃ j, (fun q : ∀ j, Unit ⊕ Y j => q j) ⁻¹' Set.range Sum.inl := by
        ext q
        simp only [allRight, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion,
          Set.mem_preimage, Set.mem_range]
        refine exists_congr fun j => ?_
        rcases q j with ⟨⟩ | v <;> simp
      rw [this]
      exact isOpen_iUnion fun j => isOpen_range_inl.preimage (continuous_apply j)
    refine (continuous_const (y := (Sum.inl () : Unit ⊕ ∀ j, Y j))).continuousAt.congr ?_
    filter_upwards [hcl.mem_nhds hpw] with q hq
    show _ = sumColl q
    rw [sumColl, dite_eq_right (show ¬ ∀ j, (q j).isRight = true from hq)]

instance : IsGeneratedBy tests.{0} (∀ j, Unit ⊕ Y j) := isGeneratedBy_of_locallyCompact _

variable (Y)

/-- The smash forward map. -/
def smashSumFwd : C(StableAdams.SimplicialSpaceRealization.KSmash (fun j => Unit ⊕ Y j) fun _ => Sum.inl (), Unit ⊕ ∀ j, Y j) :=
  ⟨Quot.lift (fun p => sumColl (WithGeneratedByTopology.equiv p)) (fun p q h => by
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
      rw [sumColl_of_inl hi, sumColl_of_inl hj]),
    continuous_quot_lift _ (continuous_sumColl.comp
      (WithGeneratedByTopology.continuous_equiv (X := tests.{0})))⟩

/-- The smash backward map. -/
def smashSumBwd : C(Unit ⊕ ∀ j, Y j, StableAdams.SimplicialSpaceRealization.KSmash (fun j => Unit ⊕ Y j) fun _ => Sum.inl ()) :=
  ⟨Sum.elim (fun _ => StableAdams.SimplicialSpaceRealization.smashBase _ _) fun y => StableAdams.SimplicialSpaceRealization.smashOf fun j => Sum.inr (y j),
    continuous_sum_dom.2 ⟨continuous_const,
      StableAdams.SimplicialSpaceRealization.smashMk.continuous.comp ((IsGeneratedBy.homeomorph (X := tests.{0})).symm.continuous.comp
        (continuous_pi fun j => continuous_inr.comp (continuous_apply j)))⟩⟩

lemma smashSumFwd_smashOf (x : ∀ j, Unit ⊕ Y j) :
    smashSumFwd Y (StableAdams.SimplicialSpaceRealization.smashOf x) = sumColl x := rfl

/-- Generic support: `⋀ⱼ (* ⊔ Yⱼ) ≃ₜ * ⊔ ∏ⱼ Yⱼ` for finitely many locally compact Hausdorff `Yⱼ`. -/
def smashSumHomeo : (StableAdams.SimplicialSpaceRealization.KSmash (fun j => Unit ⊕ Y j) fun _ => Sum.inl ()) ≃ₜ Unit ⊕ ∀ j, Y j where
  toFun := smashSumFwd Y
  invFun := smashSumBwd Y
  left_inv d := by
    obtain ⟨x, rfl⟩ := StableAdams.SimplicialSpaceRealization.smashOf_surjective d
    rw [smashSumFwd_smashOf]
    by_cases hx : ∀ j, (x j).isRight
    · rw [sumColl, dite_eq_left hx]
      show StableAdams.SimplicialSpaceRealization.smashOf _ = _
      congr 1
      funext j
      exact inr_getRight' _ _
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      have hj' : x j = Sum.inl () := by
        rcases hxj : x j with ⟨⟩ | v
        · rfl
        · rw [hxj] at hj; simp at hj
      rw [sumColl_of_inl hj']
      exact (StableAdams.SimplicialSpaceRealization.smashOf_of_mem hj').symm
  right_inv c := by
    rcases c with ⟨⟩ | y
    · show sumColl (fun _ => Sum.inl ()) = _
      exact sumColl_of_inl (j := Classical.arbitrary ι) rfl
    · exact sumColl_inr y

variable {Y}

@[simp] lemma smashSumHomeo_symm_inl : (smashSumHomeo Y).symm (Sum.inl ()) = StableAdams.SimplicialSpaceRealization.smashBase _ _ := rfl

@[simp] lemma smashSumHomeo_symm_inr (y : ∀ j, Y j) :
    (smashSumHomeo Y).symm (Sum.inr y) = StableAdams.SimplicialSpaceRealization.smashOf fun j => Sum.inr (y j) := rfl

end smashSum

/-! ### Coordinates of the complements as cone points -/

variable {s r : SimplexCategory}

/-- `D¹` complement coordinates as the non-base cone coordinates. -/
def dKappa (s : SimplexCategory) :
    DCompl 1 s ≃ₜ (Fin 1 → ℂ) ⊕ (StableAdams.SimplicialSpaceRealization.Lab s × Upunct 1) :=
  Homeomorph.sumCongr (Homeomorph.refl _) (Homeomorph.prodCongr (labHomeo s) (Homeomorph.refl _))

/-- `S` complement coordinates as the non-base cone coordinates. -/
def sKappa (s : SimplexCategory) : SCompl s ≃ₜ Unit ⊕ (StableAdams.SimplicialSpaceRealization.Lab s × Upunct 1) :=
  Homeomorph.sumCongr (Homeomorph.refl _) (Homeomorph.prodCongr (labHomeo s) (Homeomorph.refl _))

lemma DPtHomeo_DOp_inr (θ : r ⟶ s) (c : DCompl 1 s) :
    DOp θ ((DPtHomeo 1 s).symm (Sum.inr c)) = (DPtHomeo 1 r).symm (dComplOp θ c) := by
  refine (DPtHomeo 1 r).eq_symm_apply.mpr ?_
  rw [← dComplOp_spec, DPtHomeo_eq, DPtHomeo_symm_inr]
  rfl

lemma SPtHomeo_SOp_inr (θ : r ⟶ s) (c : SCompl s) :
    SOp θ ((SPtHomeo s).symm (Sum.inr c)) = (SPtHomeo r).symm (sComplOp θ c) := by
  refine (SPtHomeo r).eq_symm_apply.mpr ?_
  rw [← sComplOp_spec, SPtHomeo_eq, SPtHomeo_symm_inr]

/-- The cone operator on a non-base coordinate is the analytic complement operator. -/
theorem coneMapFun_dKappa (θ : r ⟶ s) (c : DCompl 1 s) :
    StableAdams.SimplicialSpaceRealization.coneMapFun (punctIncl 1) θ (Sum.inr (dKappa s c)) = Sum.map id (dKappa r) (dComplOp θ c) := by
  have h1 : (Sum.inr (dKappa s c) : StableAdams.SimplicialSpaceRealization.ConePt (U := Upunct 1) (A := Fin 1 → ℂ) s) =
      DConeHomeo 1 s ((DPtHomeo 1 s).symm (Sum.inr c)) := by
    rw [DConeHomeo_symm]; rcases c with a | ⟨l, v⟩ <;> rfl
  rw [h1, ← DConeHomeo_natural]
  show DConeHomeo 1 r (DOp θ _) = _
  rw [DPtHomeo_DOp_inr, DConeHomeo_symm]
  rcases dComplOp θ c with ⟨⟩ | a | ⟨l, v⟩ <;> rfl

theorem coneMapFun_sKappa (θ : r ⟶ s) (c : SCompl s) :
    StableAdams.SimplicialSpaceRealization.coneMapFun sTerm θ (Sum.inr (sKappa s c)) = Sum.map id (sKappa r) (sComplOp θ c) := by
  have h1 : (Sum.inr (sKappa s c) : StableAdams.SimplicialSpaceRealization.ConePt (U := Upunct 1) (A := Unit) s) =
      SConeHomeo s ((SPtHomeo s).symm (Sum.inr c)) := by
    rw [SConeHomeo_symm]; rcases c with ⟨⟩ | ⟨l, v⟩ <;> rfl
  rw [h1, ← SConeHomeo_natural]
  show SConeHomeo r (SOp θ _) = _
  rw [SPtHomeo_SOp_inr, SConeHomeo_symm]
  rcases sComplOp θ c with ⟨⟩ | ⟨⟩ | ⟨l, v⟩ <;> rfl

/-! ### `E^{m+1}` -/

variable (m : ℕ)

/-- The factor family `ℂ ∖ 0 ↪ ℂ` of `E^{m+1}`. -/
abbrev eFam : ∀ _ : Fin (m + 1), C(Upunct 1, Fin 1 → ℂ) := fun _ => punctIncl 1

/-- The factor family `ℂ ∖ 0 ⟶ *` of `S^{m+1}`. -/
abbrev sFam : ∀ _ : Fin (m + 1), C(Upunct 1, Unit) := fun _ => sTerm

instance (s : SimplexCategory) : DiscreteTopology (StableAdams.SimplicialSpaceRealization.Lab s) := inferInstance

instance (i : ℕ) : LocallyCompactSpace (Upunct i) := isOpen_compl_singleton.locallyCompactSpace

instance (s : SimplexCategory) : LocallyCompactSpace (StableAdams.SimplicialSpaceRealization.Lab s) := inferInstance

/-- Degreewise: `P(E^{m+1}_s) ≃ₜ ⋀_{j ≤ m} C(ℂ∖0 ↪ ℂ)_s`. -/
def EConeHomeo (s : SimplexCategory) :
    (gradedE SpecC (m + 1)).ptSimp.obj (op s) ≃ₜ
      StableAdams.SimplicialSpaceRealization.DPt (U := fun _ : Fin (m + 1) => Upunct 1) (A := fun _ => Fin 1 → ℂ) s :=
  (EPowHomeo s m).trans ((Homeomorph.sumCongr (Homeomorph.refl Unit)
    (Homeomorph.piCongrRight fun _ => dKappa s)).trans
      (smashSumHomeo fun _ : Fin (m + 1) => (Fin 1 → ℂ) ⊕ (StableAdams.SimplicialSpaceRealization.Lab s × Upunct 1)).symm)

/-- Degreewise: `P(S^{m+1}_s) ≃ₜ ⋀_{j ≤ m} C(ℂ∖0 ⟶ *)_s`. -/
def SPowConeHomeo (s : SimplexCategory) :
    (gradedS SpecC (m + 1)).ptSimp.obj (op s) ≃ₜ
      StableAdams.SimplicialSpaceRealization.DPt (U := fun _ : Fin (m + 1) => Upunct 1) (A := fun _ => Unit) s :=
  (SPowHomeo s m).trans ((Homeomorph.sumCongr (Homeomorph.refl Unit)
    (Homeomorph.piCongrRight fun _ => sKappa s)).trans
      (smashSumHomeo fun _ : Fin (m + 1) => Unit ⊕ (StableAdams.SimplicialSpaceRealization.Lab s × Upunct 1)).symm)

variable {m}

lemma EConeHomeo_base (s : SimplexCategory) :
    EConeHomeo m s ((EPowHomeo s m).symm (Sum.inl ())) = StableAdams.SimplicialSpaceRealization.smashBase _ _ := by
  show (smashSumHomeo fun _ : Fin (m + 1) => (Fin 1 → ℂ) ⊕ (StableAdams.SimplicialSpaceRealization.Lab s × Upunct 1)).symm
    (Sum.map id _ (EPowHomeo s m ((EPowHomeo s m).symm _))) = _
  rw [Homeomorph.apply_symm_apply]; rfl

lemma EConeHomeo_tuple (s : SimplexCategory) (y : Fin (m + 1) → DCompl 1 s) :
    EConeHomeo m s ((EPowHomeo s m).symm (Sum.inr y)) =
      StableAdams.SimplicialSpaceRealization.smashOf fun j => Sum.inr (dKappa s (y j)) := by
  show (smashSumHomeo fun _ : Fin (m + 1) => (Fin 1 → ℂ) ⊕ (StableAdams.SimplicialSpaceRealization.Lab s × Upunct 1)).symm
    (Sum.map id _ (EPowHomeo s m ((EPowHomeo s m).symm _))) = _
  rw [Homeomorph.apply_symm_apply]; rfl

lemma SPowConeHomeo_base (s : SimplexCategory) :
    SPowConeHomeo m s ((SPowHomeo s m).symm (Sum.inl ())) = StableAdams.SimplicialSpaceRealization.smashBase _ _ := by
  show (smashSumHomeo fun _ : Fin (m + 1) => Unit ⊕ (StableAdams.SimplicialSpaceRealization.Lab s × Upunct 1)).symm
    (Sum.map id _ (SPowHomeo s m ((SPowHomeo s m).symm _))) = _
  rw [Homeomorph.apply_symm_apply]; rfl

lemma SPowConeHomeo_tuple (s : SimplexCategory) (y : Fin (m + 1) → SCompl s) :
    SPowConeHomeo m s ((SPowHomeo s m).symm (Sum.inr y)) =
      StableAdams.SimplicialSpaceRealization.smashOf fun j => Sum.inr (sKappa s (y j)) := by
  show (smashSumHomeo fun _ : Fin (m + 1) => Unit ⊕ (StableAdams.SimplicialSpaceRealization.Lab s × Upunct 1)).symm
    (Sum.map id _ (SPowHomeo s m ((SPowHomeo s m).symm _))) = _
  rw [Homeomorph.apply_symm_apply]; rfl

lemma eq_inl_of_not_inr {β : Type*} (x : Unit ⊕ β) (h : ¬ ∃ w, x = Sum.inr w) : x = Sum.inl () := by
  rcases x with ⟨⟩ | w
  · rfl
  · exact absurd ⟨w, rfl⟩ h

/-- Positive powers of `E`, naturality. -/
theorem EConeHomeo_natural (θ : r ⟶ s) (x : (gradedE SpecC (m + 1)).ptSimp.obj (op s)) :
    EConeHomeo m r (EOp θ m x) = StableAdams.SimplicialSpaceRealization.dMap (eFam m) θ (EConeHomeo m s x) := by
  obtain ⟨p, rfl⟩ := (EPowHomeo s m).symm.surjective x
  rcases p with ⟨⟩ | y
  · rw [show EOp θ m ((EPowHomeo s m).symm (Sum.inl ())) = (EPowHomeo r m).symm (Sum.inl ()) from
      (EPowHomeo r m).eq_symm_apply.mpr (EPow_op_base θ m), EConeHomeo_base, EConeHomeo_base]
    rfl
  · rw [EConeHomeo_tuple, StableAdams.SimplicialSpaceRealization.dMap_smashOf]
    simp only [coneMapFun_dKappa]
    by_cases hall : ∀ j, ∃ w, dComplOp θ (y j) = Sum.inr w
    · choose w hw using hall
      rw [show EOp θ m ((EPowHomeo s m).symm (Sum.inr y)) = (EPowHomeo r m).symm (Sum.inr w) from
        (EPowHomeo r m).eq_symm_apply.mpr (EPow_op_survive θ m y w hw), EConeHomeo_tuple]
      congr 1
      funext j
      rw [hw]; rfl
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hj' : dComplOp θ (y j) = Sum.inl () := eq_inl_of_not_inr _ (by push Not; exact hj)
      rw [show EOp θ m ((EPowHomeo s m).symm (Sum.inr y)) = (EPowHomeo r m).symm (Sum.inl ()) from
        (EPowHomeo r m).eq_symm_apply.mpr (EPow_op_collapse θ m y j hj'), EConeHomeo_base]
      refine (StableAdams.SimplicialSpaceRealization.smashOf_of_mem (j := j) ?_).symm
      rw [hj']; rfl

/-- Positive powers of `S`, naturality. -/
theorem SPowConeHomeo_natural (θ : r ⟶ s) (x : (gradedS SpecC (m + 1)).ptSimp.obj (op s)) :
    SPowConeHomeo m r (SPowOp θ m x) = StableAdams.SimplicialSpaceRealization.dMap (sFam m) θ (SPowConeHomeo m s x) := by
  obtain ⟨p, rfl⟩ := (SPowHomeo s m).symm.surjective x
  rcases p with ⟨⟩ | y
  · rw [show SPowOp θ m ((SPowHomeo s m).symm (Sum.inl ())) = (SPowHomeo r m).symm (Sum.inl ()) from
      (SPowHomeo r m).eq_symm_apply.mpr (SPow_op_base θ m), SPowConeHomeo_base, SPowConeHomeo_base]
    rfl
  · rw [SPowConeHomeo_tuple, StableAdams.SimplicialSpaceRealization.dMap_smashOf]
    simp only [coneMapFun_sKappa]
    by_cases hall : ∀ j, ∃ w, sComplOp θ (y j) = Sum.inr w
    · choose w hw using hall
      rw [show SPowOp θ m ((SPowHomeo s m).symm (Sum.inr y)) = (SPowHomeo r m).symm (Sum.inr w) from
        (SPowHomeo r m).eq_symm_apply.mpr (SPow_op_survive θ m y w hw), SPowConeHomeo_tuple]
      congr 1
      funext j
      rw [hw]; rfl
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hj' : sComplOp θ (y j) = Sum.inl () := eq_inl_of_not_inr _ (by push Not; exact hj)
      rw [show SPowOp θ m ((SPowHomeo s m).symm (Sum.inr y)) = (SPowHomeo r m).symm (Sum.inl ()) from
        (SPowHomeo r m).eq_symm_apply.mpr (SPow_op_collapse θ m y j hj'), SPowConeHomeo_base]
      refine (StableAdams.SimplicialSpaceRealization.smashOf_of_mem (j := j) ?_).symm
      rw [hj']; rfl

variable (m)

/-- Analytic `E^{m+1}`: the actual analytic
points of the positive power `E^{m+1}` are naturally the degreewise smash of `m + 1`
copies of the cone `C(ℂ ∖ 0 ↪ ℂ)`. -/
def EConeIso : (gradedE SpecC (m + 1)).ptSimp ≅ StableAdams.SimplicialSpaceRealization.coneSmash (eFam m) :=
  NatIso.ofComponents (fun s => TopCat.isoOfHomeo (EConeHomeo m s.unop)) fun {s r} θ => by
    ext x
    exact EConeHomeo_natural θ.unop x

/-- Analytic `S^{m+1}`. -/
def SPowConeIso : (gradedS SpecC (m + 1)).ptSimp ≅ StableAdams.SimplicialSpaceRealization.coneSmash (sFam m) :=
  NatIso.ofComponents (fun s => TopCat.isoOfHomeo (SPowConeHomeo m s.unop)) fun {s r} θ => by
    ext x
    exact SPowConeHomeo_natural θ.unop x

lemma EConeIso_hom_app (s : SimplexCategory) (x : (gradedE SpecC (m + 1)).ptSimp.obj (op s)) :
    (EConeIso m).hom.app (op s) x = EConeHomeo m s x := rfl

lemma SPowConeIso_hom_app (s : SimplexCategory) (x : (gradedS SpecC (m + 1)).ptSimp.obj (op s)) :
    (SPowConeIso m).hom.app (op s) x = SPowConeHomeo m s x := rfl

/-! ### The collapse square in every factor -/

/-- The collapse square, in every factor. -/
abbrev zgP : ∀ _ : Fin (m + 1), C(Upunct 1, Upunct 1) := fun _ => ContinuousMap.id _
abbrev zhP : ∀ _ : Fin (m + 1), C(Fin 1 → ℂ, Unit) := fun _ => ContinuousMap.const _ ()

lemma zSquareP : ∀ (j : Fin (m + 1)) (x : Upunct 1), zhP m j (punctIncl 1 x) = sTerm (zgP m j x) :=
  fun _ _ => rfl

end

end StableAdams.AlgebraicPermutativeCategories
