module

public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.CompactifiedRepresentation
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.CoordinateSphere
public import StableAdams.Topology.Algebra.UnitaryGroup.SphereAction
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pieces of the compactified representation

* `toPointMap α`: the map of action bars forgetting the space, equal to `bundleProj α`
  (`toPointMap_eq`).
* `isIso_homologyMap_toPoint`: for a contractible invariant subset `W`, the map
  `B(G, W) ⟶ B(G, *) = B_sing G` is a rational homology isomorphism.
* `csW ι = ℂ^ι ∖ 0 ⊆ CS ι` retracts `U(ι)`-equivariantly onto the unit sphere `S(ℂ^ι)`
  (`csWHomotopyEquiv`, `csWr_act`).
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification Matrix OnePoint

namespace StableAdams.ConnectiveComplexKTheory

/-! ### The map to the bar of the point action -/

section Comp

variable {G H K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SequentialSpace H]
  [T2Space H] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [SequentialSpace K]
  [T2Space K] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (α : ContRightAction X G) (β : ContRightAction Y H) (γ : ContRightAction Z K)

/-- The map to the bar of the point action, forgetting the space. -/
abbrev toPointMap : α.actionCat.singNerve ⟶ (pointAction G).actionCat.singNerve :=
  actMap α (pointAction G) (fun _ => PUnit.unit) continuous_const (MonoidHom.id G) continuous_id
    (fun _ _ => rfl)

theorem toPointMap_eq : toPointMap α = bundleProj α := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_)
  induction n using Opposite.rec with | op n =>
  obtain ⟨m⟩ := n
  exact bar_ext fun t => rfl

/-- **A contractible space collapses to the point** in the action bar, rationally. -/
theorem isIso_homologyMap_toPoint [ContractibleSpace X]
    [∀ p, UCompactlyGeneratedSpace.{0} (X × (Fin p → G))]
    [∀ p, UCompactlyGeneratedSpace.{0} (PUnit.{1} × (Fin p → G))] (N : ℕ) :
    IsIso (SSet.homologyMap (toPointMap α) ratCoeff N) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit' (X := X)
  have hq := quasiIso_actMap_of_homotopyEquiv α (pointAction G) (fun _ => PUnit.unit)
    continuous_const (fun _ _ => rfl) e (fun _ => Subsingleton.elim _ _)
  have : QuasiIsoAt (SSet.chainComplexMap (toPointMap α) ratCoeff) N := (quasiIso_iff _).1 hq N
  exact (quasiIsoAt_iff_isIso_homologyMap _ N).mp this

end Comp

/-! ### The punctured `ℂ^ι` and the unit sphere -/

section Punctured

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `ℂ^ι ≃ₜ {x ≠ ∞}`. -/
def coeHomeo (ι : Type) [Fintype ι] : (ι → ℂ) ≃ₜ Set.range ((↑) : (ι → ℂ) → CS ι) :=
  OnePoint.isOpenEmbedding_coe.toIsEmbedding.toHomeomorph

/-- `{x ≠ ∞} ∩ {x ≠ 0}`. -/
abbrev csW (ι : Type) [Fintype ι] : Set (CS ι) := csV0 ι ∩ csVinf ι

theorem mem_range_of_csW (w : csW ι) : w.1 ∈ Set.range ((↑) : (ι → ℂ) → CS ι) :=
  OnePoint.ne_infty_iff_exists.1 w.2.1

/-- The vector of a point of `csW`. -/
def csWvec (w : csW ι) : ι → ℂ := (coeHomeo ι).symm ⟨w.1, mem_range_of_csW w⟩

theorem coe_csWvec (w : csW ι) : ((csWvec w : ι → ℂ) : CS ι) = w.1 := by
  have := congrArg Subtype.val ((coeHomeo ι).apply_symm_apply ⟨w.1, mem_range_of_csW w⟩)
  exact this

theorem continuous_csWvec : Continuous (csWvec (ι := ι)) :=
  (coeHomeo ι).symm.continuous.comp (continuous_subtype_val.subtype_mk _)

theorem csWvec_ne_zero (w : csW ι) : csWvec w ≠ 0 := fun h => w.2.2 (by
  rw [← coe_csWvec w, h]; rfl)

theorem csWvec_coe {v : ι → ℂ} (h : ((v : ι → ℂ) : CS ι) ∈ csW ι) : csWvec ⟨_, h⟩ = v :=
  OnePoint.coe_injective (coe_csWvec ⟨_, h⟩)

theorem hip_eq_nsq (x : ι → ℂ) : hip x x = ((nsq x : ℝ) : ℂ) := hip_self_eq_sum x

/-- The radial retraction `csW → S(ℂ^ι)`. -/
def csWr (w : csW ι) : USphere ι :=
  ⟨nrm (csWvec w), by rw [hip_eq_nsq, nsq_nrm (csWvec_ne_zero w)]; simp⟩

theorem continuous_csWr : Continuous (csWr (ι := ι)) :=
  (continuous_nrm_comp continuous_csWvec csWvec_ne_zero).subtype_mk _

theorem nsq_of_usphere (y : USphere ι) : nsq y.1 = 1 := by
  have h := y.2
  rw [hip_eq_nsq] at h
  exact_mod_cast h

theorem usphere_ne_zero (y : USphere ι) : y.1 ≠ 0 := fun h => by
  have := nsq_of_usphere y
  rw [h, (nsq_eq_zero_iff _).2 rfl] at this
  exact zero_ne_one this

theorem coe_usphere_mem (y : USphere ι) : ((y.1 : ι → ℂ) : CS ι) ∈ csW ι :=
  ⟨OnePoint.coe_ne_infty _, fun h => usphere_ne_zero y (OnePoint.coe_injective h)⟩

/-- The inclusion `S(ℂ^ι) → csW`. -/
def csWi (y : USphere ι) : csW ι := ⟨(y.1 : CS ι), coe_usphere_mem y⟩

theorem continuous_csWi : Continuous (csWi (ι := ι)) :=
  (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _

/-- The coefficient of the straight-line deformation. -/
def csWc (p : unitInterval × csW ι) : ℝ :=
  (1 - (p.1 : ℝ)) + (p.1 : ℝ) * (Real.sqrt (nsq (csWvec p.2)))⁻¹

theorem csWc_pos (p : unitInterval × csW ι) : 0 < csWc p := by
  have h1 := inv_pos.2 (Real.sqrt_pos.2 (nsq_pos (csWvec_ne_zero p.2)))
  have h0 := p.1.2.1
  have h2 := p.1.2.2
  unfold csWc
  rcases eq_or_lt_of_le h2 with h | h
  · rw [h]; linarith
  · nlinarith [mul_nonneg h0 h1.le]

/-- The deformed vector. -/
def csWv (p : unitInterval × csW ι) : ι → ℂ := ((csWc p : ℝ) : ℂ) • csWvec p.2

theorem csWv_ne_zero (p : unitInterval × csW ι) : csWv p ≠ 0 := fun h =>
  csWvec_ne_zero p.2 ((smul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 (csWc_pos p).ne'))

/-- The straight-line deformation of `csW` onto the sphere. -/
def csWH (p : unitInterval × csW ι) : csW ι :=
  ⟨((csWv p : ι → ℂ) : CS ι), OnePoint.coe_ne_infty _, fun h =>
    csWv_ne_zero p (OnePoint.coe_injective h)⟩

theorem continuous_csWH : Continuous (csWH (ι := ι)) := by
  refine Continuous.subtype_mk (OnePoint.continuous_coe.comp ?_) _
  have hv := continuous_csWvec.comp (continuous_snd (X := unitInterval) (Y := csW ι))
  have hs : Continuous fun p : unitInterval × csW ι => (Real.sqrt (nsq (csWvec p.2)))⁻¹ :=
    (Real.continuous_sqrt.comp (continuous_nsq.comp hv)).inv₀ fun p =>
      (Real.sqrt_pos.2 (nsq_pos (csWvec_ne_zero p.2))).ne'
  have ht : Continuous fun p : unitInterval × csW ι => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact (Complex.continuous_ofReal.comp ((continuous_const.sub ht).add (ht.mul hs))).smul hv

/-- **`csW ≃ₕ S(ℂ^ι)`** by the radial retraction. -/
def csWHomotopyEquiv (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContinuousMap.HomotopyEquiv (csW ι) (USphere ι) :=
  heOfRetraction ⟨csWr, continuous_csWr⟩ ⟨csWi, continuous_csWi⟩
    (fun y => Subtype.ext (by
      change nrm (csWvec (csWi y)) = y.1
      rw [csWi, csWvec_coe, nrm_of_nsq (nsq_of_usphere y)]))
    csWH continuous_csWH
    (fun w => Subtype.ext (by
      change ((csWv (0, w) : ι → ℂ) : CS ι) = w.1
      rw [← coe_csWvec w, csWv, csWc]
      simp))
    (fun w => Subtype.ext (by
      change ((csWv (1, w) : ι → ℂ) : CS ι) = ((nrm (csWvec w) : ι → ℂ) : CS ι)
      rw [csWv, csWc, nrm]
      simp))

end Punctured

/-! ### Invariance and equivariance -/

section Equivariance

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X]

/-- The complement of a fixed point is invariant. -/
theorem isInvariant_compl_fixed (α : ContRightAction X G) {p : X} (hp : ∀ g, α.act p g = p) :
    IsInvariant α ({p}ᶜ : Set X) := fun x g hx h => hx (by
  have h' : α.act (α.act x g) g⁻¹ = α.act p g⁻¹ := by rw [show α.act x g = p from h]
  rw [← α.act_mul, mul_inv_cancel, α.act_one, hp] at h'
  exact h')

end Equivariance

section Cover

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [SequentialSpace H] [T2Space H] (ρ : H →* MatGL ι) (hρ : Continuous ρ)

theorem isInvariant_csV0 : IsInvariant (csAction ρ hρ) (csV0 ι) :=
  isInvariant_compl_fixed _ (csAct_infty ρ hρ)

theorem isInvariant_csVinf : IsInvariant (csAction ρ hρ) (csVinf ι) :=
  isInvariant_compl_fixed _ (csAct_zero ρ hρ)

theorem isInvariant_csW : IsInvariant (csAction ρ hρ) (csW ι) :=
  isInvariant_inter _ (isInvariant_csV0 ρ hρ) (isInvariant_csVinf ρ hρ)

end Cover

section UEquiv

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem nsq_mulVec_unitary {A : Matrix ι ι ℂ} (hA : A ∈ unitary (Matrix ι ι ℂ)) (v : ι → ℂ) :
    nsq (A *ᵥ v) = nsq v := by
  have h := hip_mulVec_unitary hA v v
  rw [hip_eq_nsq, hip_eq_nsq] at h
  exact_mod_cast h

theorem nrm_mulVec_unitary {A : Matrix ι ι ℂ} (hA : A ∈ unitary (Matrix ι ι ℂ)) (v : ι → ℂ) :
    nrm (A *ᵥ v) = A *ᵥ nrm v := by
  rw [nrm, nrm, nsq_mulVec_unitary hA, mulVec_smul]

/-- The action of `U(ι)` restricted to `csW`. -/
abbrev csWU (ι : Type) [Fintype ι] [DecidableEq ι] : ContRightAction (csW ι) (UG ι) :=
  restrAction (csU ι) csU_continuous (csW ι) (isInvariant_csW _ _)

theorem csWr_act (w : csW ι) (g : UG ι) :
    csWr ((csWU ι).act w g) = (sphereAction (ι := ι)).act (csWr w) g := by
  apply Subtype.ext
  change nrm (csWvec ⟨compactAct (uRho ι g)⁻¹ w.1, _⟩) = star (g : Matrix ι ι ℂ) *ᵥ nrm (csWvec w)
  have hw : compactAct (uRho ι g)⁻¹ w.1 =
      (((star (g : Matrix ι ι ℂ) *ᵥ csWvec w : ι → ℂ)) : CS ι) := by
    conv_lhs => rw [← coe_csWvec w]
    rfl
  simp only [hw]
  rw [csWvec_coe, nrm_mulVec_unitary (Unitary.star_mem g.2)]

end UEquiv

end StableAdams.ConnectiveComplexKTheory
