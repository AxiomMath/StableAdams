module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LevelTransport.Continuous
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.ArrowUnitaryComposition
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Level.ArrowHomeomorph
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LevelTransport.Composition
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LevelTransport.Stabilization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level transport as a continuous, functorial arrow map into `𝒰`

For a target level `k`, a telescope arrow `f : (m, n) → (M, N)` is sent to the arrow of `𝒰`
`transportArr k f = ⟨M + (k − N), u⟩` with `valU u = ctV (shiftV f k)` (the `uMorS` convention):

* **`valU_transportArr`**;
* **`continuous_transportArr`**: it is continuous (sigma index `M + (k − N)` is locally constant; on each fibre the
  unitary is built continuously from `continuous_shiftV`);
* **`transportArr_comp`**: for composable telescope arrows and `k ≥ N'` it is a functor:
  `transportArr (g ∘ f) = compU (transportArr f) (transportArr g)`;
* **`transportArr_sId`**: identities go to identities of `𝒰`.
-/

noncomputable section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-- **The transported arrow of `𝒰`.** -/
def transportArr (k : ℕ) (f : TelArrSub) : UMor := ⟨f.1.M + (k - f.1.N), star (shiftUnit f.1 f.2 k)⟩

theorem valU_transportArr (k : ℕ) (f : TelArrSub) : valU (transportArr k f).2 = ctV (shiftV f.1 k) := by
  change valU (star (shiftUnit f.1 f.2 k)) = _
  rw [valU_star, valU_shiftUnit]

variable (k : ℕ)

theorem transport_RS (i : ℕ) (f : {f : TelArrSub // f.1.M + (k - f.1.N) = i}) : RS i i (shiftV f.1.1 k) := by
  have := shiftV_RS f.1.1 f.1.2 k; rwa [f.2] at this

theorem transport_e1 (i : ℕ) (f : {f : TelArrSub // f.1.M + (k - f.1.N) = i}) :
    mmV i (ctV (shiftV f.1.1 k)) (shiftV f.1.1 k) = idV i := by
  have := shiftV_star_mul f.1.1 f.1.2 k; rwa [f.2] at this

theorem transport_e2 (i : ℕ) (f : {f : TelArrSub // f.1.M + (k - f.1.N) = i}) :
    mmV i (shiftV f.1.1 k) (ctV (shiftV f.1.1 k)) = idV i := by
  have := shiftV_mul_star f.1.1 f.1.2 k; rwa [f.2] at this

/-- The transported unitary on a fibre of the size. -/
def transportAt (i : ℕ) (f : {f : TelArrSub // f.1.M + (k - f.1.N) = i}) : U i :=
  unitOfVal i (shiftV f.1.1 k) (transport_RS k i f) (transport_e1 k i f) (transport_e2 k i f)

theorem continuous_transportAt (i : ℕ) : Continuous (transportAt k i) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun a => continuous_pi fun b => ?_
  change Continuous fun f : {f : TelArrSub // f.1.M + (k - f.1.N) = i} => star (shiftV f.1.1 k (b : ℕ) (a : ℕ))
  exact continuous_star.comp ((continuous_apply (a : ℕ)).comp ((continuous_apply (b : ℕ)).comp
    ((continuous_shiftV k).comp continuous_subtype_val)))

theorem transportArr_eq (i : ℕ) (f : {f : TelArrSub // f.1.M + (k - f.1.N) = i}) :
    transportArr k f.1 = ⟨i, transportAt k i f⟩ := by
  refine morExtU f.2 ?_
  rw [valU_transportArr]
  change _ = valU (transportAt k i f)
  unfold transportAt
  rw [valU_unitOfVal]

/-- **The transport is continuous.** -/
theorem continuous_transportArr : Continuous (transportArr k) := by
  refine continuous_sigma_of_index (fun f : TelArrSub => f.1.M + (k - f.1.N))
    ((continuous_of_discreteTopology (f := fun d : ℕ × ℕ × ℕ × ℕ => d.2.2.1 + (k - d.2.2.2))).comp
      continuous_shapeOf) _ fun i => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have e : Set.domRestrict {f : TelArrSub | f.1.M + (k - f.1.N) = i} (transportArr k) =
      fun y => (⟨i, transportAt k i y⟩ : UMor) := funext fun y => transportArr_eq k i y
  rw [e]
  exact continuous_sigmaMk.comp (continuous_transportAt k i)

/-- **The transport is a functor.** -/
theorem transportArr_comp (f g : SMor) (h : (f.M, f.N) = (g.m, g.n)) (hf : f.β = idV f.n) (hg : g.β = idV g.n)
    (hk : g.N ≤ k) (hs : (transportArr k ⟨f, hf⟩).1 = (transportArr k ⟨g, hg⟩).1) :
    transportArr k ⟨sComp f g h, sComp_beta f g h hf hg⟩ =
      compU (transportArr k ⟨f, hf⟩) (transportArr k ⟨g, hg⟩) hs := by
  have hM : f.M = g.m := congrArg Prod.fst h
  have hN : f.N = g.n := congrArg Prod.snd h
  have hgM := telArr_M_split g hg
  have hgn := telArr_n_le g hg
  have hsz : g.M + (k - g.N) = f.M + (k - f.N) := by omega
  refine morExtU hsz ?_
  rw [valU_comp, valU_transportArr, valU_transportArr, valU_transportArr, shiftV_comp f g h hf hg hk,
    ctV_mmV]
  exact mmV_congr_size hsz _ _

theorem transportArr_sId (a : ℕ × ℕ) : transportArr k ⟨sId a, rfl⟩ = mkU (a.1 + (k - a.2)) 1 := by
  refine morExtU rfl ?_
  rw [valU_transportArr]
  change ctV (shiftV (sId a) k) = valU (1 : U (a.1 + (k - a.2)))
  rw [valU_one, shiftV_sId, ctV_idV]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
