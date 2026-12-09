module

public import StableAdams.Topology.VectorBundle.Classification.Pullback
public import StableAdams.Topology.VectorBundle.Tautological.FiberBundle
public import Mathlib.Topology.VectorBundle.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tautological bundle as a Mathlib vector bundle

* `tautSub P = {v | P v = v}`, the fibre submodule; `TautF n N P = ↥(tautSub P)`; the total space carries the
  topology induced by `v ↦ (v.proj, v)` into `G(n,N) × ℂᴺ`, and `tautHomeoT` identifies it with `Taut n N`;
* **`trivTB V₀`**: the polar chart trivializations `trivT V₀` transported to Mathlib's
  `TotalSpace (Fin n → ℂ) (TautF n N)`, linear on fibres (`trivTB_isLinear`);
* `coordChange_continuousOn`: coordinate changes of any two linear trivializations with finite-dimensional fibre
  are continuous;
* **instances `FiberBundle (Fin n → ℂ) (TautF n N)` and `VectorBundle ℂ (Fin n → ℂ) (TautF n N)`**;
* `tautIdPres`: the identity presentation of the tautological bundle; **`pullbackTautPres f`**: the Mathlib pullback
  vector bundle `f *ᵖ TautF n K` is presented along `f`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Function Topology Bundle

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n N : ℕ}

/-! ### A general continuity lemma for coordinate changes -/

theorem coordChange_continuousOn {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {E : B → Type*} [∀ b, AddCommMonoid (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (TotalSpace F E)] (e e' : Trivialization F (π F E)) [e.IsLinear ℂ] [e'.IsLinear ℂ] :
    ContinuousOn (fun b => Trivialization.coordChangeL ℂ e e' b : B → F →L[ℂ] F) (e.baseSet ∩ e'.baseSet) := by
  rw [continuousOn_clm_apply]
  intro y
  refine ContinuousOn.congr (f := fun b => (e' (e.toOpenPartialHomeomorph.symm (b, y))).2) ?_
    (fun b hb => Trivialization.coordChangeL_apply' e e' hb y)
  have h1 : ContinuousOn (fun b => e.toOpenPartialHomeomorph.symm (b, y)) (e.baseSet ∩ e'.baseSet) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      (fun b (hb : b ∈ e.baseSet ∩ e'.baseSet) => e.mem_target.2 hb.1)
  have h2 := e'.continuousOn.comp h1 (fun b hb => by
    rw [e'.mem_source, e.proj_symm_apply (e.mem_target.2 hb.1)]
    exact hb.2)
  exact continuous_snd.comp_continuousOn h2

/-! ### The fibres and the total space -/

/-- The fibre of the tautological bundle, as a submodule. -/
def tautSub (P : Grass n N) : Submodule ℂ (Fin N → ℂ) where
  carrier := {v | P.1 *ᵥ v = v}
  add_mem' {a b} ha hb := by
    have ha : P.1 *ᵥ a = a := ha
    have hb : P.1 *ᵥ b = b := hb
    show P.1 *ᵥ (a + b) = a + b
    rw [Matrix.mulVec_add, ha, hb]
  zero_mem' := Matrix.mulVec_zero _
  smul_mem' c v hv := by
    have hv : P.1 *ᵥ v = v := hv
    show P.1 *ᵥ (c • v) = c • v
    rw [Matrix.mulVec_smul, hv]

variable (n N) in
/-- The tautological family of fibres. -/
abbrev TautF : Grass n N → Type := fun P => tautSub P

/-- The total space coordinates. -/
def tautTv (v : TotalSpace (Fin n → ℂ) (TautF n N)) : Grass n N × (Fin N → ℂ) := (v.proj, (v.2 : Fin N → ℂ))

instance tautTotTop : TopologicalSpace (TotalSpace (Fin n → ℂ) (TautF n N)) :=
  TopologicalSpace.induced tautTv inferInstance

theorem continuous_tautTv : Continuous (tautTv : TotalSpace (Fin n → ℂ) (TautF n N) → _) := continuous_induced_dom

/-- **The Mathlib total space is the tautological space `Taut n N`.** -/
def tautHomeoT : TotalSpace (Fin n → ℂ) (TautF n N) ≃ₜ Taut n N where
  toFun v := ⟨(v.proj.1, v.2.1), v.proj.2, v.2.2⟩
  invFun p := ⟨tautProj p, ⟨p.1.2, p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp
    continuous_tautTv).subtype_mk _
  continuous_invFun := continuous_induced_rng.2
    (continuous_tautProj.prodMk (continuous_snd.comp continuous_subtype_val))

/-- **The polar chart trivializations on the Mathlib total space.** -/
def trivTB (V₀ : Frame n N) : Trivialization (Fin n → ℂ) (π (Fin n → ℂ) (TautF n N)) :=
  (trivT V₀).compHomeomorph tautHomeoT

theorem trivTB_baseSet (V₀ : Frame n N) : (trivTB V₀).baseSet = chart V₀ := rfl

theorem trivTB_apply (V₀ : Frame n N) (v : TotalSpace (Fin n → ℂ) (TautF n N)) :
    trivTB V₀ v = trivT V₀ (tautHomeoT v) := rfl

theorem trivTB_isLinear (V₀ : Frame n N) : (trivTB V₀).IsLinear ℂ where
  linear P hP := by
    constructor
    · intro x y
      rw [trivTB_apply, trivTB_apply, trivTB_apply]
      exact trivT_add V₀ (tautHomeoT ⟨P, x⟩) (tautHomeoT ⟨P, y⟩) hP rfl (tautHomeoT ⟨P, x + y⟩) rfl rfl
    · intro c x
      rw [trivTB_apply, trivTB_apply]
      exact trivT_smul V₀ (tautHomeoT ⟨P, x⟩) hP c (tautHomeoT ⟨P, c • x⟩) rfl rfl

/-- **The tautological bundle is a Mathlib fibre bundle.** -/
instance tautFiberBundle : FiberBundle (Fin n → ℂ) (TautF n N) where
  totalSpaceMk_isInducing' P := by
    have h : IsInducing (tautTv ∘ (TotalSpace.mk P : TautF n N P → TotalSpace (Fin n → ℂ) (TautF n N))) :=
      (isInducing_prodMkRight P).comp IsInducing.subtypeVal
    exact IsInducing.of_comp (continuous_induced_rng.2 (continuous_const.prodMk continuous_subtype_val))
      continuous_tautTv h
  trivializationAtlas' := range trivTB
  trivializationAt' P := trivTB (locallyTrivialT P).choose
  mem_baseSet_trivializationAt' P := (locallyTrivialT P).choose_spec
  trivialization_mem_atlas' _ := ⟨_, rfl⟩

/-- **The tautological bundle is a Mathlib complex vector bundle.** -/
instance tautVectorBundle : VectorBundle ℂ (Fin n → ℂ) (TautF n N) where
  trivialization_linear' e he := by
    obtain ⟨V₀, rfl⟩ := he.out
    exact trivTB_isLinear V₀
  continuousOn_coordChange' e e' he he' := by
    obtain ⟨V₀, rfl⟩ := he.out
    obtain ⟨W₀, rfl⟩ := he'.out
    have := trivTB_isLinear V₀
    have := trivTB_isLinear W₀
    exact coordChange_continuousOn _ _

/-! ### Presentations of pullbacks of the tautological bundle -/

/-- The identity presentation of the tautological bundle. -/
def tautIdPres : Presentation (E := TautF n N) (ContinuousMap.id (Grass n N)) where
  Ψ :=
    { toFun := fun v => ⟨(v.proj, v.2.1), v.2.2⟩
      invFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_tautTv.subtype_mk _
      continuous_invFun := continuous_induced_rng.2 continuous_subtype_val }
  fst _ := rfl
  add _ _ _ := rfl
  smul _ _ _ := rfl

variable {X : Type} [TopologicalSpace X]

/-- **The Mathlib pullback of the tautological bundle along `f` is presented along `f`.** -/
def pullbackTautPres (f : C(X, Grass n N)) : Presentation (E := ⇑f *ᵖ (TautF n N)) f :=
  tautIdPres.pullback f

end StableAdams.ConnectiveComplexKTheory.KGeom
