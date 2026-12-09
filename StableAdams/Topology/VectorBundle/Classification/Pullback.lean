module

public import Mathlib.Topology.FiberBundle.Constructions
public import StableAdams.Topology.VectorBundle.Classification.Uniqueness
public import StableAdams.Topology.VectorBundle.Classification.WhitneySum
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pullback of presentations

For `h : Y → X` and Mathlib's pullback bundle `h *ᵖ E` (with Mathlib's topology
`Pullback.TotalSpace.topologicalSpace`):

* **`Presentation.pullback`**: a presentation of `E` along `f : X → G(n, K)` pulls back to a presentation of
  `h *ᵖ E` along `f ∘ h`;
* `ginfC_comp`: `ginfC (f ∘ h) = ginfC f ∘ h`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Function Topology Bundle

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n K : ℕ}
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]

/-- The additive group structure of the fibres of a pullback. -/
instance pbAddCommGroup (h : Y → X) (y : Y) : AddCommGroup ((h *ᵖ E) y) := ‹∀ x, AddCommGroup (E x)› (h y)

/-- The module structure of the fibres of a pullback. -/
instance pbModule (h : Y → X) (y : Y) :
    @Module ℂ ((h *ᵖ E) y) _ (pbAddCommGroup h y).toAddCommMonoid := ‹∀ x, Module ℂ (E x)› (h y)

theorem cast_snd_eq {F : Type} (e : TotalSpace F E) (b : X) (hb : e.proj = b) (e' : E b)
    (he : e = ⟨b, e'⟩) : cast (congrArg E hb) e.2 = e' := by
  subst he; rfl

theorem mk_cast_snd {F : Type} (e : TotalSpace F E) (b : X) (hb : e.proj = b) :
    (⟨b, cast (congrArg E hb) e.2⟩ : TotalSpace F E) = e := by
  obtain ⟨b', e'⟩ := e
  change b' = b at hb
  subst hb
  rfl

variable {f : C(X, Grass n K)}

/-- The inverse of the pulled-back presentation. -/
def pullInv (P : Presentation (E := E) f) (h : C(Y, X)) (u : PbOf (f.comp h)) : TotalSpace (Fin n → ℂ) (h *ᵖ E) :=
  ⟨u.1.1, cast (congrArg E (P.symm_fst ⟨(h u.1.1, u.1.2), u.2⟩)) (P.Ψ.symm ⟨(h u.1.1, u.1.2), u.2⟩).2⟩

theorem lift_pullInv (P : Presentation (E := E) f) (h : C(Y, X)) (u : PbOf (f.comp h)) :
    Pullback.lift h (pullInv P h u) = P.Ψ.symm ⟨(h u.1.1, u.1.2), u.2⟩ :=
  mk_cast_snd (P.Ψ.symm ⟨(h u.1.1, u.1.2), u.2⟩) (h u.1.1) (P.symm_fst _)

/-- **The pulled-back presentation** of `h *ᵖ E` along `f ∘ h`. -/
def Presentation.pullback (P : Presentation (E := E) f) (h : C(Y, X)) :
    Presentation (E := h *ᵖ E) (f.comp h) where
  Ψ :=
    { toFun := fun z => ⟨(z.proj, (P.Ψ (Pullback.lift h z)).1.2),
        (congrArg (fun b => (f b).1 *ᵥ (P.Ψ (Pullback.lift h z)).1.2) (P.fst (Pullback.lift h z))).symm.trans
          (P.Ψ (Pullback.lift h z)).2⟩
      invFun := pullInv P h
      left_inv := fun z => by
        obtain ⟨y, v⟩ := z
        have hq : P.Ψ.symm ⟨(h y, (P.Ψ ⟨h y, v⟩).1.2), (congrArg (fun b => (f b).1 *ᵥ (P.Ψ ⟨h y, v⟩).1.2)
            (P.fst ⟨h y, v⟩)).symm.trans (P.Ψ ⟨h y, v⟩).2⟩ = ⟨h y, v⟩ := by
          rw [Homeomorph.symm_apply_eq]
          exact Subtype.ext (Prod.ext (P.fst ⟨h y, v⟩).symm rfl)
        exact congrArg (TotalSpace.mk y) (cast_snd_eq _ (h y) (P.symm_fst _) v hq)
      right_inv := fun u => by
        refine Subtype.ext (Prod.ext rfl ?_)
        change (P.Ψ (Pullback.lift h (pullInv P h u))).1.2 = u.1.2
        rw [lift_pullInv, Homeomorph.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk ((Pullback.continuous_proj (Fin n → ℂ) E h).prodMk ?_) _
        exact continuous_snd.comp (continuous_subtype_val.comp
          (P.Ψ.continuous.comp (Pullback.continuous_lift (Fin n → ℂ) E h)))
      continuous_invFun := by
        refine (inducing_pullbackTotalSpaceEmbedding (Fin n → ℂ) E h).continuous_iff.2 ?_
        have e : (pullbackTotalSpaceEmbedding h ∘ pullInv P h) =
            fun u : PbOf (f.comp h) => (u.1.1, P.Ψ.symm ⟨(h u.1.1, u.1.2), u.2⟩) := by
          funext u
          exact Prod.ext rfl (lift_pullInv P h u)
        rw [e]
        refine (continuous_fst.comp continuous_subtype_val).prodMk (P.Ψ.symm.continuous.comp ?_)
        exact Continuous.subtype_mk ((h.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _ }
  fst _ := rfl
  add y v w := P.add (h y) v w
  smul y c v := P.smul (h y) c v

theorem ginfC_comp (f : C(X, Grass n K)) (h : C(Y, X)) : ginfC (f.comp h) = (ginfC f).comp h := rfl

end StableAdams.ConnectiveComplexKTheory.KGeom
