module

public import StableAdams.Topology.CWComplex.Attachment.SequentialColimit
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.Homotopy.Telescope.CofibrationSequence

@[expose] public section

/-!
# Pointed CW type of ordinary sequential colimits along closed HEP embeddings

`hasPointedCWType_colim`: for a sequence of closed embeddings `f n : X n → X (n+1)` with the HEP,
if every stage `(X n, x₀)` has pointed Hausdorff CW type then so does the actual ordinary
sequential colimit `Colim f` (the quotient of `Σ n, X n`, weak final topology) at `stage 0 x₀`.
The proof identifies `Colim f` with the increasing union `Union S` of the stage images and applies
`telescope_union_hasPointedCWType` (cellular
telescope of CW models, and the collapse `T(X) → X_∞` as a based homotopy equivalence).
-/

open Topology Set unitInterval StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-! ### Homeomorphisms as based homotopy equivalences -/

section Homeo

variable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]

/-- The identity based homotopy equivalence. -/
def basedRefl (p₀ : P) : BasedHomotopyEquiv P P p₀ p₀ where
  toFun := ContinuousMap.id _
  invFun := ContinuousMap.id _
  map_base := rfl
  inv_map_base := rfl
  left := ContinuousMap.HomotopyRel.refl _ _
  right := ContinuousMap.HomotopyRel.refl _ _

/-- A homeomorphism as a based homotopy equivalence. -/
def basedOfHomeomorph (h : P ≃ₜ Q) (p₀ : P) : BasedHomotopyEquiv P Q p₀ (h p₀) where
  toFun := h
  invFun := h.symm
  map_base := rfl
  inv_map_base := h.symm_apply_apply p₀
  left := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id P) _).cast
    (ContinuousMap.ext fun p => (h.symm_apply_apply p).symm) rfl
  right := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id Q) _).cast
    (ContinuousMap.ext fun q => (h.apply_symm_apply q).symm) rfl

/-- A Hausdorff CW complex structured on its whole space has pointed CW type at every point. -/
theorem hasPointedCWType_of_cw [T2Space P] (S : Topology.CWComplex (univ : Set P)) (p₀ : P) :
    HasPointedCWType P p₀ :=
  ⟨P, inferInstance, inferInstance, S, p₀, ⟨basedRefl p₀⟩⟩

/-- Pointed CW type transports along homeomorphisms. -/
theorem hasPointedCWType_of_homeomorph {p₀ : P} (hP : HasPointedCWType P p₀) (h : P ≃ₜ Q)
    {q₀ : Q} (hq : h p₀ = q₀) : HasPointedCWType Q q₀ := by
  subst hq
  exact hP.of_basedHomotopyEquiv (basedOfHomeomorph h p₀)

end Homeo

/-! ### The colimit as an increasing union -/

section Colim

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))
  (hf : ∀ n, IsClosedEmbedding (f n))

/-- The image of the `n`-th stage in the colimit, with the subspace topology. -/
def stageSet (n : ℕ) : Set (Colim f) := range (stage f n)

theorem stageSet_mono : Monotone (stageSet f) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨f n z, stage_succ f n z⟩

theorem continuous_stageSet_inclusion (n : ℕ) :
    Continuous (Set.inclusion (stageSet_mono f (Nat.le_succ n))) :=
  continuous_inclusion _

include hf in
/-- The stage `X n ≃ₜ stageSet f n`. -/
def stageHomeo (n : ℕ) : X n ≃ₜ stageSet f n :=
  (isClosedEmbedding_stage f hf n).isEmbedding.toHomeomorph

theorem stageHomeo_apply (n : ℕ) (z : X n) : (stageHomeo f hf n z : Colim f) = stage f n z := rfl

theorem inclusions_eq (n : ℕ) :
    inclusions (stageSet f) (stageSet_mono f) (continuous_stageSet_inclusion f) n =
      ((stageHomeo f hf (n + 1) : C(X (n + 1), stageSet f (n + 1))).comp (f n)).comp
        ((stageHomeo f hf n).symm : C(stageSet f n, X n)) := by
  ext y
  obtain ⟨z, rfl⟩ := (stageHomeo f hf n).surjective y
  change (stageHomeo f hf n z : Colim f) = stage f (n + 1) (f n ((stageHomeo f hf n).symm
    (stageHomeo f hf n z)))
  rw [Homeomorph.symm_apply_apply, stage_succ]
  rfl

/-- The comparison `Union (stageSet f) → Colim f`. -/
def unionToColim : C(Union (stageSet f), Colim f) :=
  ⟨Subtype.val, by
    refine continuous_iSup_dom.2 fun n => continuous_coinduced_dom.2 ?_
    exact continuous_subtype_val⟩

/-- The comparison `Colim f → Union (stageSet f)`. -/
def colimToUnion : Colim f → Union (stageSet f) := fun p =>
  ⟨p, mem_iUnion.2 ((stage_surjective f p).imp fun _ ⟨z, hz⟩ => ⟨z, hz⟩)⟩

include hf in
theorem continuous_colimToUnion : Continuous (colimToUnion f) := by
  refine (continuous_colim_iff f _).2 fun n => ?_
  have e : colimToUnion f ∘ stage f n = toUnionOf (stageSet f) n ∘ stageHomeo f hf n := by
    funext z; rfl
  rw [e]
  exact (continuous_toUnionOf (stageSet f) n).comp (stageHomeo f hf n).continuous

/-- **The ordinary sequential colimit is the increasing union of its stages**, with the weak final
topology. -/
def unionColimHomeo : Union (stageSet f) ≃ₜ Colim f where
  toFun := unionToColim f
  invFun := colimToUnion f
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (unionToColim f).continuous
  continuous_invFun := continuous_colimToUnion f hf

variable (hh : ∀ n, HasHEP.{u} (f n))

include hf hh in
theorem hasHEP_inclusions (n : ℕ) :
    HasHEP.{u} (inclusions (stageSet f) (stageSet_mono f) (continuous_stageSet_inclusion f) n) := by
  rw [inclusions_eq f hf n]
  exact HasHEP.comp' (hasHEP_homeomorph (stageHomeo f hf n).symm)
    (HasHEP.comp' (hh n) (hasHEP_homeomorph (stageHomeo f hf (n + 1))))

include hf hh in
/-- **Pointed CW type of an ordinary sequential colimit.** If the `f n` are closed embeddings with
the HEP and every `(X n, x₀)` has pointed Hausdorff CW type, so has `(Colim f, x₀)`. -/
theorem hasPointedCWType_colim (x₀ : X 0)
    (hX : ∀ n, HasPointedCWType (X n) (emb f (Nat.zero_le n) x₀)) :
    HasPointedCWType (Colim f) (stage f 0 x₀) := by
  let x₀' : stageSet f 0 := stageHomeo f hf 0 x₀
  have hX' : ∀ n, HasPointedCWType (stageSet f n)
      (stagePoint (stageSet f) (stageSet_mono f) x₀' n) := fun n =>
    hasPointedCWType_of_homeomorph (hX n) (stageHomeo f hf n)
      (Subtype.ext (stage_emb f (Nat.zero_le n) x₀))
  have hU := (telescope_union_hasPointedCWType (stageSet f) (stageSet_mono f)
    (continuous_stageSet_inclusion f) (hasHEP_inclusions f hf hh) x₀' hX').2
  exact hasPointedCWType_of_homeomorph hU (unionColimHomeo f hf) rfl

end Colim

end StableAdams.ArithmeticFractureSquare.CWCat
