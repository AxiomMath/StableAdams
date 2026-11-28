module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.FiberSmash
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.TrivialOverSimplices
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The quotient comparison from the singular quotient fibre to the smash sphere

For a block `A` with a positive-rank index, the strict quotient fibre of the actual rigid quotient
`QF = Sing ∏_t V_t / W` (`quotFibre`, `W` the strict collapse fibre) maps to the singular complex of the smash
sphere:

* `singSmash`: `Sing` of the actual fibre smash `∏_t V_t → (∏_{t ∈ PosIdx} ℂ^{i_t})⁺`;
* **`fibreW_smash`**: every simplex of `W` (paths entirely at the basepoint, or keeping a positive-rank coordinate of
  `A` at the basepoint, `inFibreUnion_iff`) is sent to the constant simplex at `∞`;
* **`qfSmash`**: hence `Sing(smash)` descends to the pointed map `QF ⟶ Sing (∏ ℂ^{i_t})⁺` (`inl_qfSmash`,
  `inr_qfSmash`: the collapsed point goes to `∞`), and **`qfSphere`** to `Sing CS (Fin N)`, `N = ∑_{t ∈ PosIdx} i_t`
  (through `smashSphereHomeo`).

This is the actual quotient comparison of `sectioned-retractive-smash-model-comparison` from the positive smash, on
the strict singular fibre of `Q`; no inverse `X → |Sing X|` is used.
-/

open CategoryTheory Limits Opposite Simplicial Topology OnePoint StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- The smash target `(∏_{t ∈ PosIdx} ℂ^{i_t})⁺`. -/
abbrev SmashY : Type := OnePoint (∀ t : PosIdx I A, Fin (I t.1) → ℂ)

/-- `Sing` of the fibre smash. -/
abbrev singSmash : Untwist.singF (FibX n I A) ⟶ Untwist.singF (SmashY I A) :=
  TopCat.toSSet.map (TopCat.ofHom ⟨fibreSmash I A, continuous_fibreSmash I A⟩)

/-- The vertex `∞` of `Sing (∏ ℂ^{i_t})⁺`. -/
abbrev vInfty : Untwist.singF (SmashY I A) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm ∞

/-- A fibre path in `W` is sent to `∞` everywhere. -/
theorem fibreSmash_of_inFibreUnion [Nonempty (PosIdx I A)] {k : ℕ} (a : C(Simp k, FibX n I A))
    (ha : InFibreUnion I A a) (s : Simp k) : fibreSmash I A (a s) = ∞ := by
  rw [fibreSmash_eq_infty_iff]
  rcases (inFibreUnion_iff I A a).1 ha with h0 | ⟨t, htA, hIt, hb⟩
  · obtain ⟨t⟩ := (inferInstance : Nonempty (PosIdx I A))
    exact ⟨t.1, t.2.1, t.2.2, h0 s t.1⟩
  · exact ⟨t, htA, Nat.pos_of_ne_zero hIt, hb s⟩

/-- **`Sing(smash)` collapses `W` to the vertex `∞`.** -/
theorem fibreW_smash [Nonempty (PosIdx I A)] :
    (fibreW I A).ι ≫ singSmash I A = toPt0 I A ≫ SSet.const (vInfty I A) := by
  refine NatTrans.ext (funext fun M => ?_)
  induction M using Opposite.rec with | op M =>
  obtain ⟨k⟩ := M
  ext σ
  apply (TopCat.toSSetObjEquivSet (TopCat.of (SmashY I A)) _).injective
  ext s
  change fibreSmash I A (TopCat.toSSetObjEquivSet _ _ σ.1 s) = _
  rw [fibreSmash_of_inFibreUnion I A _ ((mem_fibreW_iff I A σ.1).1 σ.2) s]
  rfl

/-- **The quotient comparison** `QF = Sing ∏_t V_t / W ⟶ Sing (∏ ℂ^{i_t})⁺`. -/
def qfSmash [Nonempty (PosIdx I A)] : quotFibre I A ⟶ Untwist.singF (SmashY I A) :=
  pushout.desc (singSmash I A) (SSet.const (vInfty I A)) (fibreW_smash I A)

theorem inl_qfSmash [Nonempty (PosIdx I A)] :
    pushout.inl (fibreW I A).ι (toPt0 I A) ≫ qfSmash I A = singSmash I A := pushout.inl_desc _ _ _

theorem inr_qfSmash [Nonempty (PosIdx I A)] :
    pushout.inr (fibreW I A).ι (toPt0 I A) ≫ qfSmash I A = SSet.const (vInfty I A) := pushout.inr_desc _ _ _

/-- The sphere `CS (Fin N)`, `N = #(Σ t ∈ PosIdx, Fin i_t) = ∑_{t ∈ PosIdx} i_t`. -/
abbrev smashN : ℕ := Fintype.card (Σ t : PosIdx I A, Fin (I t.1))

/-- **The quotient comparison to the sphere** `QF ⟶ Sing 𝕊^{j}`. -/
def qfSphere [Nonempty (PosIdx I A)] : quotFibre I A ⟶ Untwist.singF (CS (Fin (smashN I A))) :=
  qfSmash I A ≫ TopCat.toSSet.map (TopCat.ofHom (⟨smashSphereHomeo fun t : PosIdx I A => I t.1, (smashSphereHomeo _).continuous⟩ :
    C(SmashY I A, CS (Fin (smashN I A)))))

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
