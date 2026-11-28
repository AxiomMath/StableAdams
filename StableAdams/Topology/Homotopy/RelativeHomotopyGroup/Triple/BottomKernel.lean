module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.Maps
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.BoundaryFaces
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.ZeroComposites

@[expose] public section

/-!
# The third interior kernel calculation of the nested triple

For an actual `L`-representative `f` of degree `n`
and an actual relative `M`-nullhomotopy `P` of `i_n(f)`:

* `bdryA f P`: the corestricted boundary data `h_A(v, z) = ⟨P(v, z), _⟩`, and
  `exists_V`: the first extension `V : I × Iⁿ → A` from the source extension property for `A`;
* for every such `V`: `endRep V` the endpoint `f₁`, `vHtpy` the whole relative `L`-homotopy `V`
  from `f` to `f₁`, `f₁ = a` on all of `∂Iⁿ` and `[f₁] = [f]` (`V_spec`);
* `lam v t = v + (1 - v)(1 - t)` with its four equations, `F0(t, z) = P(1 - t, z)`, and the
  boundary prescription `bdryX` on `I × ∂I^{n+1}` (`bdryX_spec`: the three face formulas, start at
  `F0`, every-time range in `A`, endpoint jar `= b`);
* for every extension `U`: `endN U` the `N`-representative `F₁ = U(1, -)`, its top face is `f₁`,
  and `Δ_n[F₁] = [f₁] = [f]` (`U_spec`);
* `n = 0`: `F0zero` is itself an `N`-representative with `Δ_0[F0] = [f]` (`zero_spec`);
* `bottom_iff` (all `n ≥ 0`, under both source extension properties) and `bottom_iff_zero`
  (`n = 0`, no hypotheses): `I_n(x) = *_M ↔ ∃ y, Δ_n(y) = x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.NestedKernel

open StableAdams.CubicalRelativeHomotopy StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Nested

/-! ### The clock `λ(v, t) = v + (1 - v)(1 - t)` -/

/-- The clock `λ(v, t) = v + (1 - v)(1 - t)`. -/
def lam (v t : I) : I :=
  ⟨(v : ℝ) + (1 - (v : ℝ)) * (1 - (t : ℝ)), by
    constructor <;> nlinarith [v.2.1, v.2.2, t.2.1, t.2.2]⟩

lemma lam_val (v t : I) : (lam v t : ℝ) = (v : ℝ) + (1 - (v : ℝ)) * (1 - (t : ℝ)) := rfl

lemma continuous_lam : Continuous (fun p : I × I => lam p.1 p.2) :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))) _

lemma lam_right_one (v : I) : lam v 1 = v := Subtype.ext (by simp [lam_val])
lemma lam_right_zero (v : I) : lam v 0 = 1 := Subtype.ext (by simp [lam_val])
lemma lam_left_zero (t : I) : lam 0 t = σ t := Subtype.ext (by simp [lam_val])
lemma lam_left_one (t : I) : lam 1 t = 1 := Subtype.ext (by simp [lam_val])

section Bottom

variable {X : Type u} [TopologicalSpace X] {A B : Set X} {h : B ⊆ A} {b : B} {n : ℕ}
  (f : RelGenLoop n A (BA A B) (bA A B h b))
  (P : ContinuousMap.HomotopyWith (iRep A B h b n f).val (RelGenLoop.const : RelGenLoop n X B b).val
    (fun k => k ∈ RelGenLoop n X B b))

lemma P_zero (z : I^Fin n) : P (0, z) = ((f.val z : A) : X) := P.apply_zero z
lemma P_one (z : I^Fin n) : P (1, z) = b.val := P.apply_one z
lemma P_bdry (v : I) {z : I^Fin n} (hz : z ∈ ∂I^n) : P (v, z) ∈ B := (P.prop' v).1 z hz
lemma P_jar (v : I) {z : I^Fin n} (hz : z ∈ (⊔I^n)) : P (v, z) = b.val := (P.prop' v).2 z hz

/-! ### The first extension, with target `A` -/

/-- The corestricted boundary data `h_A(v, z) = ⟨P(v, z), _⟩ : I × ∂Iⁿ → A`. -/
def bdryA : C(I × (∂I^n), A) :=
  ⟨fun p => ⟨P (p.1, p.2.val), h (P_bdry f P p.1 p.2.2)⟩,
    (P.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

lemma bdryA_zero (z : ∂I^n) : bdryA f P (0, z) = f.val z.val := Subtype.ext (P_zero f P z.val)

/-- **The first extension exists** under the source extension property for `A` in degree `n`. -/
theorem exists_V (hA : SourceExt A n) :
    ∃ V : C(I × (I^Fin n), A), (∀ z, V (0, z) = f.val z) ∧
      ∀ v, ∀ z ∈ ∂I^n, (V (v, z) : X) = P (v, z) := by
  obtain ⟨V, hV0, hVh⟩ := hA f.val (bdryA f P) (bdryA_zero f P)
  exact ⟨V, hV0, fun v z hz => by rw [hVh v ⟨z, hz⟩]; rfl⟩

variable (V : C(I × (I^Fin n), A)) (hV0 : ∀ z, V (0, z) = f.val z)
  (hVP : ∀ v, ∀ z ∈ ∂I^n, (V (v, z) : X) = P (v, z))

include hVP in
/-- **The endpoint `f₁ = V(1, -)`**, an actual `L`-representative. -/
def endRep : RelGenLoop n A (BA A B) (bA A B h b) :=
  ⟨⟨fun y => V (1, y), V.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun y hy => by
      change ((V (1, y) : A) : X) ∈ B
      rw [hVP 1 y hy, P_one f P]; exact b.property,
    fun y hy => Subtype.ext (by
      change ((V (1, y) : A) : X) = b.val
      rw [hVP 1 y (Cube.boundaryJar_subset_boundary n hy), P_one f P])⟩

include hV0 in
/-- **`V` is a whole relative `L`-homotopy from `f` to `f₁`.** -/
def vHtpy : ContinuousMap.HomotopyWith f.val (endRep f P V hVP).val
    (fun k => k ∈ RelGenLoop n A (BA A B) (bA A B h b)) where
  toFun := V
  continuous_toFun := V.continuous
  map_zero_left := hV0
  map_one_left _ := rfl
  prop' v := ⟨fun y hy => by
      change ((V (v, y) : A) : X) ∈ B
      rw [hVP v y hy]; exact P_bdry f P v hy,
    fun y hy => Subtype.ext (by
      change ((V (v, y) : A) : X) = b.val
      rw [hVP v y (Cube.boundaryJar_subset_boundary n hy)]; exact P_jar f P v hy)⟩

/-- The endpoint formula, `V` as the relative `L`-homotopy, `f₁ = a` on all of `∂Iⁿ`, and
`[f₁] = [f]`. -/
theorem V_spec :
    (∀ y, (endRep f P V hVP).val y = V (1, y)) ∧
      (∀ x, vHtpy f P V hV0 hVP x = V x) ∧
      (∀ y ∈ ∂I^n, (endRep f P V hVP).val y = aPt A B h b) ∧
      (⟦endRep f P V hVP⟧ : π_rel n A (BA A B) (bA A B h b)) = ⟦f⟧ :=
  ⟨fun _ => rfl, fun _ => rfl, fun y hy => Subtype.ext (by
      change ((V (1, y) : A) : X) = b.val
      rw [hVP 1 y hy, P_one f P]),
    Quotient.sound (RelGenLoop.Homotopic.symm ⟨vHtpy f P V hV0 hVP⟩)⟩

/-! ### The second extension, with target `X` -/

/-- `F₀(t, z) = P(1 - t, z)` on `I^{n+1}`, through `splitAtLast`. -/
def F0 : C(I^Fin (n + 1), X) :=
  ⟨fun y => P (σ (Cube.splitAtLast y).1, (Cube.splitAtLast y).2),
    P.continuous.comp ((unitInterval.continuous_symm.comp continuous_splitFst).prodMk
      continuous_splitSnd)⟩

lemma F0_apply (y : I^Fin (n + 1)) :
    F0 f P y = P (σ (Cube.splitAtLast y).1, (Cube.splitAtLast y).2) := rfl

/-- The raw prescription on `I × I^{n+1}`. -/
def botFun (vy : I × (I^Fin (n + 1))) : X :=
  if (Cube.splitAtLast vy.2).1 = 1 then (V (vy.1, (Cube.splitAtLast vy.2).2) : X)
  else if (Cube.splitAtLast vy.2).1 = 0 then b.val
  else P (lam vy.1 (Cube.splitAtLast vy.2).1, (Cube.splitAtLast vy.2).2)

lemma botFun_top (v : I) {y : I^Fin (n + 1)} (hy : (Cube.splitAtLast y).1 = 1) :
    botFun f P V (v, y) = (V (v, (Cube.splitAtLast y).2) : X) := by
  unfold botFun; rw [ite_eq_left hy]

lemma botFun_bot (v : I) {y : I^Fin (n + 1)} (hy : (Cube.splitAtLast y).1 = 0) :
    botFun f P V (v, y) = b.val := by
  unfold botFun; rw [ite_eq_right (by rw [hy]; exact zero_ne_one), ite_eq_left hy]

include hVP in
lemma botFun_side (v : I) {y : I^Fin (n + 1)} (hy : (Cube.splitAtLast y).2 ∈ ∂I^n) :
    botFun f P V (v, y) = P (lam v (Cube.splitAtLast y).1, (Cube.splitAtLast y).2) := by
  unfold botFun
  split_ifs with h1 h0
  · rw [hVP v _ hy, h1, lam_right_one]
  · rw [h0, lam_right_zero, P_one f P]
  · rfl

include hVP in
lemma continuousOn_botFun : ContinuousOn (botFun f P V) {p | p.2 ∈ ∂I^(n + 1)} := by
  have hT1 : ContinuousOn (botFun f P V) {p | (Cube.splitAtLast p.2).1 = 1} := by
    refine ContinuousOn.congr (f := fun p : I × (I^Fin (n + 1)) =>
      (V (p.1, (Cube.splitAtLast p.2).2) : X)) ?_ ?_
    · exact (continuous_subtype_val.comp (V.continuous.comp
        (continuous_fst.prodMk (continuous_splitSnd.comp continuous_snd)))).continuousOn
    · intro p hp; exact botFun_top f P V p.1 hp
  have hT0 : ContinuousOn (botFun f P V) {p | (Cube.splitAtLast p.2).1 = 0} := by
    refine ContinuousOn.congr (f := fun _ => b.val) continuousOn_const ?_
    intro p hp; exact botFun_bot f P V p.1 hp
  have hS : ContinuousOn (botFun f P V) {p | (Cube.splitAtLast p.2).2 ∈ ∂I^n} := by
    refine ContinuousOn.congr (f := fun p : I × (I^Fin (n + 1)) =>
      P (lam p.1 (Cube.splitAtLast p.2).1, (Cube.splitAtLast p.2).2)) ?_ ?_
    · exact (P.continuous.comp ((continuous_lam.comp (continuous_fst.prodMk
        (continuous_splitFst.comp continuous_snd))).prodMk
        (continuous_splitSnd.comp continuous_snd))).continuousOn
    · intro p hp; exact botFun_side f P V hVP p.1 hp
  refine ((hT1.union_of_isClosed hT0 ((isClosed_face 1).preimage continuous_snd)
    ((isClosed_face 0).preimage continuous_snd)).union_of_isClosed hS
    (((isClosed_face 1).preimage continuous_snd).union
      ((isClosed_face 0).preimage continuous_snd))
    (isClosed_side.preimage continuous_snd)).mono ?_
  intro p hp
  rcases mem_boundary_succ_iff.1 hp with h1 | h0 | hs
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h0)
  · exact Or.inr hs

/-- **The boundary prescription** `h_X : I × ∂I^{n+1} → X`. -/
def bdryX : C(I × (∂I^(n + 1)), X) := boundaryMap (botFun f P V) (continuousOn_botFun f P V hVP)

lemma bdryX_apply (v : I) (w : ∂I^(n + 1)) : bdryX f P V hVP (v, w) = botFun f P V (v, w.val) :=
  rfl

include hV0 in
/-- **The boundary prescription**: its three face formulas, its start at `F₀` on the entire
boundary, its every-time range in `A`, and its endpoint value `b` on the entire jar. -/
theorem bdryX_spec :
    (∀ v z, bdryX f P V hVP (v, ⟨_, face_mem_boundary_one z⟩) = (V (v, z) : X)) ∧
      (∀ v z, bdryX f P V hVP (v, ⟨_, face_mem_boundary_zero z⟩) = b.val) ∧
      (∀ v t z (hz : z ∈ ∂I^n),
        bdryX f P V hVP (v, ⟨_, side_mem_boundary t hz⟩) = P (lam v t, z)) ∧
      (∀ w : ∂I^(n + 1), bdryX f P V hVP (0, w) = F0 f P w.val) ∧
      (∀ v (w : ∂I^(n + 1)), bdryX f P V hVP (v, w) ∈ A) ∧
      (∀ w : ∂I^(n + 1), w.val ∈ (⊔I^(n + 1)) → bdryX f P V hVP (1, w) = b.val) := by
  refine ⟨fun v z => ?_, fun v z => ?_, fun v t z hz => ?_, fun w => ?_, fun v w => ?_,
    fun w hw => ?_⟩
  · rw [bdryX_apply, botFun_top f P V v (by rw [split_symm]), split_symm]
  · rw [bdryX_apply, botFun_bot f P V v (by rw [split_symm])]
  · rw [bdryX_apply, botFun_side f P V hVP v (by rw [split_symm]; exact hz), split_symm]
  · rw [bdryX_apply, F0_apply]
    unfold botFun
    split_ifs with h1 h0
    · rw [hV0, h1, unitInterval.symm_one, P_zero f P]
    · rw [h0, unitInterval.symm_zero, P_one f P]
    · rw [lam_left_zero]
  · rw [bdryX_apply]
    rcases mem_boundary_succ_iff.1 w.2 with h1 | h0 | hs
    · rw [botFun_top f P V v h1]; exact (V _).property
    · rw [botFun_bot f P V v h0]; exact h b.property
    · rw [botFun_side f P V hVP v hs]; exact h (P_bdry f P _ hs)
  · rw [bdryX_apply]
    rcases mem_jar_succ_iff.1 hw with h0 | hs
    · exact botFun_bot f P V 1 h0
    · rw [botFun_side f P V hVP 1 hs, lam_left_one, P_one f P]

variable (U : C(I × (I^Fin (n + 1)), X)) (hU0 : ∀ y, U (0, y) = F0 f P y)
  (hUh : ∀ v (w : ∂I^(n + 1)), U (v, w.val) = bdryX f P V hVP (v, w))

include hV0 hUh in
/-- **The endpoint `F₁ = U(1, -)`**, an actual `N`-representative. -/
def endN : RelGenLoop (n + 1) X A (aPt A B h b) :=
  ⟨⟨fun y => U (1, y), U.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun y hy => by
      change U (1, y) ∈ A
      rw [hUh 1 ⟨y, hy⟩]; exact (bdryX_spec f P V hV0 hVP).2.2.2.2.1 1 ⟨y, hy⟩,
    fun y hy => by
      change U (1, y) = b.val
      rw [hUh 1 ⟨y, Cube.boundaryJar_subset_boundary _ hy⟩]
      exact (bdryX_spec f P V hV0 hVP).2.2.2.2.2 ⟨y, _⟩ hy⟩

/-- **The top face of `F₁` is `f₁`, and `Δ_n[F₁] = [f₁] = [f]`.** -/
theorem U_spec :
    (∀ y, (endN f P V hV0 hVP U hUh).val y = U (1, y)) ∧
      deltaRep A B h b (endN f P V hV0 hVP U hUh) = endRep f P V hVP ∧
      Delta A B h b n ⟦endN f P V hV0 hVP U hUh⟧ = ⟦endRep f P V hVP⟧ ∧
      Delta A B h b n ⟦endN f P V hV0 hVP U hUh⟧ = ⟦f⟧ := by
  have htop : deltaRep A B h b (endN f P V hV0 hVP U hUh) = endRep f P V hVP := by
    refine Subtype.ext (ContinuousMap.ext fun y => Subtype.ext ?_)
    change U (1, Cube.inclToTop y) = ((V (1, y) : A) : X)
    exact (hUh 1 ⟨_, face_mem_boundary_one y⟩).trans ((bdryX_spec f P V hV0 hVP).1 1 y)
  refine ⟨fun _ => rfl, htop, ?_, ?_⟩
  · show (⟦deltaRep A B h b (endN f P V hV0 hVP U hUh)⟧ : π_rel n A (BA A B) _) = _
    rw [htop]
  · show (⟦deltaRep A B h b (endN f P V hV0 hVP U hUh)⟧ : π_rel n A (BA A B) _) = _
    rw [htop]; exact (V_spec f P V hV0 hVP).2.2.2

end Bottom

/-! ### Degree zero -/

section Zero

variable {X : Type u} [TopologicalSpace X] {A B : Set X} {h : B ⊆ A} {b : B}
  (f : RelGenLoop 0 A (BA A B) (bA A B h b))
  (P : ContinuousMap.HomotopyWith (iRep A B h b 0 f).val (RelGenLoop.const : RelGenLoop 0 X B b).val
    (fun k => k ∈ RelGenLoop 0 X B b))

/-- **At `n = 0`, `F₀(t, z) = P(1 - t, z)` is itself an `N`-representative.** -/
def F0zero : RelGenLoop 1 X A (aPt A B h b) :=
  ⟨F0 f P, fun y hy => by
      rw [F0_apply]
      rcases mem_boundary_succ_iff.1 hy with h1 | h0 | hs
      · rw [h1, unitInterval.symm_one, P_zero f P]; exact (f.val _).property
      · rw [h0, unitInterval.symm_zero, P_one f P]; exact h b.property
      · exact (isEmptyElim (⟨_, hs⟩ : ∂I^0)),
    fun y hy => by
      rw [F0_apply]
      rcases mem_jar_succ_iff.1 hy with h0 | hs
      · rw [h0, unitInterval.symm_zero, P_one f P]
      · exact (isEmptyElim (⟨_, hs⟩ : ∂I^0))⟩

/-- Its bottom is `b`, its top is `f`, and `Δ_0[F₀] = [f]`; no extension is used. -/
theorem zero_spec :
    (∀ z, (F0zero f P).val (Cube.splitAtLast.symm (0, z)) = b.val) ∧
      (∀ z, (F0zero f P).val (Cube.splitAtLast.symm (1, z)) = ((f.val z : A) : X)) ∧
      deltaRep A B h b (F0zero f P) = f ∧
      Delta A B h b 0 ⟦F0zero f P⟧ = ⟦f⟧ := by
  have hb : ∀ z, (F0zero f P).val (Cube.splitAtLast.symm (0, z)) = b.val := fun z => by
    change F0 f P _ = _
    rw [F0_apply, split_symm, unitInterval.symm_zero, P_one f P]
  have ht : ∀ z, (F0zero f P).val (Cube.splitAtLast.symm (1, z)) = ((f.val z : A) : X) :=
    fun z => by
      change F0 f P _ = _
      rw [F0_apply, split_symm, unitInterval.symm_one, P_zero f P]
  have hd : deltaRep A B h b (F0zero f P) = f :=
    Subtype.ext (ContinuousMap.ext fun y => Subtype.ext (ht y))
  refine ⟨hb, ht, hd, ?_⟩
  show (⟦deltaRep A B h b (F0zero f P)⟧ : π_rel 0 A (BA A B) _) = _
  rw [hd]

end Zero

/-! ### The kernel/image equivalence -/

section BottomExact

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) (b : B)

/-- An actual relative nullhomotopy from equality in the defining quotient. -/
theorem exists_nullhomotopy {n : ℕ} (f : RelGenLoop n A (BA A B) (bA A B h b))
    (hx : Imap A B h b n ⟦f⟧ = ⟦RelGenLoop.const⟧) :
    Nonempty (ContinuousMap.HomotopyWith (iRep A B h b n f).val
      (RelGenLoop.const : RelGenLoop n X B b).val (fun k => k ∈ RelGenLoop n X B b)) :=
  Quotient.exact hx

/-- **Degree zero**, with no extension hypothesis: `I_0(x) = *_M ↔ ∃ y, Δ_0(y) = x`. -/
theorem bottom_iff_zero (x : π_rel 0 A (BA A B) (bA A B h b)) :
    Imap A B h b 0 x = ⟦RelGenLoop.const⟧ ↔ ∃ y, Delta A B h b 0 y = x := by
  constructor
  · induction x using Quotient.inductionOn with
    | h f =>
      intro hx
      obtain ⟨P⟩ := exists_nullhomotopy A B h b f hx
      exact ⟨_, (zero_spec f P).2.2.2⟩
  · rintro ⟨y, rfl⟩; exact StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.NestedZero.ID_eq_const A B h b 0 y

/-- **Every degree `n ≥ 0`**: under the source-boundary extension properties for `A` and `X`
in positive dimensions, `I_n(x) = *_M ↔ ∃ y ∈ N_{n+1}, Δ_n(y) = x`. -/
theorem bottom_iff (hA : ∀ d, 0 < d → SourceExt A d) (hX : ∀ d, 0 < d → SourceExt X d)
    (n : ℕ) (x : π_rel n A (BA A B) (bA A B h b)) :
    Imap A B h b n x = ⟦RelGenLoop.const⟧ ↔ ∃ y, Delta A B h b n y = x := by
  cases n with
  | zero => exact bottom_iff_zero A B h b x
  | succ m =>
    constructor
    · induction x using Quotient.inductionOn with
      | h f =>
        intro hx
        obtain ⟨P⟩ := exists_nullhomotopy A B h b f hx
        obtain ⟨V, hV0, hVP⟩ := exists_V f P (hA (m + 1) m.succ_pos)
        obtain ⟨U, hU0, hUh⟩ := hX (m + 1 + 1) (m + 1).succ_pos (F0 f P) (bdryX f P V hVP)
          (bdryX_spec f P V hV0 hVP).2.2.2.1
        exact ⟨_, (U_spec f P V hV0 hVP U hUh).2.2.2⟩
    · rintro ⟨y, rfl⟩; exact StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.NestedZero.ID_eq_const A B h b (m + 1) y

end BottomExact

end StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.NestedKernel

end
