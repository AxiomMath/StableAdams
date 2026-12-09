module

public import StableAdams.Topology.CWComplex.Classical.CellwiseExtension
public import StableAdams.Topology.Grassmannian.Schubert.LinearAlgebra
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Shift
import StableAdams.Topology.VectorBundle.Classification.Complement
import StableAdams.Topology.Grassmannian.Schubert.CWComplex
import StableAdams.Topology.Grassmannian.Schubert.TopLeftBlock
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Topological homotopy extension along the actual stage maps of the telescope

The stage chain of `T` is linked by `eT = aG ∘ sG` (append a zero after prepending a unit line). Homotopy extension
along it is proved on the actual projection Grassmannians, for maps into an arbitrary space:

* **`cellExt_I`**: the trivial cell input `CellExt m Y I {0}` (every map on `Sᵐ⁻¹ × I ∪ Dᵐ × {0}` extends over
  `Dᵐ × I`), from the radial retraction `hasHomotopyExtensionProperty_sphere_closedBall`;
* **`aG_htp_extend`**: homotopy extension along `aG` (Schubert subcomplex `aGSub`, `relCW_extend`);
* `revc P = (1 - P)` with reversed indices, `revc_mem`, `revc_revc`, and **`revc_pre`**:
  `revc (diag(1, P)) = diag(revc P, 0)`: complement-reversal conjugates `sG` into `aG`;
* **`sG_htp_extend`**: homotopy extension along `sG`, transported from `aG_htp_extend` along `revc`;
* **`eT_htp_extend`**, **`eT_htp_extend_cont`**: homotopy extension along the composite stage map `aG ∘ sG`, ambient and on
  continuous maps.
-/

noncomputable section

open Matrix Metric Set Topology StableAdams.ConnectiveComplexKTheory.KGeom unitInterval StableAdams.SectionedFibrationClassification.Schubert Topology.RelCWComplex

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

local notation "Mat" N => Matrix (Fin N) (Fin N) ℂ

/-! ### The trivial cell input -/

/-- **Every map on `Sᵐ⁻¹ × I ∪ Dᵐ × {0}` extends over `Dᵐ × I`.** -/
theorem cellExt_I (m : ℕ) (Y : Type*) [TopologicalSpace Y] : CellExt m Y I {0} := by
  classical
  intro f hf
  have hD : ∀ x : closedBall (0 : Fin m → ℝ) 1, ((x : Fin m → ℝ), (0 : I)) ∈
      sphere (0 : Fin m → ℝ) 1 ×ˢ univ ∪ closedBall (0 : Fin m → ℝ) 1 ×ˢ ({0} : Set I) :=
    fun x => Or.inr ⟨x.2, rfl⟩
  let F0 : C(closedBall (0 : Fin m → ℝ) 1, Y) :=
    ⟨fun x => f (x.1, 0), hf.comp_continuous (continuous_subtype_val.prodMk continuous_const) hD⟩
  let A : Set (closedBall (0 : Fin m → ℝ) 1) := Subtype.val ⁻¹' sphere (0 : Fin m → ℝ) 1
  have hA : ∀ q : I × A, ((q.2.1.1 : Fin m → ℝ), q.1) ∈
      sphere (0 : Fin m → ℝ) 1 ×ˢ univ ∪ closedBall (0 : Fin m → ℝ) 1 ×ˢ ({0} : Set I) :=
    fun q => Or.inl ⟨q.2.2, trivial⟩
  let H : C(I × A, Y) := ⟨fun q => f (q.2.1.1, q.1), hf.comp_continuous
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst) hA⟩
  obtain ⟨G, hG0, hGA⟩ :=
    TauCeti.hasHomotopyExtensionProperty_sphere_closedBall.exists_extension_of_isClosed
      (isClosed_sphere.preimage continuous_subtype_val) F0 H (fun a => rfl)
  let g : (Fin m → ℝ) × I → Y := fun q =>
    if h : q.1 ∈ closedBall (0 : Fin m → ℝ) 1 then G (q.2, ⟨q.1, h⟩) else f q
  refine ⟨g, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun q : ↥(closedBall (0 : Fin m → ℝ) 1 ×ˢ (univ : Set I)) =>
        G (q.1.2, ⟨q.1.1, q.2.1⟩) :=
      G.continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
    refine hc.congr fun q => ?_
    simp only [Set.domRestrict, g, q.2.1, ↓reduceDIte]
  · rintro ⟨x, t⟩ (⟨hx, -⟩ | ⟨hx, ht⟩)
    · have hxb : x ∈ closedBall (0 : Fin m → ℝ) 1 := sphere_subset_closedBall hx
      simp only [g, hxb, ↓reduceDIte]
      exact hGA t ⟨⟨x, hxb⟩, hx⟩
    · obtain rfl : t = 0 := ht
      simp only [g, hx, ↓reduceDIte]
      exact hG0 ⟨x, hx⟩

/-! ### Homotopy extension along `aG` -/

/-- **Homotopy extension along `aG`**, ambient form. -/
theorem aG_htp_extend (k M : ℕ) {Y : Type*} [TopologicalSpace Y]
    {h : (Mat M) × I → Y} (hh : ContinuousOn h (Grass k M ×ˢ univ))
    {F : (Mat (M + 1)) × I → Y} (hF : ContinuousOn F (Grass k (M + 1) ×ˢ {0}))
    (hc : ∀ P : Grass k M, F (AA P.1, 0) = h (P.1, 0)) :
    ∃ H : (Mat (M + 1)) × I → Y, ContinuousOn H (Grass k (M + 1) ×ˢ univ) ∧
      (∀ P : Grass k M, ∀ t, H (AA P.1, t) = h (P.1, t)) ∧ EqOn H F (Grass k (M + 1) ×ˢ {0}) := by
  let _ := grassCW k (M + 1)
  have := finite_grassCW k (M + 1)
  let A := aGSub k M
  have hA : (A : Set (Mat (M + 1))) = imAG k M := rfl
  let H₀ : (Mat (M + 1)) × I → Y := fun q => h (tl q.1, q.2)
  have hH₀ : ContinuousOn H₀ ((A : Set _) ×ˢ univ) := by
    refine hh.comp ((continuous_tl.comp continuous_fst).prodMk continuous_snd).continuousOn ?_
    rintro ⟨_, t⟩ ⟨⟨P, hP, rfl⟩, -⟩
    exact ⟨by simpa using hP, trivial⟩
  have hH₀E : EqOn H₀ F ((A : Set _) ×ˢ {0}) := by
    rintro ⟨_, t⟩ ⟨⟨P, hP, rfl⟩, ht⟩
    obtain rfl : t = 0 := ht
    simp only [H₀, tl_AA]
    exact (hc ⟨P, hP⟩).symm
  obtain ⟨H, h1, h2, h3⟩ := relCW_extend A isClosed_singleton hH₀ hF hH₀E fun m _ _ => cellExt_I m Y
  refine ⟨H, h1, fun P t => ?_, h3⟩
  have hm : (AA P.1 : Mat (M + 1)) ∈ (A : Set _) := ⟨P.1, P.2, rfl⟩
  rw [h2 ⟨hm, trivial⟩]
  change h (tl (AA P.1), t) = _
  rw [tl_AA]

/-! ### Complement-reversal conjugates `sG` into `aG` -/

/-- The complement `1 - P` with reversed indices. -/
def revc {N : ℕ} (P : Mat N) : Mat N := (1 - P).submatrix Fin.rev Fin.rev

theorem continuous_revc {N : ℕ} : Continuous (revc : (Mat N) → Mat N) :=
  continuous_pi fun i => continuous_pi fun j => (continuous_const.sub continuous_id).matrix_elem i.rev j.rev

theorem revc_revc {N : ℕ} (P : Mat N) : revc (revc P) = P := by
  ext i j
  simp [revc, Matrix.one_apply, Fin.rev_inj]

theorem revc_mem {a b N : ℕ} {P : Mat N} (hP : P ∈ Grass a N) (h : a + b = N) : revc P ∈ Grass b N := by
  obtain ⟨hpp, hps, hpt⟩ := mem_grass_iff.1 hP
  have hsub : ∀ X : Mat N, (X.submatrix Fin.rev Fin.rev) = X.submatrix Fin.revPerm Fin.revPerm := fun _ => rfl
  refine mem_grass_iff.2 ⟨?_, ?_, ?_⟩
  · rw [revc, hsub, Matrix.submatrix_mul_equiv, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hpp, sub_self, sub_zero]
  · rw [revc, Matrix.conjTranspose_submatrix, conjTranspose_sub, conjTranspose_one, hps]
  · have htr : ((1 - P).submatrix Fin.rev Fin.rev).trace = (1 - P).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
    rw [revc, htr, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hpt, ← h]
    push_cast
    ring

/-- **`revc (diag(1, P)) = diag(revc P, 0)`.** -/
theorem revc_pre {N : ℕ} (P : Mat N) : revc (pre P) = AA (revc P) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [revc]
    | cast j => simp [revc, Fin.rev_castSucc]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [revc, appCol, Matrix.one_apply, Fin.rev_castSucc]
    | cast j => simp [revc, appCol, Matrix.one_apply, Fin.rev_castSucc]

theorem pre_eq_revc {N : ℕ} (P : Mat N) : pre P = revc (AA (revc P)) := by
  rw [← revc_pre, revc_revc]

/-! ### Homotopy extension along `sG` and along `eT = aG ∘ sG` -/

/-- **Homotopy extension along `sG`**, ambient form. -/
theorem sG_htp_extend (n N : ℕ) {Y : Type*} [TopologicalSpace Y]
    {h : (Mat N) × I → Y} (hh : ContinuousOn h (Grass n N ×ˢ univ))
    {F : (Mat (N + 1)) × I → Y} (hF : ContinuousOn F (Grass (n + 1) (N + 1) ×ˢ {0}))
    (hc : ∀ P : Grass n N, F (pre P.1, 0) = h (P.1, 0)) :
    ∃ H : (Mat (N + 1)) × I → Y, ContinuousOn H (Grass (n + 1) (N + 1) ×ˢ univ) ∧
      (∀ P : Grass n N, ∀ t, H (pre P.1, t) = h (P.1, t)) ∧ EqOn H F (Grass (n + 1) (N + 1) ×ˢ {0}) := by
  by_cases hnN : n ≤ N
  swap
  · refine ⟨fun q => F (q.1, 0), ?_, fun P => absurd (grass_le P) hnN, fun ⟨x, t⟩ hq => ?_⟩
    · exact hF.comp (continuous_fst.prodMk continuous_const).continuousOn fun q hq => ⟨hq.1, rfl⟩
    · obtain rfl : t = 0 := hq.2
      rfl
  let h' : (Mat N) × I → Y := fun q => h (revc q.1, q.2)
  have hh' : ContinuousOn h' (Grass (N - n) N ×ˢ univ) :=
    hh.comp ((continuous_revc.comp continuous_fst).prodMk continuous_snd).continuousOn fun q hq =>
      ⟨revc_mem hq.1 (by omega), trivial⟩
  let F' : (Mat (N + 1)) × I → Y := fun q => F (revc q.1, q.2)
  have hF' : ContinuousOn F' (Grass (N - n) (N + 1) ×ˢ {0}) :=
    hF.comp ((continuous_revc.comp continuous_fst).prodMk continuous_snd).continuousOn fun q hq =>
      ⟨revc_mem hq.1 (by omega), hq.2⟩
  have hc' : ∀ Q : Grass (N - n) N, F' (AA Q.1, 0) = h' (Q.1, 0) := by
    intro Q
    have hP : revc Q.1 ∈ Grass n N := revc_mem Q.2 (by omega)
    change F (revc (AA Q.1), 0) = h (revc Q.1, 0)
    have e : revc (AA Q.1) = pre (revc Q.1) := by rw [pre_eq_revc, revc_revc]
    rw [e]
    exact hc ⟨_, hP⟩
  obtain ⟨H', h1, h2, h3⟩ := aG_htp_extend (N - n) N hh' hF' hc'
  refine ⟨fun q => H' (revc q.1, q.2), ?_, fun P t => ?_, fun q hq => ?_⟩
  · exact h1.comp ((continuous_revc.comp continuous_fst).prodMk continuous_snd).continuousOn fun q hq =>
      ⟨revc_mem hq.1 (by omega), trivial⟩
  · have hQ : revc P.1 ∈ Grass (N - n) N := revc_mem P.2 (by omega)
    change H' (revc (pre P.1), t) = h (P.1, t)
    rw [revc_pre]
    refine (h2 ⟨_, hQ⟩ t).trans ?_
    change h (revc (revc P.1), t) = _
    rw [revc_revc]
  · have hr := h3 (show (revc q.1, q.2) ∈ Grass (N - n) (N + 1) ×ˢ ({0} : Set I) from
      ⟨revc_mem hq.1 (by omega), hq.2⟩)
    change H' (revc q.1, q.2) = F q
    rw [hr]
    change F (revc (revc q.1), q.2) = F q
    rw [revc_revc]

/-- **Homotopy extension along the stage map `aG ∘ sG`**, ambient form. -/
theorem eT_htp_extend (n N : ℕ) {Y : Type*} [TopologicalSpace Y]
    {h : (Mat N) × I → Y} (hh : ContinuousOn h (Grass n N ×ˢ univ))
    {F : (Mat (N + 2)) × I → Y} (hF : ContinuousOn F (Grass (n + 1) (N + 2) ×ˢ {0}))
    (hc : ∀ P : Grass n N, F (AA (pre P.1), 0) = h (P.1, 0)) :
    ∃ H : (Mat (N + 2)) × I → Y, ContinuousOn H (Grass (n + 1) (N + 2) ×ˢ univ) ∧
      (∀ P : Grass n N, ∀ t, H (AA (pre P.1), t) = h (P.1, t)) ∧
      EqOn H F (Grass (n + 1) (N + 2) ×ˢ {0}) := by
  let F₁ : (Mat (N + 1)) × I → Y := fun q => F (AA q.1, q.2)
  have hF₁ : ContinuousOn F₁ (Grass (n + 1) (N + 1) ×ˢ {0}) :=
    hF.comp ((continuous_appRow.comp (continuous_appCol.comp continuous_fst)).prodMk continuous_snd).continuousOn
      fun q hq => ⟨(aG ⟨q.1, hq.1⟩).2, hq.2⟩
  obtain ⟨H₁, h1, h2, h3⟩ := sG_htp_extend n N hh hF₁ hc
  obtain ⟨H, k1, k2, k3⟩ := aG_htp_extend (n + 1) (N + 1) h1 hF fun X =>
    (h3 (show ((X.1 : Mat (N + 1)), (0 : I)) ∈ Grass (n + 1) (N + 1) ×ˢ ({0} : Set I) from
      ⟨X.2, Set.mem_singleton _⟩)).symm
  exact ⟨H, k1, fun P t => (k2 (sG P) t).trans (h2 P t), k3⟩

/-- **Homotopy extension along the stage map `aG ∘ sG`**, on continuous maps. -/
theorem eT_htp_extend_cont (n N : ℕ) {Y : Type*} [TopologicalSpace Y] (h : C(Grass n N × I, Y))
    (F : C(Grass (n + 1) (N + 2), Y)) (hc : ∀ P : Grass n N, F (aG (sG P)) = h (P, 0)) :
    ∃ H : C(Grass (n + 1) (N + 2) × I, Y),
      (∀ (P : Grass n N) (t : I), H (aG (sG P), t) = h (P, t)) ∧ ∀ X, H (X, 0) = F X := by
  classical
  rcases isEmpty_or_nonempty (Grass (n + 1) (N + 2)) with h0 | h0
  · refine ⟨⟨fun q => isEmptyElim q.1, ?_⟩, fun P _ => isEmptyElim (aG (sG P)), fun X => isEmptyElim X⟩
    exact continuous_def.2 fun s _ => by
      rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty
  obtain ⟨X0⟩ := h0
  let y0 : Y := F X0
  let ha : (Mat N) × I → Y := fun q => if hq : q.1 ∈ Grass n N then h (⟨q.1, hq⟩, q.2) else y0
  let Fa : (Mat (N + 2)) × I → Y := fun q => if hq : q.1 ∈ Grass (n + 1) (N + 2) then F ⟨q.1, hq⟩ else y0
  have hha : ContinuousOn ha (Grass n N ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc' : Continuous fun q : ↥(Grass n N ×ˢ (univ : Set I)) => h (⟨q.1.1, q.2.1⟩, q.1.2) :=
      h.continuous.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val))
    refine hc'.congr fun q => ?_
    simp only [Set.domRestrict, ha, q.2.1, ↓reduceDIte]
  have hFa : ContinuousOn Fa (Grass (n + 1) (N + 2) ×ˢ {0}) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc' : Continuous fun q : ↥(Grass (n + 1) (N + 2) ×ˢ ({0} : Set I)) => F ⟨q.1.1, q.2.1⟩ :=
      F.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    refine hc'.congr fun q => ?_
    simp only [Set.domRestrict, Fa, q.2.1, ↓reduceDIte]
  have hca : ∀ P : Grass n N, Fa (AA (pre P.1), 0) = ha (P.1, 0) := by
    intro P
    have hm : AA (pre P.1) ∈ Grass (n + 1) (N + 2) := (aG (sG P)).2
    simp only [Fa, ha, hm, P.2, ↓reduceDIte]
    exact hc P
  obtain ⟨Ha, h1, h2, h3⟩ := eT_htp_extend n N hha hFa hca
  refine ⟨⟨fun q => Ha (q.1.1, q.2), ?_⟩, fun P t => ?_, fun X => ?_⟩
  · exact h1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun q => ⟨q.1.2, trivial⟩
  · change Ha (AA (pre P.1), t) = _
    rw [h2 P t]
    simp only [ha, P.2, ↓reduceDIte]
  · change Ha (X.1, 0) = _
    rw [h3 (show ((X.1 : Mat (N + 2)), (0 : I)) ∈ Grass (n + 1) (N + 2) ×ˢ ({0} : Set I) from
      ⟨X.2, Set.mem_singleton _⟩)]
    simp only [Fa, X.2, ↓reduceDIte]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
