module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBar
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Simplicial homotopy groups of the homogeneous bar construction

For the simplicial homotopy
groups `StableAdams.GammaSpaceHomotopyTheory.KanCx.π` (the `RelStruct₀` quotient, multiplication in the last direction):

* `B A` is a Kan complex (it underlies the simplicial `ℤ`-module `BM A`; additive horn filling
  `StableAdams.ArithmeticFractureSquare.HornFillers.kanComplex_moduleCat`);
* `B A` has exactly one vertex `vtx A` (`vertex_eq`);
* `edgeLabel : (BM A)_1 ≃ A`, `[a₀, a₁] ↦ a₁ - a₀`; the class of a pointed `1`-simplex is its edge
  label, and this gives a group isomorphism `piOneEquiv A : π_1(B A) ≃* Multiplicative A`; the
  product is addition of labels, because a multiplication witness `[t₀, t₁, t₂]` has faces with
  labels `t₂ - t₁`, `t₂ - t₀`, `t₁ - t₀`;
* in degrees `≥ 2` a pointed simplex has every face zero, hence is the zero simplex, so
  `π_{n+2}(B A)` is trivial (`subsingleton_piHigh`).

The Kan property is
obtained from the additive horn filling for simplicial modules, since `B A` underlies a
simplicial `ℤ`-module. The `π_1` computation uses the actual `RelStruct₀`/`MulStruct` witnesses.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.HomogeneousBar

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx SSet SSet.PtSimplex

variable {A : Type u} [AddCommGroup A]

set_option linter.unusedSectionVars false

/-! ### Elements of `BM A` -/

/-- The class in `(BM A)_k` of a homogeneous tuple. -/
def mkB {k : ℕ} (t : Fin (k + 1) → A) : (BM A) _⦋k⦌ :=
  (Submodule.Quotient.mk t : (Fin (k + 1) → A) ⧸ diag A (Fin (k + 1)))

lemma mkB_surjective {k : ℕ} (z : (BM A) _⦋k⦌) : ∃ t : Fin (k + 1) → A, mkB t = z :=
  Submodule.Quotient.mk_surjective (diag A (Fin (k + 1))) z

lemma mkB_eq_zero_iff {k : ℕ} (t : Fin (k + 1) → A) : mkB t = 0 ↔ ∃ a : A, ∀ i, t i = a := by
  change (Submodule.Quotient.mk t : (Fin (k + 1) → A) ⧸ diag A (Fin (k + 1))) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_diag]

lemma mkB_eq_quot {k : ℕ} (t : Fin (k + 1) → A) : mkB t = (quot A).app (op ⦋k⦌) t := rfl

lemma δ_mkB {k : ℕ} (i : Fin (k + 2)) (t : Fin (k + 2) → A) :
    ((BM A).δ i).hom (mkB t) = mkB (t ∘ i.succAbove) := rfl

/-! ### The unique vertex -/

variable (A) in
/-- The vertex of `B A`. -/
noncomputable def vtx : (B A) _⦋0⦌ := zeroV (BM A)

/-- **`B A` has one vertex.** -/
lemma vertex_eq (v : (B A) _⦋0⦌) : v = vtx A := by
  obtain ⟨t, rfl⟩ := mkB_surjective (A := A) (k := 0) v
  exact (mkB_eq_zero_iff t).2 ⟨t 0, fun i => by fin_cases i; rfl⟩

noncomputable instance : Unique ((B A) _⦋0⦌) where
  default := vtx A
  uniq := vertex_eq

lemma bm_zero_eq (z : (BM A) _⦋0⦌) : z = 0 := vertex_eq z

/-! ### Edge labels -/

lemma diag_le_ker_edge :
    diag A (Fin 2) ≤ LinearMap.ker (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => A) 1 -
      LinearMap.proj 0) := by
  intro x hx
  obtain ⟨a, ha⟩ := (mem_diag x).1 hx
  simp [ha]

/-- The edge label `[a₀, a₁] ↦ a₁ - a₀` of a `1`-simplex of `B A`. -/
noncomputable def edgeLabel : (BM A) _⦋1⦌ →ₗ[ℤ] A :=
  (diag A (Fin 2)).liftQ _ diag_le_ker_edge

@[simp] lemma edgeLabel_mkB (t : Fin 2 → A) : edgeLabel (mkB t) = t 1 - t 0 := rfl

lemma edgeLabel_injective : Function.Injective (edgeLabel (A := A)) := by
  intro z w h
  obtain ⟨s, rfl⟩ := mkB_surjective z
  obtain ⟨t, rfl⟩ := mkB_surjective w
  rw [edgeLabel_mkB, edgeLabel_mkB] at h
  rw [mkB_eq_quot, mkB_eq_quot, quot_eq_iff]
  refine ⟨t 0 - s 0, funext fun i => ?_⟩
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [← sub_add_cancel (t 1) (t 0), ← h]
    abel

lemma edgeLabel_surjective : Function.Surjective (edgeLabel (A := A)) :=
  fun a => ⟨mkB ![0, a], by simp⟩

/-- Every face of a `1`-simplex of `B A` is the vertex. -/
lemma face_one_eq_zero (y : (BM A) _⦋1⦌) (i : Fin 2) : ((BM A).δ i).hom y = 0 :=
  bm_zero_eq _

/-! ### `π_1(B A) ≅ A` -/

/-- The label of a pointed `1`-simplex. -/
noncomputable def ptLabel (p : (B A).PtSimplex 1 (vtx A)) : A := edgeLabel (cyc p)

lemma ptLabel_eq_of_rel {p q : (B A).PtSimplex 1 (vtx A)} (h : Nonempty (KanCx.RelStruct₀ p q)) :
    ptLabel p = ptLabel q := by
  obtain ⟨w, h0, h1, h2⟩ := (nonempty_relStruct₀_iff p q).1 h
  obtain ⟨t, rfl⟩ := mkB_surjective w
  have h2' := h2 2 (by decide)
  rw [δ_mkB, mkB_eq_zero_iff] at h2'
  obtain ⟨a, ha⟩ := h2'
  unfold ptLabel
  rw [← h0, ← h1, δ_mkB, δ_mkB, edgeLabel_mkB, edgeLabel_mkB]
  have e0 := ha 0
  have e1 := ha 1
  simp only [Function.comp_apply] at e0 e1 ⊢
  change t 2 - t 1 = t 2 - t 0
  change t 0 = a at e0
  change t 1 = a at e1
  rw [e0, e1]

lemma ptLabel_injective : Function.Injective (ptLabel (A := A)) := by
  intro p q h
  have hc : cyc p = cyc q := edgeLabel_injective h
  rw [← ofCyc_cyc p, ← ofCyc_cyc q]
  congr 1

variable (A) in
/-- The label map `π_1(B A) → A`. -/
noncomputable def piOneLabel : π (B A) 1 (vtx A) → A :=
  Quotient.lift ptLabel fun _ _ h => ptLabel_eq_of_rel h

lemma piOneLabel_mk (p : (B A).PtSimplex 1 (vtx A)) : piOneLabel A (π.mk p) = ptLabel p := rfl

lemma ptLabel_of_mulStruct {p q r : (B A).PtSimplex 1 (vtx A)} {i : Fin 1}
    (h : MulStruct p q r i) : ptLabel r = ptLabel p + ptLabel q := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have h0 := congrArg SSet.yonedaEquiv h.δ_castSucc_castSucc_map
  have h1 := congrArg SSet.yonedaEquiv h.δ_succ_castSucc_map
  have h2 := congrArg SSet.yonedaEquiv h.δ_succ_succ_map
  rw [stdSimplex.yonedaEquiv_δ_comp] at h0 h1 h2
  obtain ⟨t, ht⟩ := mkB_surjective (A := A) (k := 2) (SSet.yonedaEquiv h.map)
  unfold ptLabel cyc
  rw [← h0, ← h1, ← h2]
  change edgeLabel (((BM A).δ _).hom (SSet.yonedaEquiv h.map)) =
    edgeLabel (((BM A).δ _).hom (SSet.yonedaEquiv h.map)) +
      edgeLabel (((BM A).δ _).hom (SSet.yonedaEquiv h.map))
  rw [← ht, δ_mkB, δ_mkB, δ_mkB, edgeLabel_mkB, edgeLabel_mkB, edgeLabel_mkB]
  change t 2 - t 0 = (t 1 - t 0) + (t 2 - t 1)
  abel

lemma piOneLabel_mul (a b : π (B A) 1 (vtx A)) :
    piOneLabel A (a * b) = piOneLabel A a + piOneLabel A b := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  obtain ⟨q, rfl⟩ := π.mk_surjective b
  rw [mul_def, mulAt_eq_of_mulStruct (mulStruct p q (Fin.last 0)), piOneLabel_mk, piOneLabel_mk,
    piOneLabel_mk]
  exact ptLabel_of_mulStruct (mulStruct p q (Fin.last 0))

lemma piOneLabel_bijective : Function.Bijective (piOneLabel A) := by
  refine ⟨fun a b h => ?_, fun a => ?_⟩
  · obtain ⟨p, rfl⟩ := π.mk_surjective a
    obtain ⟨q, rfl⟩ := π.mk_surjective b
    rw [ptLabel_injective h]
  · obtain ⟨y, hy⟩ := edgeLabel_surjective (A := A) a
    refine ⟨π.mk (ofCyc y fun i => face_one_eq_zero y i), ?_⟩
    change edgeLabel (cyc (ofCyc (n := 0) y _)) = a
    rw [cyc_ofCyc, hy]

variable (A) in
/-- The label homomorphism `π_1(B A) →* Multiplicative A`. -/
noncomputable def piOneHom : π (B A) 1 (vtx A) →* Multiplicative A where
  toFun a := Multiplicative.ofAdd (piOneLabel A a)
  map_one' := by
    have h := piOneLabel_mul (A := A) 1 1
    rw [one_mul] at h
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1
    exact left_eq_add.mp h
  map_mul' a b := by
    rw [piOneLabel_mul]; rfl

variable (A) in
/-- **`π_1(B A) ≅ A`**, as groups (`A` written multiplicatively). -/
noncomputable def piOneEquiv : π (B A) 1 (vtx A) ≃* Multiplicative A :=
  MulEquiv.ofBijective (piOneHom A)
    ((Multiplicative.ofAdd (α := A)).bijective.comp (piOneLabel_bijective (A := A)))

/-! ### Higher homotopy groups vanish -/

/-- In degrees `≥ 2`, a simplex all of whose faces vanish is zero. -/
lemma eq_zero_of_faces {n : ℕ} (y : (BM A) _⦋n + 2⦌) (hy : ∀ i, ((BM A).δ i).hom y = 0) :
    y = 0 := by
  obtain ⟨t, rfl⟩ := mkB_surjective y
  have h0 := hy 0
  have hl := hy (Fin.last _)
  rw [δ_mkB, mkB_eq_zero_iff] at h0 hl
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := hl
  simp only [Function.comp_apply, Fin.succAbove_zero, Fin.succAbove_last] at ha hb
  have hab : a = b := by
    have e1 := ha 0
    have e2 := hb 1
    rw [← e1, ← e2]
    congr 1
  refine (mkB_eq_zero_iff t).2 ⟨a, fun j => ?_⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rw [hab, ← hb 0]; rfl
  · exact ha j

lemma subsingleton_ptHigh (n : ℕ) : Subsingleton ((B A).PtSimplex (n + 2) (vtx A)) := by
  constructor
  intro p q
  rw [← ofCyc_cyc p, ← ofCyc_cyc q]
  congr 1
  rw [eq_zero_of_faces _ (cyc_face p), eq_zero_of_faces _ (cyc_face q)]

/-- **`π_{n+2}(B A) = 0`.** -/
instance subsingleton_piHigh (n : ℕ) : Subsingleton (π (B A) (n + 2) (vtx A)) := by
  have := subsingleton_ptHigh (A := A) n
  constructor
  intro a b
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  obtain ⟨q, rfl⟩ := π.mk_surjective b
  rw [Subsingleton.elim p q]

end StableAdams.ArithmeticFractureSquare.HomogeneousBar
