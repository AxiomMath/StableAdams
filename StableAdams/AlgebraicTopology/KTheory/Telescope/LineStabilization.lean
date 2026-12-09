module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.ClassifyingMonoid
public import StableAdams.AlgebraicTopology.KTheory.Telescope.TrivialPlane
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Prepend-unit stabilization is adding a line

* `preEmb` (`a ↦ 4a+1`) and `ilEmb` (`0 ↦ 1`, `a ↦ 2a+3`): two odd embeddings carrying the prepend-unit matrix
  `diag(1, A)` and the interleaved sum `ℂ ⊕ A` to the same normal form `lineNF A` (`oddConjFun_preEmb`,
  `oddConjFun_ilEmb`), hence **`gConj_sInf`**: `gConj preEmb (sInf P) = gConj ilEmb (ℂ ⊕ P)`;
* **`sInfC_homotopic`**: for every family `f`, `sInf ∘ f ≃ ℂ ⊕ f` through the chain `unitRHomotopy`,
  `oddRotHomotopy preEmb`, `oddRotHomotopy ilEmb`; so in the monoid of classes **`vclass_sInf`**:
  `[sInf ∘ f] = [ℂ] + [f]` (prepend-unit stabilization is addition of the trivial line);
* `TCls X`: homotopy classes of maps `X → T` to the virtual-rank telescope (`telSetoid`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Function Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Two odd embeddings -/

/-- `a ↦ 4a + 1`. -/
def preEmb : OddEmb where
  g a := 4 * a + 1
  ginv i := (i - 1) / 4
  R i := decide (i % 4 = 1)
  hR i := by
    simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨(i - 1) / 4, by omega⟩, fun ⟨a, ha⟩ => by omega⟩
  hinv a := by omega
  hodd a := by omega
  S N := 4 * N + 4
  hS N a h := by omega
  hS2 N := by omega

/-- `0 ↦ 1`, `a ↦ 2a + 3`. -/
def ilEmb : OddEmb where
  g a := if a = 0 then 1 else 2 * a + 3
  ginv i := if i = 1 then 0 else (i - 3) / 2
  R i := decide (i = 1 ∨ (i % 2 = 1 ∧ 5 ≤ i))
  hR i := by
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨if i = 1 then 0 else (i - 3) / 2, ?_⟩
      split_ifs <;> omega
    · rintro ⟨a, rfl⟩
      split_ifs <;> omega
  hinv a := by split_ifs <;> omega
  hodd a := by split_ifs <;> omega
  S N := 2 * N + 4
  hS N a h := by split_ifs <;> omega
  hS2 N := by omega

/-! ### The common normal form -/

/-- `e₁ e₁ᴴ` plus `A` placed on the indices `4a + 5`. -/
def lineNF (A : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  if i = 1 ∧ j = 1 then 1 else if i % 4 = 1 ∧ 5 ≤ i ∧ j % 4 = 1 ∧ 5 ≤ j then A ((i - 5) / 4) ((j - 5) / 4) else 0

theorem preFun_eq (A : ℕ → ℕ → ℂ) (x y : ℕ) :
    preFun A x y = if x = 0 then (if y = 0 then 1 else 0) else (if y = 0 then 0 else A (x - 1) (y - 1)) := by
  rcases x with _ | x <;> rcases y with _ | y <;> rfl

theorem oddConjFun_preEmb (A : ℕ → ℕ → ℂ) (i j : ℕ) : oddConjFun preEmb (preFun A) i j = lineNF A i j := by
  simp only [oddConjFun, preEmb, decide_eq_true_eq, preFun_eq, lineNF]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega)

theorem oddConjFun_ilEmb (A : ℕ → ℕ → ℂ) (i j : ℕ) :
    oddConjFun ilEmb (ilGfun (preFun fun _ _ => 0) A) i j = lineNF A i j := by
  simp only [oddConjFun, ilEmb, decide_eq_true_eq, ilGfun, preFun_eq, lineNF]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega)

/-- The trivial line. -/
abbrev lineG : Ginf 1 := trivPlane 1

/-- **Prepend-unit and adding a line agree after the two odd re-embeddings.** -/
theorem gConj_sInf {n : ℕ} (P : Ginf n) :
    gConj preEmb (n + 1) (sInf P) = gConj ilEmb (n + 1) (reGfun (Nat.add_comm 1 n) (sumGinf lineG P)) := by
  apply Subtype.ext
  rw [gConj_val, gConj_val]
  funext i j
  exact (oddConjFun_preEmb P.1 i j).trans (oddConjFun_ilEmb P.1 i j).symm

/-! ### Families -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- `sInf ∘ f`. -/
def sInfC {n : ℕ} (f : C(X, Ginf n)) : C(X, Ginf (n + 1)) := ⟨fun x => sInf (f x), continuous_sInf.comp f.continuous⟩

/-- The constant trivial line. -/
def lineC : C(X, Ginf 1) := ContinuousMap.const X lineG

/-- **Prepend-unit stabilization is homotopic to adding a line.** -/
theorem sInfC_homotopic {n : ℕ} (f : C(X, Ginf n)) :
    (sInfC f).Homotopic (relabelC (Nat.add_comm 1 n) (sumC lineC f)) := by
  have h1 := htp_id (unitRHomotopy (n + 1)) (sInfC f)
  have h2 := htp_of (oddRotHomotopy preEmb (n + 1)) (sInfC f)
  have e : (gConj preEmb (n + 1)).comp (sInfC f) =
      (gConj ilEmb (n + 1)).comp (relabelC (Nat.add_comm 1 n) (sumC lineC f)) :=
    ContinuousMap.ext fun x => gConj_sInf (f x)
  rw [e] at h2
  have h3 := htp_of (oddRotHomotopy ilEmb (n + 1)) (relabelC (Nat.add_comm 1 n) (sumC lineC f))
  have h4 := htp_id (unitRHomotopy (n + 1)) (relabelC (Nat.add_comm 1 n) (sumC lineC f))
  exact ((h1.trans h2).trans h3.symm).trans h4.symm

/-- The class of the trivial line. -/
def vline : VectC X := ⟨1, ⟦lineC⟧⟩

/-- **In the monoid of classes, prepend-unit stabilization is addition of the trivial line.** -/
theorem vclass_sInf {n : ℕ} (f : C(X, Ginf n)) : (⟨n + 1, ⟦sInfC f⟧⟩ : VectC X) = vline + ⟨n, ⟦f⟧⟩ := by
  rw [vline, vadd_mk, sigma_re (Nat.add_comm 1 n) (sumC lineC f)]
  exact congrArg (Sigma.mk _) (Quotient.sound (sInfC_homotopic f))

/-! ### Virtual classes in the telescope -/

variable (X) in
/-- The homotopy relation on maps to the telescope. -/
def telSetoid : Setoid C(X, Tel) := ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

variable (X) in
/-- Homotopy classes of maps to the virtual-rank telescope. -/
abbrev TCls : Type := Quotient (telSetoid X)

end StableAdams.ConnectiveComplexKTheory.KGeom
