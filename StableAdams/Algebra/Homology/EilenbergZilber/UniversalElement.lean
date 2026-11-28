module

public import Mathlib.Algebra.Group.End
public import StableAdams.Algebra.Homology.EilenbergZilber.TotalChains
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Natural maps of chains defined by universal elements

* `chi_natural`: classifying maps are natural, `chi (f s) = chi s ≫ f`;
* `nabla z S : CT S n →+ CD S n`, defined by model chains `z p q ∈ CD (M p q) n`;
  `aw w S : CD S n →+ CT S n`, by a model chain `w ∈ CT (M n n) n`; and
  `etaOp e S : CD S n →+ CD S (n + 1)`, by `e ∈ CD (M n n) (n + 1)`.
  All three are natural in `S`.
* The values on faces and generators are evaluations of the universal values
  (`nabla_dTgen`, `aw_dD_single`, `etaOp_dD_single`). This is the acyclic-models mechanism.
-/

noncomputable section

open CategoryTheory Opposite Simplicial SimplexCategory Finsupp

namespace StableAdams.EtaleHomotopyType

namespace Diag

variable {S S' : Bis}

lemma CDmap_comp {S'' : Bis} (g : S ⟶ S') (f : S' ⟶ S'') (n : ℕ) (c : CD S n) :
    CDmap (g ≫ f) n c = CDmap f n (CDmap g n c) := by
  simp only [CDmap, mapDomain.addMonoidHom_apply]
  rw [← mapDomain_comp]
  rfl

lemma CTmap_comp {S'' : Bis} (g : S ⟶ S') (f : S' ⟶ S'') (n : ℕ) (c : CT S n) :
    CTmap (g ≫ f) n c = CTmap f n (CTmap g n c) := by
  simp only [CTmap, mapDomain.addMonoidHom_apply]
  rw [← mapDomain_comp]
  rfl

/-- **Classifying maps are natural.** -/
lemma chi_natural (f : S ⟶ S') {p q : ℕ} (s : cell S p q) :
    chi S' ((f.app _).app _ s) = chi S s ≫ f := by
  ext m m' x
  exact (act_natural f x.1 x.2 s).symm

lemma ev_natural (f : S ⟶ S') {p q : ℕ} (s : cell S p q) (n : ℕ) (c : CD (M p q) n) :
    ev ((f.app _).app _ s) n c = CDmap f n (ev s n c) := by
  rw [ev, chi_natural, CDmap_comp]

lemma CTmap_chi_natural (f : S ⟶ S') {p q : ℕ} (s : cell S p q) (n : ℕ) (c : CT (M p q) n) :
    CTmap (chi S' ((f.app _).app _ s)) n c = CTmap f n (CTmap (chi S s) n c) := by
  rw [chi_natural, CTmap_comp]

lemma ev_univ {n : ℕ} (s : cell S n n) (z : ℤ) :
    ev s n (single (univ n n) z) = single s z := by
  rw [ev_single]
  exact congrArg (fun t => single t z) (act_id s)

/-! ### `nabla` -/

variable {n : ℕ}

/-- The total-to-diagonal map defined by model chains. -/
def nabla (z : ∀ p q, p + q = n → CD (M p q) n) (S : Bis) : CT S n →+ CD S n :=
  Finsupp.liftAddHom fun g => zmultiplesHom _ (ev g.2 n (z g.1.1.1 g.1.1.2 g.1.2))

lemma nabla_mkT (z : ∀ p q, p + q = n → CD (M p q) n) {p q : ℕ} (h : p + q = n)
    (s : cell S p q) (c : ℤ) : nabla z S (single (mkT p q h s) c) = c • ev s n (z p q h) := by
  simp [nabla]

/-- **Naturality of `nabla`.** -/
lemma nabla_natural (z : ∀ p q, p + q = n → CD (M p q) n) (f : S ⟶ S') (c : CT S n) :
    nabla z S' (CTmap f n c) = CDmap f n (nabla z S c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add, map_add]
  | single g z' =>
    obtain ⟨⟨⟨p, q⟩, h⟩, s⟩ := g
    change nabla z S' (CTmap f n (single (mkT p q h s) z')) =
      CDmap f n (nabla z S (single (mkT p q h s) z'))
    rw [CTmap_mkT, nabla_mkT, nabla_mkT, map_zsmul, ev_natural]

/-- `nabla` on any total chain of a model, evaluated at a cell. -/
lemma nabla_CTmap_chi (z : ∀ p q, p + q = n → CD (M p q) n) {p q : ℕ} (s : cell S p q)
    (c : CT (M p q) n) : nabla z S (CTmap (chi S s) n c) = ev s n (nabla z (M p q) c) :=
  nabla_natural z (chi S s) c

/-- **`nabla` of a face is the evaluation of `nabla` of the universal face.** -/
lemma nabla_dTgen {m : ℕ} (z : ∀ p q, p + q = m → CD (M p q) m) {p q : ℕ}
    (h : p + q = m + 1) (s : cell S p q) :
    nabla z S (dTgen m p q h s) = ev s m (nabla z (M p q) (dTgen m p q h (univ p q))) := by
  rw [← nabla_CTmap_chi, CTmap_dTgen, chi_univ]

/-! ### `aw` -/

/-- The diagonal-to-total map defined by a model chain. -/
def aw (w : CT (M n n) n) (S : Bis) : CD S n →+ CT S n :=
  Finsupp.liftAddHom fun s => zmultiplesHom _ (CTmap (chi S s) n w)

lemma aw_single (w : CT (M n n) n) (s : cell S n n) (c : ℤ) :
    aw w S (single s c) = c • CTmap (chi S s) n w := by
  simp [aw]

/-- **Naturality of `aw`.** -/
lemma aw_natural (w : CT (M n n) n) (f : S ⟶ S') (c : CD S n) :
    aw w S' (CDmap f n c) = CTmap f n (aw w S c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add, map_add]
  | single s z' =>
    rw [show CDmap f n (single s z') = single ((f.app _).app _ s) z' by
      simp [CDmap, mapDomain_single], aw_single, aw_single, map_zsmul, CTmap_chi_natural]

lemma aw_ev (w : CT (M n n) n) {p q : ℕ} (s : cell S p q) (c : CD (M p q) n) :
    aw w S (ev s n c) = CTmap (chi S s) n (aw w (M p q) c) :=
  aw_natural w (chi S s) c

/-- **`aw` of the faces of a cell is the evaluation of `aw` of the universal faces.** -/
lemma aw_dD_single {m : ℕ} (w : CT (M m m) m) (s : cell S (m + 1) (m + 1)) :
    aw w S (dD S m (single s 1)) =
      CTmap (chi S s) m (aw w _ (dD _ m (single (univ (m + 1) (m + 1)) 1))) := by
  rw [← aw_ev, ev_dD, ev_univ]

/-! ### `etaOp` -/

/-- The degree-raising operator defined by a model chain. -/
def etaOp (e : CD (M n n) (n + 1)) (S : Bis) : CD S n →+ CD S (n + 1) :=
  Finsupp.liftAddHom fun s => zmultiplesHom _ (ev s (n + 1) e)

lemma etaOp_single (e : CD (M n n) (n + 1)) (s : cell S n n) (c : ℤ) :
    etaOp e S (single s c) = c • ev s (n + 1) e := by
  simp [etaOp]

/-- **Naturality of `etaOp`.** -/
lemma etaOp_natural (e : CD (M n n) (n + 1)) (f : S ⟶ S') (c : CD S n) :
    etaOp e S' (CDmap f n c) = CDmap f (n + 1) (etaOp e S c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add, map_add]
  | single s z' =>
    rw [show CDmap f n (single s z') = single ((f.app _).app _ s) z' by
      simp [CDmap, mapDomain_single], etaOp_single, etaOp_single, map_zsmul, ev_natural]

lemma etaOp_ev (e : CD (M n n) (n + 1)) {p q : ℕ} (s : cell S p q) (c : CD (M p q) n) :
    etaOp e S (ev s n c) = ev s (n + 1) (etaOp e (M p q) c) :=
  etaOp_natural e (chi S s) c

lemma etaOp_dD_single {m : ℕ} (e : CD (M m m) (m + 1)) (s : cell S (m + 1) (m + 1)) :
    etaOp e S (dD S m (single s 1)) =
      ev s (m + 1) (etaOp e _ (dD _ m (single (univ (m + 1) (m + 1)) 1))) := by
  rw [← etaOp_ev, ev_dD, ev_univ]

/-! ### Augmentations -/

lemma aug_dD (c : CD S 1) : aug S (dD S 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', add_zero]
  | single s z =>
    rw [dD_single, map_sum]
    simp [Fin.sum_univ_two, aug_single]

end Diag

end StableAdams.EtaleHomotopyType
