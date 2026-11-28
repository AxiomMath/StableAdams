module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.FreeLength
public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.UniverseZero.LatchingUnion
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.SimplexCategoryBar
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Attachment
import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.ContractibleCategory
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.CellularComparison
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizationUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The nerve of a category with a free length retracts onto its graph

For a category `C` with a free length `L` (`FreeLen`), let `Fl L 1 ⊆ N C` be the simplices of
total length `≤ 1`: the *graph* of `C` (vertices, generator edges and their degeneracies).

* `UStep`, `len_ar_ustep`: chains whose consecutive arrows have length one;
* `chain_ext`: a simplex is determined by its endpoints, its total arrow, and the lengths of its
  initial arrows (unique splitting);
* `exists_chain`: every arrow of length `n` is the total arrow of a unit-step `n`-simplex;
* `chi τ : Δ[k + 2] ⟶ N C` for a unit-step `(k + 2)`-simplex `τ`; `chi_mem_Fl_iff`: a point of
  `Δ[k + 2]` lands in `Fl L (k + 1)` iff it lies in `qFace k`;
* **`Fl_step_weak`**: `Fl L (k + 1) ⊆ Fl L (k + 2)` is weak (attaching the cells `chi τ` along
  the weakly contractible `qFace k ⊆ Δ[k + 2]`, `cell_step_weak`);
* **`Fl_one_weak`**: `Fl L 1 ⊆ N C` is weak (exhaustive length filtration).

For a path category this is the classical fact that the nerve of a free category is weakly
equivalent to the graph it is free on.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration

open StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

variable {C : Type u} [Category.{u} C] (L : FreeLen C)

lemma FreeLen.len_eqToHom {x y : C} (e : x = y) : L.len (eqToHom e) = 0 := by
  subst e; exact L.len_id x

section Chains

variable {n : ℕ}

/-- Chains whose consecutive arrows have length one. -/
def UStep (τ : ComposableArrows C n) : Prop :=
  ∀ (i : ℕ) (hi : i < n), L.len (τ.map' i (i + 1)) = 1

lemma len_map'_ustep {τ : ComposableArrows C n} (hτ : UStep L τ) (i : ℕ) :
    ∀ (j : ℕ) (hij : i ≤ j) (hj : j ≤ n), L.len (τ.map' i j hij hj) = j - i := by
  intro j
  induction j with
  | zero =>
    intro hij hj
    obtain rfl : i = 0 := by omega
    rw [τ.map'_self 0, L.len_id]
  | succ j ih =>
    intro hij hj
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rw [τ.map'_self (j + 1) hj, L.len_id]; simp
    · rw [τ.map'_comp i j (j + 1) (by omega) (by omega) hj, L.len_comp, ih (by omega) (by omega),
        hτ j (by omega)]
      omega

lemma len_ar_ustep {τ : ComposableArrows C n} (hτ : UStep L τ) (a b : Fin (n + 1)) (h : a ≤ b) :
    L.len (ar τ a b h) = b.val - a.val :=
  len_map'_ustep L hτ a.val b.val h (Nat.lt_succ_iff.1 b.isLt)

lemma ar_heq (τ : ComposableArrows C n) {a a' b b' : Fin (n + 1)} (ha : a = a') (hb : b = b')
    (h : a ≤ b) (h' : a' ≤ b') : HEq (ar τ a b h) (ar τ a' b' h') := by
  subst ha hb; rfl

/-- **A simplex is determined by its endpoints, its total arrow and the lengths of its initial
arrows.** -/
lemma chain_ext {τ τ' : ComposableArrows C n} (h0 : τ.obj 0 = τ'.obj 0)
    (hl : τ.obj (Fin.last n) = τ'.obj (Fin.last n))
    (hf : HEq (ar τ 0 (Fin.last n) (Fin.zero_le _)) (ar τ' 0 (Fin.last n) (Fin.zero_le _)))
    (hlen : ∀ i, L.len (ar τ 0 i (Fin.zero_le _)) = L.len (ar τ' 0 i (Fin.zero_le _))) :
    τ = τ' := by
  have hpt : ∀ i : Fin (n + 1), τ.obj i = τ'.obj i ∧
      HEq (ar τ 0 i (Fin.zero_le _)) (ar τ' 0 i (Fin.zero_le _)) := by
    intro i
    have e := (ar_comp τ 0 i (Fin.last n) (Fin.zero_le _) (Fin.le_last _)).symm
    have e' := (ar_comp τ' 0 i (Fin.last n) (Fin.zero_le _) (Fin.le_last _)).symm
    obtain ⟨h1, h2, -⟩ := L.uniqH _ _ _ _ h0 hl (by rw [e, e']; exact hf) (hlen i)
    exact ⟨h1, h2⟩
  refine ComposableArrows.ext (fun i => (hpt i).1) fun i hi => ?_
  refine (conj_eqToHom_iff_heq _ _ (hpt _).1 (hpt _).1).2 ?_
  have e := (ar_comp τ 0 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.zero_le _)
    (by simp [Fin.le_def])).symm
  have e' := (ar_comp τ' 0 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.zero_le _)
    (by simp [Fin.le_def])).symm
  exact (L.uniqH _ _ _ _ h0 (hpt ⟨i + 1, by omega⟩).1
    (by rw [e, e']; exact (hpt _).2) (hlen _)).2.2

lemma heq_comp_eqToHom {x y y' z z' : C} (g : x ⟶ y) (e : y' = y) (u : y' ⟶ z') (h : y ⟶ z)
    (ez : z' = z) (hu : HEq u h) : HEq ((g ≫ eqToHom e.symm) ≫ u) (g ≫ h) := by
  subst e ez
  rw [eq_of_heq hu]
  simp

/-- **Every arrow of length `n` is the total arrow of a unit-step `n`-simplex.** -/
lemma exists_chain (n : ℕ) : ∀ {x z : C} (f : x ⟶ z), L.len f = n →
    ∃ τ : ComposableArrows C n, UStep L τ ∧ ∃ (_ : τ.obj 0 = x) (_ : τ.obj (Fin.last n) = z),
      HEq (ar τ 0 (Fin.last n) (Fin.zero_le _)) f := by
  induction n with
  | zero =>
    intro x z f hf
    obtain ⟨rfl, hf'⟩ := L.eq_id f hf
    refine ⟨ComposableArrows.mk₀ x, fun i hi => absurd hi (by omega), rfl, rfl, ?_⟩
    rw [eq_of_heq hf']
    exact heq_of_eq (ar_self _ 0)
  | succ n ih =>
    intro x z f hf
    obtain ⟨y, g, h, rfl, hg⟩ := L.split f 1 (by omega)
    have hh : L.len h = n := by rw [L.len_comp] at hf; omega
    obtain ⟨τ, hτ, h0, hl, hτf⟩ := ih h hh
    refine ⟨τ.precomp (g ≫ eqToHom h0.symm), ?_, rfl, hl, ?_⟩
    · intro i hi
      rcases i with _ | i
      · change L.len (g ≫ eqToHom h0.symm) = 1
        rw [L.len_comp, hg, L.len_eqToHom]
      · change L.len (τ.map' i (i + 1)) = 1
        exact hτ i (by omega)
    · rw [ar_comp _ 0 ⟨1, by omega⟩ (Fin.last (n + 1)) (Fin.zero_le _) (Fin.le_last _)]
      change HEq ((g ≫ eqToHom h0.symm) ≫ ar τ 0 (Fin.last n) (Fin.zero_le _)) _
      exact heq_comp_eqToHom g h0 _ h hl hτf

end Chains

/-! ### The cells -/

section Cells

variable (k : ℕ)

/-- **The cells**: unit-step `(k + 2)`-simplices. -/
abbrev Cel : Type u := {τ : ComposableArrows C (k + 2) // UStep L τ}

/-- The characteristic map of a cell. -/
abbrev chi (τ : Cel L k) : (Δ[k + 2] : SSet.{u}) ⟶ nerve C :=
  SSet.yonedaEquiv.symm (show (nerve C) _⦋k + 2⦌ from τ.1)

variable {L k}

lemma chi_app (τ : Cel L k) {d : ℕ} (θ : (Δ[k + 2] : SSet.{u}) _⦋d⦌) :
    (chi L k τ).app (op ⦋d⦌) θ = (nerve C).map (SSet.stdSimplex.objEquiv θ).op τ.1 := rfl

lemma ar_chi (τ : Cel L k) {d : ℕ} (θ : (Δ[k + 2] : SSet.{u}) _⦋d⦌) (i j : Fin (d + 1))
    (h : i ≤ j) :
    ar ((chi L k τ).app (op ⦋d⦌) θ) i j h =
      ar τ.1 (θ i) (θ j) (SSet.stdSimplex.monotone_apply θ h) :=
  ar_nerveMap τ.1 (SSet.stdSimplex.objEquiv θ) i j h

lemma len_ar_chi (τ : Cel L k) {d : ℕ} (θ : (Δ[k + 2] : SSet.{u}) _⦋d⦌) (i j : Fin (d + 1))
    (h : i ≤ j) :
    L.len (ar ((chi L k τ).app (op ⦋d⦌) θ) i j h) = (θ j).val - (θ i).val := by
  rw [ar_chi]; exact len_ar_ustep L τ.2 _ _ _

lemma tl_chi (τ : Cel L k) {d : ℕ} (θ : (Δ[k + 2] : SSet.{u}) _⦋d⦌) :
    tl L ((chi L k τ).app (op ⦋d⦌) θ) = (θ (Fin.last d)).val - (θ 0).val :=
  len_ar_chi τ θ _ _ _

lemma chi_mem_Fl_iff (τ : Cel L k) {d : ℕ} (θ : (Δ[k + 2] : SSet.{u}) _⦋d⦌) :
    (chi L k τ).app (op ⦋d⦌) θ ∈ (Fl L (k + 1)).obj (op ⦋d⦌) ↔ θ ∈ (qFace.{u} k).obj _ := by
  rw [mem_Fl, tl_chi, mem_qFace]
  have h1 := (θ (Fin.last d)).isLt
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h0, hl⟩ := hc
    rw [h0, hl] at h
    simp at h
  · rintro (h | h)
    · have : (θ 0).val ≠ 0 := fun e => h (Fin.ext e)
      omega
    · have : (θ (Fin.last d)).val ≠ k + 2 := fun e => h (Fin.ext e)
      omega

lemma chi_mem_Fl (τ : Cel L k) {d : ℕ} (θ : (Δ[k + 2] : SSet.{u}) _⦋d⦌) :
    (chi L k τ).app (op ⦋d⦌) θ ∈ (Fl L (k + 2)).obj (op ⦋d⦌) := by
  rw [mem_Fl, tl_chi]
  have h1 := (θ (Fin.last d)).isLt
  omega

/-- Joint injectivity of the cells off `qFace`. -/
lemma chi_inj (τ τ' : Cel L k) {d : ℕ} (θ θ' : (Δ[k + 2] : SSet.{u}) _⦋d⦌)
    (hθ : θ ∉ (qFace.{u} k).obj _) (hθ' : θ' ∉ (qFace.{u} k).obj _)
    (e : (chi L k τ).app (op ⦋d⦌) θ = (chi L k τ').app (op ⦋d⦌) θ') : τ = τ' ∧ θ = θ' := by
  rw [mem_qFace] at hθ hθ'
  push Not at hθ hθ'
  obtain ⟨a0, al⟩ := hθ
  obtain ⟨a0', al'⟩ := hθ'
  have hT : τ = τ' := by
    apply Subtype.ext
    refine chain_ext L ?_ ?_ ?_ ?_
    · have := congrArg (fun s : ComposableArrows C d => s.obj 0) e
      change τ.1.obj (θ 0) = τ'.1.obj (θ' 0) at this
      rwa [a0, a0'] at this
    · have := congrArg (fun s : ComposableArrows C d => s.obj (Fin.last d)) e
      change τ.1.obj (θ (Fin.last d)) = τ'.1.obj (θ' (Fin.last d)) at this
      rwa [al, al'] at this
    · have h1 : HEq (ar ((chi L k τ).app (op ⦋d⦌) θ) 0 (Fin.last d) (Fin.zero_le _))
          (ar ((chi L k τ').app (op ⦋d⦌) θ') 0 (Fin.last d) (Fin.zero_le _)) := by
        rw [e]
      rw [ar_chi, ar_chi] at h1
      exact ((ar_heq τ.1 a0 al _ _).symm.trans h1).trans (ar_heq τ'.1 a0' al' _ _)
    · intro i
      rw [len_ar_ustep L τ.2, len_ar_ustep L τ'.2]
  refine ⟨hT, ?_⟩
  subst hT
  ext i
  have h1 := congrArg (fun s : ComposableArrows C d => L.len (ar s 0 i (Fin.zero_le _))) e
  simp only at h1
  rw [len_ar_chi, len_ar_chi, a0, a0'] at h1
  simpa using h1

/-- Every simplex of total length `k + 2` is a point of a cell. -/
lemma chi_cover {d : ℕ} (σ : ComposableArrows C d) (hσ : tl L σ = k + 2) :
    ∃ (τ : Cel L k) (θ : (Δ[k + 2] : SSet.{u}) _⦋d⦌), (chi L k τ).app (op ⦋d⦌) θ = σ := by
  obtain ⟨τ, hτ, h0, hl, hτf⟩ := exists_chain L (k + 2) (ar σ 0 (Fin.last d) (Fin.zero_le _)) hσ
  have hb : ∀ i : Fin (d + 1), L.len (ar σ 0 i (Fin.zero_le _)) < k + 3 := fun i => by
    have := len_ar_le L σ 0 i (Fin.zero_le _)
    unfold tl at hσ this
    omega
  let θf : Fin (d + 1) →o Fin (k + 3) :=
    { toFun := fun i => ⟨L.len (ar σ 0 i (Fin.zero_le _)), hb i⟩
      monotone' := fun i j hij => by
        change L.len (ar σ 0 i _) ≤ L.len (ar σ 0 j _)
        rw [len_ar_add L σ 0 i j (Fin.zero_le _) hij]
        omega }
  let θ : (Δ[k + 2] : SSet.{u}) _⦋d⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom θf)
  have hθ : ∀ i, (θ i).val = L.len (ar σ 0 i (Fin.zero_le _)) := fun _ => rfl
  have t0 : θ 0 = 0 := Fin.ext (by rw [hθ, ar_self σ 0, L.len_id]; rfl)
  have tl' : θ (Fin.last d) = Fin.last (k + 2) := Fin.ext (by rw [hθ]; exact hσ)
  refine ⟨⟨τ, hτ⟩, θ, ?_⟩
  refine chain_ext L ?_ ?_ ?_ ?_
  · change τ.obj (θ 0) = σ.obj 0
    rw [t0]; exact h0
  · change τ.obj (θ (Fin.last d)) = σ.obj (Fin.last d)
    rw [tl']; exact hl
  · rw [ar_chi]
    exact (ar_heq τ t0 tl' _ _).trans hτf
  · intro i
    rw [len_ar_chi, t0, hθ]
    rfl

end Cells

/-! ### The attaching step and the filtration -/

lemma Fl_succ_le (k : ℕ) : Fl L (k + 1) ≤ (Fl L (k + 2)).preimage (𝟙 (nerve C)) :=
  fun _ _ h => Fl_mono L (Nat.le_succ _) _ h

/-- **`Fl L (k + 1) ⊆ Fl L (k + 2)` is weak.** -/
theorem Fl_step_weak (k : ℕ) :
    SSetW.IsWeakEquivalence (res (𝟙 (nerve C)) (Fl L (k + 1)) (Fl L (k + 2)) (Fl_succ_le L k)) := by
  have wQ : WContr (qFace.{u} k : SSet.{u}) := qFace_wcontr k
  refine cell_step_weak (𝟙 (nerve C)) (Fl L (k + 1)) (Fl L (k + 1)) (Fl L (k + 1)) (Fl L (k + 2))
    le_rfl (Fl_mono L (Nat.le_succ _)) (fun _ _ h => h) _ (res_id_weak _ _) (I := Cel L k)
    (fun _ => (qFace.{u} k : SSet.{u})) (fun _ => (Δ[k + 2] : SSet.{u})) (fun _ => ⊤)
    (fun _ => qFace.{u} k) (fun τ => (qFace.{u} k).ι ≫ chi L k τ) (fun τ => chi L k τ)
    (fun _ => (qFace.{u} k).ι) (fun _ => by simp) (fun _ _ x _ => x.2)
    (fun _ => weak_of_wcontr _ wQ (GadgetBarConstruction.wcontr_std _))
    (fun _ => weak_of_wcontr _ (wcontr_of_iso (SSet.Subcomplex.topIso _).symm wQ) wQ)
    ?_ ?_ (fun _ _ h => Or.inl h) ?_ ?_ ?_ ?_ ?_
  · rintro τ U _ ⟨x, rfl⟩
    obtain ⟨d, rfl⟩ := simplex_op U
    exact (chi_mem_Fl_iff τ x.1).2 x.2
  · rintro τ U _ ⟨x, rfl⟩
    obtain ⟨d, rfl⟩ := simplex_op U
    exact chi_mem_Fl τ x
  · intro U
    obtain ⟨d, rfl⟩ := simplex_op U
    intro s hs
    rcases Nat.lt_or_ge (tl L (n := d) s) (k + 2) with h | h
    · exact Or.inl (show tl L (n := d) s ≤ k + 1 by omega)
    · have h' : tl L (n := d) s ≤ k + 2 := hs
      obtain ⟨τ, θ, e⟩ := chi_cover (L := L) (k := k) s (by omega)
      exact Or.inr ⟨τ, θ, e⟩
  · intro τ U
    obtain ⟨d, rfl⟩ := simplex_op U
    intro p
    exact iff_of_true ((chi_mem_Fl_iff τ p.1).2 p.2) trivial
  · intro τ U
    obtain ⟨d, rfl⟩ := simplex_op U
    intro p
    exact chi_mem_Fl_iff τ p
  · intro _ _ _ _ _ h
    exact (h trivial).elim
  · intro τ τ' U
    obtain ⟨d, rfl⟩ := simplex_op U
    intro θ θ' hθ hθ' e
    obtain ⟨rfl, rfl⟩ := chi_inj τ τ' θ θ' hθ hθ' e
    exact ⟨rfl, HEq.rfl⟩

lemma Fl_one_le (k : ℕ) : Fl L 1 ≤ Fl L (k + 1) := Fl_mono L (by omega)

lemma Fl_top_le (k : ℕ) :
    (⊤ : (Fl L 1 : SSet.{u}).Subcomplex) ≤ (Fl L (k + 1)).preimage (Fl L 1).ι :=
  fun U x _ => Fl_one_le L k U x.2

/-- **The graph `Fl L 1 ⊆ N C` is a weak equivalence.** -/
theorem Fl_one_weak : SSetW.IsWeakEquivalence (Fl L 1).ι := by
  have hw : ∀ k, SSetW.IsWeakEquivalence (res (Fl L 1).ι ⊤ (Fl L (k + 1))
      (Fl_top_le L k)) := by
    intro k
    induction k with
    | zero =>
      have e : res (Fl L 1).ι ⊤ (Fl L (0 + 1)) (Fl_top_le L 0) =
          (SSet.Subcomplex.topIso _).hom := by
        rw [← cancel_mono (Fl L (0 + 1)).ι, res_ι, SSet.Subcomplex.topIso_hom]
      rw [e]
      exact SSetW.isWeakEquivalence_of_isIso _
    | succ k ih =>
      have e : res (Fl L 1).ι ⊤ (Fl L (k + 1 + 1)) (Fl_top_le L (k + 1)) =
          res (Fl L 1).ι ⊤ (Fl L (k + 1)) (Fl_top_le L k) ≫
            res (𝟙 (nerve C)) (Fl L (k + 1)) (Fl L (k + 2)) (Fl_succ_le L k) := by
        rw [← cancel_mono (Fl L (k + 1 + 1)).ι, Category.assoc, res_ι, res_ι, res_ι_assoc,
          Category.comp_id]
      rw [e]
      exact ih.comp (Fl_step_weak L k)
  refine weak_of_filtration (Fl L 1).ι (fun _ => ⊤) (fun k => Fl L (k + 1)) (fun _ _ _ => le_rfl)
    (fun _ _ h => Fl_mono L (by omega)) (by simp) ?_ (fun k U x _ => Fl_one_le L k U x.2) hw
  refine le_antisymm le_top fun U σ _ => ?_
  obtain ⟨d, rfl⟩ := simplex_op U
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨tl L (n := d) σ, show tl L (n := d) σ ≤ tl L (n := d) σ + 1 by omega⟩

end StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration
