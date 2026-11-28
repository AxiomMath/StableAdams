module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.Coskeleton
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.RelativeMatchingMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.CoskeletonFiller
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Descent along the coskeleton tower of a hypercovering

Let `ε : Y ⟶ const T` be an augmented simplicial space which is a *hypercovering by local-section
maps*: `ε₀ : Y₀ → T` and every matching map `μ_{r+1} : Y_{r+1} → M_{r+1} Y` have local continuous
sections, where `M_{r+1} Y` is the space of compatible face tuples over one point of `T`.

* `isHomeomorph_res`: the restriction `cosk (k₀+1) → cosk k₀` is a homeomorphism in levels `≤ k₀`;
* `hglob_res`: its relative matching maps above `k₀` have global sections (coskeletal fillers);
* `hloc_res`: its relative matching map at level `k₀ + 1` has local sections, transported from
  `μ_{k₀+1}` along the injective map `Ψ` to `M_{k₀+1} Y`;
* **`isWeak_diag_res`**: by the step lemma, `diag Sing (cosk (k₀+1)) ⟶ diag Sing (cosk k₀)` is a weak
  equivalence.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Set Topology

namespace StableAdams.EtaleHomotopyType

namespace Cosk

open StepLemma

variable {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {T : TopCat.{u}}
  (ε : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)

/-- The matching space of `Y` at level `r+1`. -/
def MY (r : ℕ) : Set (Fin (r + 2) → Lv Y r) :=
  {w | Compat Y r w ∧ ∀ a b, ε.app _ (w a) = ε.app _ (w b)}

lemma ε_fc {r : ℕ} (i : Fin (r + 2)) (x : Lv Y (r + 1)) : ε.app _ (fc Y i x) = ε.app _ x :=
  AugRealization.ε_map ε (SimplexCategory.δ i) x

/-- The matching map of `Y`. -/
def μY (r : ℕ) : C(Lv Y (r + 1), MY ε r) :=
  ⟨fun x => ⟨fun i => fc Y i x, compat_faces Y r x, fun a b =>
    (ε_fc ε a x).trans (ε_fc ε b x).symm⟩,
    Continuous.subtype_mk (continuous_pi fun i => (fc Y i).hom.continuous) _⟩

/-- **The hypercovering condition** (local sections of all matching maps, including `ε₀`). -/
structure IsHypercover : Prop where
  base : ∀ t : T, ∃ U : Set T, IsOpen U ∧ t ∈ U ∧ ∃ s : C(U, Lv Y 0), ∀ x, ε.app _ (s x) = (x : T)
  step : ∀ (r : ℕ) (w : MY ε r), ∃ U : Set (MY ε r), IsOpen U ∧ w ∈ U ∧
    ∃ s : C(U, Lv Y (r + 1)), ∀ u, μY ε r (s u) = u

variable (k₀ : ℕ)

/-- The restriction as a step-lemma map. -/
abbrev gr : cosk ε (k₀ + 1) ⟶ cosk ε k₀ := res ε k₀

lemma ev_res {q : ℕ} (hq : q ≤ k₀) (y : (cosk ε (k₀ + 1)).obj (op ⦋q⦌)) :
    ev ε hq ((gr ε k₀).app _ y) = ev ε (Nat.le_succ_of_le hq) y := rfl

/-- **The restriction is a homeomorphism in levels `≤ k₀`.** -/
theorem isHomeomorph_res : ∀ q ≤ k₀, IsHomeomorph ((gr ε k₀).app (op ⦋q⦌)) := by
  intro q hq
  have e : ((gr ε k₀).app (op ⦋q⦌) : _ → _) =
      ((evHomeo ε (Nat.le_succ_of_le hq)).trans (evHomeo ε hq).symm) := by
    funext y
    apply (evHomeo ε hq).injective
    change ev ε hq ((gr ε k₀).app _ y) = (evHomeo ε hq) ((evHomeo ε hq).symm _)
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [e]
  exact Homeomorph.isHomeomorph _

lemma aug_z {n : ℕ} (w : RM (gr ε k₀) n) (a : Fin (n + 2)) :
    (aug ε (k₀ + 1)).app _ (w.1.2 a) = (aug ε k₀).app _ w.1.1 := by
  rw [← res_aug]
  change (aug ε k₀).app _ ((gr ε k₀).app _ (w.1.2 a)) = _
  rw [w.2.1 a, aug_fc]

/-- **Global sections above `k₀`.** -/
theorem hglob_res : ∀ n, k₀ < n →
    ∃ sc : C(RM (gr ε k₀) n, Lv (cosk ε (k₀ + 1)) (n + 1)), ∀ w, rm (gr ε k₀) n (sc w) = w := by
  intro n hn
  have hkr : k₀ + 1 ≤ n := hn
  have hvw : ∀ w : RM (gr ε k₀) n, ∀ a b,
      (aug ε (k₀ + 1)).app _ (w.1.2 a) = (aug ε (k₀ + 1)).app _ (w.1.2 b) :=
    fun w a b => (aug_z ε k₀ w a).trans (aug_z ε k₀ w b).symm
  let F : RM (gr ε k₀) n → Lv (cosk ε (k₀ + 1)) (n + 1) := fun w =>
    filler ε hkr w.1.2 w.2.2 (hvw w)
  have hF : Continuous F := by
    refine Continuous.subtype_mk ((continuous_fillAmb ε hkr).comp ?_) _
    exact continuous_snd.comp continuous_subtype_val
  refine ⟨⟨F, hF⟩, fun w => ?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun i => fc_filler ε hkr w.1.2 w.2.2 (hvw w) i)
  change (gr ε k₀).app _ (F w) = w.1.1
  refine fc_injective ε (le_of_lt hn) fun i => ?_
  rw [← g_fc]
  change (gr ε k₀).app _ (fc (cosk ε (k₀ + 1)) i (filler ε hkr w.1.2 w.2.2 (hvw w))) = _
  rw [fc_filler ε hkr w.1.2 w.2.2 (hvw w) i]
  exact w.2.1 i

/-! ### Local sections at level `k₀ + 1` -/

lemma ev_fc {k q : ℕ} (hq : q + 1 ≤ k) (i : Fin (q + 2)) (y : (cosk ε k).obj (op ⦋q + 1⦌)) :
    ev ε (Nat.le_of_succ_le hq) (fc (cosk ε k) i y) = fc Y i (ev ε hq y) := by
  have h := fam_map ε y.2 ⟨q + 1, Nat.lt_succ_of_le hq⟩
    ⟨q, Nat.lt_succ_of_le (Nat.le_of_succ_le hq)⟩ (SimplexCategory.δ i) (𝟙 _)
  have e : 𝟙 ⦋q⦌ ≫ SimplexCategory.δ i = SimplexCategory.δ i ≫ 𝟙 ⦋q + 1⦌ := by
    rw [Category.id_comp, Category.comp_id]
  let v : Amb (Y := Y) k (q + 1) := y.1
  have e2 : v ⟨⟨q, Nat.lt_succ_of_le (Nat.le_of_succ_le hq)⟩, 𝟙 ⦋q⦌ ≫ SimplexCategory.δ i⟩ =
      v ⟨⟨q, Nat.lt_succ_of_le (Nat.le_of_succ_le hq)⟩, SimplexCategory.δ i ≫ 𝟙 ⦋q + 1⦌⟩ := by
    rw [e]
  exact e2.trans h.symm

lemma ε_ev {k q : ℕ} (hq : q ≤ k) (y : (cosk ε k).obj (op ⦋q⦌)) :
    ε.app _ (ev ε hq y) = (aug ε k).app _ y := by
  have h := fam_map ε y.2 ⟨q, Nat.lt_succ_of_le hq⟩ 0 (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0) (𝟙 _)
  exact (AugRealization.ε_map ε (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0) _).symm.trans
    ((congrArg (ε.app _) h).trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋q⦌ => ε.app (op ⦋0⦌) (y.1 ⟨0, θ⟩))
      (Category.comp_id (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0))))

/-- The comparison `Ψ : RM ⟶ M Y`, `(x', z) ↦ (ev zᵢ)ᵢ`. -/
def Ψ : C(RM (gr ε k₀) k₀, MY ε k₀) :=
  ⟨fun w => ⟨fun i => ev ε (Nat.le_succ k₀) (w.1.2 i), by
      cases k₀ with
      | zero => trivial
      | succ p =>
        intro i j h
        show fc Y i (ev ε (Nat.le_succ (p + 1)) (w.1.2 j.succ)) =
          fc Y j (ev ε (Nat.le_succ (p + 1)) (w.1.2 i.castSucc))
        rw [← ev_fc ε (Nat.le_succ (p + 1)), ← ev_fc ε (Nat.le_succ (p + 1))]
        exact congrArg (ev ε _) (w.2.2 i j h), fun a b => by
      rw [ε_ev, ε_ev, aug_z, aug_z]⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (evHomeo ε (Nat.le_succ k₀)).continuous.comp
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))⟩

lemma Ψ_rm (x : Lv (cosk ε (k₀ + 1)) (k₀ + 1)) :
    Ψ ε k₀ (rm (gr ε k₀) k₀ x) = μY ε k₀ (ev ε le_rfl x) := by
  apply Subtype.ext
  funext i
  exact ev_fc ε le_rfl i x

lemma Ψ_injective : Function.Injective (Ψ ε k₀) := by
  intro w w' h
  have hz : ∀ i, w.1.2 i = w'.1.2 i := fun i =>
    (evHomeo ε (Nat.le_succ k₀)).injective (congrFun (congrArg Subtype.val h) i)
  apply Subtype.ext
  refine Prod.ext ?_ (funext hz)
  refine fc_injective ε (le_refl k₀) fun i => ?_
  rw [← w.2.1 i, ← w'.2.1 i, hz i]

variable {ε} (hY : IsHypercover ε)

include hY in
/-- **Local sections at level `k₀ + 1`.** -/
theorem hloc_res : ∀ w : RM (gr ε k₀) k₀, ∃ U ∈ secOpens (gr ε k₀) k₀, w ∈ U := by
  intro w
  obtain ⟨V, hVo, hwV, s, hs⟩ := hY.step k₀ (Ψ ε k₀ w)
  refine ⟨Ψ ε k₀ ⁻¹' V, ⟨hVo.preimage (Ψ ε k₀).continuous,
    ⟨fun u => (evHomeo ε (le_refl (k₀ + 1))).symm (s ⟨Ψ ε k₀ u, u.2⟩), ?_⟩, fun u => ?_⟩, hwV⟩
  · exact (evHomeo ε _).symm.continuous.comp (s.continuous.comp
      (((Ψ ε k₀).continuous.comp continuous_subtype_val).subtype_mk _))
  · apply Ψ_injective ε k₀
    change Ψ ε k₀ (rm (gr ε k₀) k₀ ((evHomeo ε (le_refl (k₀ + 1))).symm _)) = Ψ ε k₀ u
    rw [Ψ_rm]
    change μY ε k₀ ((evHomeo ε (le_refl (k₀ + 1))) ((evHomeo ε (le_refl (k₀ + 1))).symm _)) = _
    rw [Homeomorph.apply_symm_apply, hs]

include hY in
/-- **Each step of the coskeleton tower is a weak equivalence on diagonals.** -/
theorem isWeak_diag_res :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (Functor.whiskerRight (res ε k₀) TopCat.toSSet)) :=
  isWeak_diag_sing_step (gr ε k₀) k₀ (isHomeomorph_res ε k₀) (hloc_res k₀ hY) (hglob_res ε k₀)

end Cosk

end StableAdams.EtaleHomotopyType
