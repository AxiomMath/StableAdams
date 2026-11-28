module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.CechLocalSection
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# The concrete Čech nerve of a continuous map

For `p : C(E, T)`, `cechAug p` is the augmented simplicial space with
`n ↦ {f : Fin (n+1) → E // ∀ i, p (f i) = p (f 0)}` (subspace of the product), simplicial
operators by precomposition, and augmentation `f ↦ p (f 0)`.

* `extraRestr p sc hs`: over an open set `U ⊆ T` carrying a continuous section `sc` of `p`, the
  restriction of `cechAug p` over `U` has an explicit extra degeneracy (`s f = (sc (p f₀), f₀, …)`);
* **`isWeak_augQ_cechAug`**: if every point of `T` has an open neighbourhood with a continuous
  section, `Q (cechAug p) → T` is a weak homotopy equivalence (through
  `LocalExtra.isWeak_augQ_of_localExtra`).
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Set

namespace StableAdams.EtaleHomotopyType

namespace ConcreteCech

open StableAdams.SimplicialSpaceRealization AugRealization ExtraContraction LocalExtra

variable {E T : Type u} [TopologicalSpace E] [TopologicalSpace T] (p : C(E, T))

/-- The level-`n` set of the concrete Čech nerve. -/
def Lev (n : ℕ) : Set (Fin (n + 1) → E) := {f | ∀ i, p (f i) = p (f 0)}

lemma lev_eq {n : ℕ} {f : Fin (n + 1) → E} (hf : f ∈ Lev p n) (i j : Fin (n + 1)) :
    p (f i) = p (f j) := (hf i).trans (hf j).symm

/-- Precomposition preserves the levels. -/
lemma lev_comp {m n : ℕ} (α : Fin (m + 1) → Fin (n + 1)) {f : Fin (n + 1) → E} (hf : f ∈ Lev p n) :
    f ∘ α ∈ Lev p m := fun _ => lev_eq p hf _ _

/-- **The concrete Čech nerve.** -/
def cechObj : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (Lev p n.unop.len)
  map {n n'} α := TopCat.ofHom ⟨fun f => ⟨f.1 ∘ α.unop.toOrderHom, lev_comp p _ f.2⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply _).comp continuous_subtype_val⟩
  map_id n := rfl
  map_comp f g := rfl

/-- **The concrete augmented Čech nerve.** -/
def cechAug : SimplicialObject.Augmented TopCat.{u} where
  left := cechObj p
  right := TopCat.of T
  hom :=
    { app := fun n => TopCat.ofHom ⟨fun f => p (f.1 0), by
        exact p.continuous.comp ((continuous_apply _).comp continuous_subtype_val)⟩
      naturality := fun {n n'} α => by
        ext f
        exact lev_eq p f.2 _ _ }

lemma cechAug_hom_app (n : SimplexCategoryᵒᵖ) (f : (cechObj p).obj n) :
    (cechAug p).hom.app n f = p (f.1 0) := rfl

variable {p} {U : Set T} (sc : C(U, E)) (hs : ∀ x, p (sc x) = x)

/-- The underlying tuple of a point of the restriction, as a continuous map. -/
def valC (n : SimplexCategoryᵒᵖ) :
    C((restrAugmented (cechAug p) U).left.obj n, Fin (n.unop.len + 1) → E) :=
  (ContinuousMap.mk Subtype.val continuous_subtype_val).comp
    ((restrIncl (cechAug p).hom U).app n).hom

lemma valC_apply {n : SimplexCategoryᵒᵖ} (f : (restrAugmented (cechAug p) U).left.obj n) :
    valC n f = f.1.1 := rfl

/-- A point of the restriction over `U` has its base in `U`. -/
lemma base_mem {n : SimplexCategoryᵒᵖ} (f : (restrAugmented (cechAug p) U).left.obj n) :
    p (f.1.1 0) ∈ U := f.2

/-- The base of a point of the restriction, in `U`. -/
def baseU {n : SimplexCategoryᵒᵖ} (f : (restrAugmented (cechAug p) U).left.obj n) : U :=
  ⟨p (f.1.1 0), base_mem f⟩

lemma continuous_baseU (n : SimplexCategoryᵒᵖ) :
    Continuous fun f : (restrAugmented (cechAug p) U).left.obj n => baseU f :=
  Continuous.subtype_mk (p.continuous.comp ((continuous_apply _).comp (valC n).continuous)) _

/-- The extra degeneracy `s f = (sc (p f₀), f₀, …, fₙ)`. -/
def sFun {n : ℕ} (f : (restrAugmented (cechAug p) U).left.obj (op ⦋n⦌)) : Fin (n + 2) → E :=
  Fin.cases (sc (baseU f)) f.1.1

include hs in
lemma sFun_mem {n : ℕ} (f : (restrAugmented (cechAug p) U).left.obj (op ⦋n⦌)) :
    sFun sc f ∈ Lev p (n + 1) := by
  intro i
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    change p (f.1.1 i) = p (sc (baseU f))
    rw [hs]
    exact f.1.2 i

include hs in
lemma sFun_base {n : ℕ} (f : (restrAugmented (cechAug p) U).left.obj (op ⦋n⦌)) :
    p (sFun sc f 0) ∈ U := by
  change p (sc (baseU f)) ∈ U
  rw [hs]
  exact base_mem f

lemma continuous_sFun (n : ℕ) :
    Continuous fun f : (restrAugmented (cechAug p) U).left.obj (op ⦋n⦌) => sFun sc f := by
  refine continuous_pi fun i => ?_
  induction i using Fin.cases with
  | zero => exact sc.continuous.comp (continuous_baseU _)
  | succ i =>
    change Continuous fun a => valC (op ⦋n⦌) a i
    exact (continuous_apply _).comp (valC _).continuous

/-- **Shift naturality of `sFun`.** -/
lemma sFun_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (f : (restrAugmented (cechAug p) U).left.obj (op ⦋n⦌)) :
    sFun sc ((restrAugmented (cechAug p) U).left.map α.op f) =
      sFun sc f ∘ (ExtraContraction.shift α).toOrderHom := by
  funext j
  induction j using Fin.cases with
  | zero =>
    change sc (baseU ((restrAugmented (cechAug p) U).left.map α.op f)) = sc (baseU f)
    congr 1
    exact Subtype.ext (lev_eq p f.1.2 _ _)
  | succ k => rfl

include hs in
lemma hsU (τ : U) : p (sc τ) ∈ U := by
  rw [hs]
  exact τ.2

include hs in
/-- **The explicit extra degeneracy over an open set with a section.** -/
def extraRestr : SimplicialObject.Augmented.ExtraDegeneracy (restrAugmented (cechAug p) U) where
  s' := TopCat.ofHom ⟨fun τ => ⟨⟨fun _ => sc τ, fun _ => rfl⟩, hsU sc hs τ⟩,
    ((continuous_pi fun _ => sc.continuous).subtype_mk _).subtype_mk _⟩
  s n := TopCat.ofHom ⟨fun f => ⟨⟨sFun sc f, sFun_mem sc hs f⟩, sFun_base sc hs f⟩,
    ((continuous_sFun sc n).subtype_mk _).subtype_mk _⟩
  s'_comp_ε := by
    ext τ
    exact Subtype.ext (hs τ)
  s₀_comp_δ₁ := by
    ext f
    apply Subtype.ext
    apply Subtype.ext
    funext i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  s_comp_δ₀ n := by
    ext f
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change sFun sc f ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i) = f.1.1 i
    rw [show (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i = i.succ from
      Fin.succAbove_zero_apply i]
    rfl
  s_comp_δ n i := by
    ext f
    apply Subtype.ext
    apply Subtype.ext
    change sFun sc f ∘ (SimplexCategory.δ i.succ).toOrderHom =
      sFun sc ((restrAugmented (cechAug p) U).left.map (SimplexCategory.δ i).op f)
    rw [sFun_map, ExtraContraction.shift_δ]
  s_comp_σ n i := by
    ext f
    apply Subtype.ext
    apply Subtype.ext
    change sFun sc f ∘ (SimplexCategory.σ i.succ).toOrderHom =
      sFun sc ((restrAugmented (cechAug p) U).left.map (SimplexCategory.σ i).op f)
    rw [sFun_map, ExtraContraction.shift_σ]

variable (p) in
/-- The open sets carrying a continuous section of `p`. -/
def sectionsOf : Set (Set T) := {U | IsOpen U ∧ ∃ sc : C(U, E), ∀ x : U, p (sc x) = (x : T)}

variable (p) in
/-- **`Q`-form descent for the concrete Čech nerve of a map with local sections.** -/
theorem isWeak_augQ_cechAug
    (hloc : ∀ t : T, ∃ U : Set T, IsOpen U ∧ t ∈ U ∧ ∃ sc : C(U, E), ∀ x, p (sc x) = x) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (augQ (εc (cechAug p))) := by
  refine isWeak_augQ_of_localExtra (cechAug p)
    (sectionsOf p) (fun U hU => hU.1) ?_ ?_ ?_
  · rintro U ⟨hU, sc, hs⟩ V ⟨hV, -⟩
    exact ⟨hU.inter hV, ⟨fun x => sc ⟨x.1, x.2.1⟩,
      sc.continuous.comp (continuous_subtype_val.subtype_mk _)⟩, fun x => hs ⟨x.1, x.2.1⟩⟩
  · refine eq_univ_of_forall fun t => ?_
    obtain ⟨U, hU, ht, sc, hs⟩ := hloc t
    exact ⟨U, ⟨hU, sc, hs⟩, ht⟩
  · rintro U ⟨-, sc, hs⟩
    exact ⟨extraRestr sc hs⟩

end ConcreteCech

end StableAdams.EtaleHomotopyType
