module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.Gluing
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fat families

For a simplicial object `Y` in simplicial sets, a parameter space `L` and a target `E`, a *fat
family* is a family `f_q : Y_q ⊗ (Δ[q] ⊗ L) ⟶ E`. It is *compatible below `p`* (`Compat f p`)
when `θ^* ∘ f_q' = f_q ∘ θ_*` for every injective `θ : [q'] ⟶ [q]` with `q < p`. A family
compatible below every `p` is a map from the fat (semi-simplicial) realization of `Y`, tensored
with `L`, to `E`.

* `Compat.update`: a family compatible below `p`, extended at level `p` by a map whose faces are
  the lower levels, is compatible below `p + 1`;
* `Compat.pull`, `Compat.par`: compatibility is stable under pulling back along maps of simplicial
  objects and along maps of parameter spaces;
* `faces_of_glue`: a map restricting to the canonical boundary gluing has the lower levels as
  faces.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace Fat

/-- Fat families `f_q : Y_q ⊗ (Δ[q] ⊗ L) ⟶ E`. -/
abbrev FatFam (Y : SimplicialObject SSet.{u}) (L E : SSet.{u}) : Type u :=
  ∀ q : ℕ, Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ L) ⟶ E

variable {Y Y' : SimplicialObject SSet.{u}} {L L' E : SSet.{u}}

/-- **Compatibility below `p`** along injective maps. -/
def Compat (f : FatFam Y L E) (p : ℕ) : Prop :=
  ∀ {q' q : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) [Mono θ], q < p →
    (Y.map θ.op ▷ (Δ[q'] ⊗ L)) ≫ f q' = (Y.obj (op ⦋q⦌) ◁ (SSet.stdSimplex.map θ ▷ L)) ≫ f q

/-- Faces of a level-`p` map. -/
def Faces (f : FatFam Y L E) (p : ℕ) (g : Y.obj (op ⦋p⦌) ⊗ (Δ[p] ⊗ L) ⟶ E) : Prop :=
  ∀ {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) [Mono θ], q < p →
    (Y.map θ.op ▷ (Δ[q] ⊗ L)) ≫ f q = (Y.obj (op ⦋p⦌) ◁ (SSet.stdSimplex.map θ ▷ L)) ≫ g

lemma le_of_mono {q' q : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) [Mono θ] : q' ≤ q := by
  simpa using SimplexCategory.len_le_of_mono θ

/-- **Extension by one level.** -/
lemma Compat.update {f : FatFam Y L E} {p : ℕ} (h : Compat f p)
    (g : Y.obj (op ⦋p⦌) ⊗ (Δ[p] ⊗ L) ⟶ E) (hg : Faces f p g) :
    Compat (Function.update f p g) (p + 1) := by
  intro q' q θ _ hq
  rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
  · have hq' : q' ≠ p := by have := le_of_mono θ; omega
    have hq'' : q ≠ p := by omega
    rw [Function.update_of_ne hq', Function.update_of_ne hq'']
    exact h θ hq
  · rw [Function.update_self]
    rcases (le_of_mono θ).lt_or_eq with hq' | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hg θ hq'
    · rw [SimplexCategory.eq_id_of_mono θ, Function.update_self]
      simp

/-- Pulling back along a map of simplicial objects. -/
def pull (g : Y' ⟶ Y) (f : FatFam Y L E) : FatFam Y' L E :=
  fun q => (g.app (op ⦋q⦌) ▷ (Δ[q] ⊗ L)) ≫ f q

/-- Precomposition with a map of parameter spaces. -/
def par (k : L' ⟶ L) (f : FatFam Y L E) : FatFam Y L' E :=
  fun q => (Y.obj (op ⦋q⦌) ◁ (Δ[q] ◁ k)) ≫ f q

lemma pull_comp {Y'' : SimplicialObject SSet.{u}} (g' : Y'' ⟶ Y') (g : Y' ⟶ Y) (f : FatFam Y L E) :
    pull (g' ≫ g) f = pull g' (pull g f) := by
  funext q
  simp only [pull, NatTrans.comp_app, comp_whiskerRight, Category.assoc]

lemma pull_id (f : FatFam Y L E) : pull (𝟙 Y) f = f := by
  funext q
  simp [pull]

lemma pull_par (g : Y' ⟶ Y) (k : L' ⟶ L) (f : FatFam Y L E) :
    pull g (par k f) = par k (pull g f) := by
  funext q
  simp only [pull, par]
  rw [← Category.assoc, ← Category.assoc, whisker_exchange]

lemma par_comp {L'' : SSet.{u}} (k' : L'' ⟶ L') (k : L' ⟶ L) (f : FatFam Y L E) :
    par (k' ≫ k) f = par k' (par k f) := by
  funext q
  simp only [par, MonoidalCategory.whiskerLeft_comp, Category.assoc]

lemma Compat.pull {f : FatFam Y L E} {p : ℕ} (h : Compat f p) (g : Y' ⟶ Y) :
    Compat (Fat.pull g f) p := by
  intro q' q θ _ hq
  simp only [Fat.pull]
  rw [← comp_whiskerRight_assoc, g.naturality, comp_whiskerRight_assoc, h θ hq,
    ← whisker_exchange_assoc]

lemma Compat.par {f : FatFam Y L E} {p : ℕ} (h : Compat f p) (k : L' ⟶ L) :
    Compat (Fat.par k f) p := by
  intro q' q θ _ hq
  simp only [Fat.par]
  rw [← whisker_exchange_assoc, h θ hq, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange]

/-- **A map restricting to the canonical gluing has the lower levels as faces.** -/
lemma faces_of_glue (K : L.Subcomplex) {p : ℕ} {f : FatFam Y L E} (hf : Compat f p)
    {a : Y.obj (op ⦋p⦌) ⊗ (Δ[p] ⊗ (K : SSet.{u})) ⟶ E} (ha : FaceCompat K f a)
    (g : Y.obj (op ⦋p⦌) ⊗ (Δ[p] ⊗ L) ⟶ E)
    (hg : (Y.obj (op ⦋p⦌) ◁ ((∂Δ[p]).unionProd K).ι) ≫ g = glue (fun θ _ hq => hf θ hq) ha) :
    Faces f p g := by
  intro q θ _ hq
  rw [← incF_glue (fun θ _ hq => hf θ hq) ha θ hq, ← hg, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  rfl

/-! ### Extensionality over the union -/

/-- **Maps out of `Y_p ⊗ (∂Δ[p] ∪ Δ[p] ⊗ K)` are determined by `Δ[p] ⊗ K` and the proper faces.** -/
lemma glue_ext (K : L.Subcomplex) {p : ℕ} {Z : SSet.{u}}
    {u v : Y.obj (op ⦋p⦌) ⊗ ((∂Δ[p]).unionProd K : SSet.{u}) ⟶ Z}
    (hK : (Y.obj (op ⦋p⦌) ◁ incK (K := K) (p := p)) ≫ u = (Y.obj (op ⦋p⦌) ◁ incK) ≫ v)
    (hF : ∀ {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) [Mono θ] (hq : q < p),
      (Y.obj (op ⦋p⦌) ◁ incF (K := K) θ hq) ≫ u = (Y.obj (op ⦋p⦌) ◁ incF θ hq) ≫ v) :
    u = v := by
  ext n ⟨y, ⟨⟨s, l⟩, hx⟩⟩
  by_cases hl : l ∈ K.obj n
  · let z : (Y.obj (op ⦋p⦌) ⊗ (Δ[p] ⊗ (K : SSet.{u}))).obj n := (y, (s, ⟨l, hl⟩))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hK n) z
  · have hs : s ∈ (∂Δ[p]).obj n := by
      rcases (Subcomplex.mem_unionProd_iff _ _ (s, l)).1 hx with h | h
      · exact absurd h hl
      · exact h
    have hfac := image.fac (stdSimplex.objEquiv s)
    have hq := lt_of_boundary (factorThruImage (stdSimplex.objEquiv s))
      (image.ι (stdSimplex.objEquiv s)) (by rw [hfac]; exact hs)
    have hel : (Y.obj (op ⦋p⦌) ◁ incF (K := K) (image.ι (stdSimplex.objEquiv s)) hq).app n
        (y, (stdSimplex.objEquiv.symm (factorThruImage (stdSimplex.objEquiv s)), l)) =
        (y, ⟨(s, l), hx⟩) := by
      refine Prod.ext rfl (Subtype.ext (Prod.ext ?_ rfl))
      change (SSet.stdSimplex.map (image.ι (stdSimplex.objEquiv s))).app n
        (stdSimplex.objEquiv.symm (factorThruImage (stdSimplex.objEquiv s))) = s
      rw [← stdSimplex.objEquiv_symm_comp, hfac, Equiv.symm_apply_apply]
    rw [← hel]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hF _ hq) n) _

/-! ### Coskeletal levels -/

/-- The empty map on `Y_p ⊗ (Δ[p] ⊗ ⊥)`. -/
def botMap (p : ℕ) (Z : SSet.{u}) (L : SSet.{u}) (E : SSet.{u}) :
    Z ⊗ (Δ[p] ⊗ ((⊥ : L.Subcomplex) : SSet.{u})) ⟶ E where
  app _ := TypeCat.ofHom fun x => (x.2.2.2 : False).elim
  naturality _ _ _ := by
    ext x
    exact (x.2.2.2 : False).elim

lemma faceCompat_bot {p : ℕ} (f : FatFam Y L E) :
    FaceCompat (⊥ : L.Subcomplex) f (botMap p (Y.obj (op ⦋p⦌)) L E) := by
  intro q θ _ _
  ext n x
  exact (x.2.2.2 : False).elim

variable {N : ℕ}

/-- **Uniqueness above the coskeletal degree.** Two maps out of level `p > N` into an
`N`-coskeletal target agreeing on all proper faces agree. -/
lemma eq_of_faces [SimplicialObject.IsCoskeletal E N] {p : ℕ} (hp : N < p)
    {u v : Y.obj (op ⦋p⦌) ⊗ (Δ[p] ⊗ L) ⟶ E}
    (h : ∀ {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) [Mono θ], q < p →
      (Y.obj (op ⦋p⦌) ◁ (SSet.stdSimplex.map θ ▷ L)) ≫ u =
        (Y.obj (op ⦋p⦌) ◁ (SSet.stdSimplex.map θ ▷ L)) ≫ v) : u = v := by
  have : Fact (N < p) := ⟨hp⟩
  refine (bijective_precomp_of_isIso_tr (N := N)
    (Y.obj (op ⦋p⦌) ◁ ((∂Δ[p]).unionProd (⊥ : L.Subcomplex)).ι) E).1 ?_
  refine glue_ext ⊥ ?_ fun θ _ hq => ?_
  · ext n x
    exact (x.2.2.2 : False).elim
  · simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    exact h θ hq

/-- **Existence above the coskeletal degree.** -/
lemma exists_faces [SimplicialObject.IsCoskeletal E N] {p : ℕ} (hp : N < p) {f : FatFam Y L E}
    (hf : Compat f p) : ∃ g : Y.obj (op ⦋p⦌) ⊗ (Δ[p] ⊗ L) ⟶ E, Faces f p g := by
  have : Fact (N < p) := ⟨hp⟩
  obtain ⟨g, hg⟩ := (bijective_precomp_of_isIso_tr (N := N)
    (Y.obj (op ⦋p⦌) ◁ ((∂Δ[p]).unionProd (⊥ : L.Subcomplex)).ι) E).2
    (glue (fun θ _ hq => hf θ hq) (faceCompat_bot f))
  exact ⟨g, faces_of_glue ⊥ hf (faceCompat_bot f) g hg⟩

/-- Full compatibility. -/
def CompatAll (f : FatFam Y L E) : Prop := ∀ p, Compat f p

/-- **Uniqueness of fully compatible families** into an `N`-coskeletal target: they are determined
by the levels `≤ N`. -/
lemma eq_of_le [SimplicialObject.IsCoskeletal E N] {f g : FatFam Y L E} (hf : CompatAll f)
    (hg : CompatAll g) (h : ∀ q ≤ N, f q = g q) : f = g := by
  funext q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases le_or_gt q N with hq | hq
    · exact h q hq
    · refine eq_of_faces hq fun θ _ hq' => ?_
      rw [← hf (q + 1) θ (Nat.lt_succ_self q), ← hg (q + 1) θ (Nat.lt_succ_self q), ih _ hq']

variable [SimplicialObject.IsCoskeletal E N] {f : FatFam Y L E}

/-- The completion sequence: at stage `k` compatible below `N + 1 + k`. -/
def seqC (hf : Compat f (N + 1)) (k : ℕ) : {g : FatFam Y L E // Compat g (N + 1 + k)} :=
  Nat.rec (motive := fun k => {g : FatFam Y L E // Compat g (N + 1 + k)}) ⟨f, hf⟩
    (fun k g => ⟨Function.update g.1 (N + 1 + k)
      (Classical.choose (exists_faces (N := N) (p := N + 1 + k) (by omega) g.2)),
      Compat.update g.2 _ (Classical.choose_spec (exists_faces (N := N) (p := N + 1 + k) (by omega) g.2))⟩) k

lemma seqC_le (hf : Compat f (N + 1)) (j k : ℕ) (hjk : j ≤ k) (q : ℕ) (hq : q < N + 1 + j) :
    (seqC hf k).1 q = (seqC hf j).1 q := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hjk) with h | rfl
    · rw [← ih (by omega)]
      have hne : q ≠ N + 1 + k := by omega
      exact Function.update_of_ne hne _ _
    · rfl

/-- **Completion.** A family compatible below `N + 1` into an `N`-coskeletal target agrees in
levels `≤ N` with a fully compatible family. -/
lemma exists_complete (hf : Compat f (N + 1)) : ∃ F : FatFam Y L E, CompatAll F ∧ ∀ q ≤ N, F q = f q := by
  refine ⟨fun q => (seqC hf q).1 q, fun p q' q θ _ _ => ?_, fun q hq => ?_⟩
  · have hle := le_of_mono θ
    change (Y.map θ.op ▷ (Δ[q'] ⊗ L)) ≫ (seqC hf q').1 q' = _ ≫ (seqC hf q).1 q
    rw [← seqC_le hf q' q hle q' (by omega)]
    exact (seqC hf q).2 θ (by omega)
  · exact (seqC_le hf 0 q (Nat.zero_le _) q (by omega)).trans rfl

end Fat

end StableAdams.EtaleHomotopyType
