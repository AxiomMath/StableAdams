module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.CubeWeight
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cube filtration of `𝔖K(x, y)` relative to `𝔖L`

For a monomorphism `i : L ⟶ K`:

* `Cell i`: a nondegenerate simplex `τ ∈ K_{m+1}` not in `L` (a **cell**), its cube
  `Cub c = T[m+1](0, m+1) = (Δ[1])^m`, the cube map `κ c : Cub c ⟶ 𝔖K(τ₀, τ_{m+1})`
  (`p ↦ (τ, p)`) and the cube boundary `bd c` (non-flanked flags);
* `nfh_κ`: the normal form of `κ c p` is the normal form of `(τ, toFl p)`;
  `muL_κ_int`: off the boundary it is the single bead `(τ, toFl p)`, of `muL` exactly `m`;
  `muL_κ_bd`: on the boundary `muL < m`;
* `HV a b ⊆ 𝔖K(a, b)`: the simplices all of whose beads lie in `L`;
* `FB x y d ⊆ 𝔖K(x, y)`: the simplices with `muL < d` (`FB 0 = ⊥`, increasing, exhaustive).
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open _root_.SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
 StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
open StableAdams.SectionedFibrationClassification.Binerve (T)

variable {K L : SSet.{u}} (i : L ⟶ K)

/-- The hom simplicial sets of `𝔖K`. -/
abbrev HB (x y : K _⦋0⦌) : SSet.{u} :=
  EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)

lemma simplex_eq (U : SimplexCategoryᵒᵖ) : U = op ⦋U.unop.len⦌ := rfl

/-- **A cell**: a nondegenerate simplex of positive dimension not in `L`. -/
structure Cell where
  /-- the dimension minus one (the cube dimension) -/
  m : ℕ
  /-- the simplex -/
  τ : K _⦋m + 1⦌
  nd : τ ∈ K.nonDegenerate (m + 1)
  nl : ¬ ∃ τ' : L _⦋m + 1⦌, i.app _ τ' = τ

variable {i}

namespace Cell

variable (c : Cell i)

/-- The source vertex. -/
abbrev s0 : K _⦋0⦌ := vtx K c.τ (tO _ 0)

/-- The target vertex. -/
abbrev s1 : K _⦋0⦌ := vtx K c.τ (tO _ (Fin.last _))

/-- **The cube of a cell.** -/
abbrev Cub : SSet.{u} := EnrichedCategory.Hom (V := SSet.{u}) (tO.{u} (c.m + 1) 0)
  (tO (c.m + 1) (Fin.last _))

/-- **The cube map** `p ↦ (τ, p)`. -/
def κ : c.Cub ⟶ HB c.s0 c.s1 where
  app U := ↾fun p => gen (⟨⟨_, c.τ, tO _ 0, tO _ (Fin.last _), p⟩, rfl, rfl⟩ :
    @Quiver.Hom (Q K U.unop.len) _ _ _)
  naturality U V φ := by
    ext p
    exact (opF_gen φ.unop (⟨⟨_, c.τ, tO _ 0, tO _ (Fin.last _), p⟩, rfl, rfl⟩ :
      @Quiver.Hom (Q K U.unop.len) _ _ _)).symm

lemma κ_app {q : ℕ} (p : c.Cub.obj (op ⦋q⦌)) :
    c.κ.app _ p = gen (⟨⟨_, c.τ, tO _ 0, tO _ (Fin.last _), p⟩, rfl, rfl⟩ :
      @Quiver.Hom (Q K q) _ _ _) := rfl

/-- The flag of a cube point is flanked with full top. -/
def Int {q : ℕ} (p : c.Cub.obj (op ⦋q⦌)) : Prop :=
  (toFl p).bot = {0, Fin.last (c.m + 1)} ∧ (toFl p).top = Finset.univ

lemma toFl_map {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) (p : c.Cub.obj (op ⦋q⦌)) :
    toFl (c.Cub.map φ.op p) = (toFl p).reidx φ := by
  ext j t
  change t ∈ sv _ j ↔ t ∈ sv p (φ.toOrderHom j)
  rw [sv_map]

/-- **The cube boundary**: the non-flanked flags. -/
def bd : c.Cub.Subcomplex where
  obj U := {p | ¬ c.Int (q := U.unop.len) p}
  map {U V} f := by
    intro p hp hq
    apply hp
    obtain ⟨hb, ht⟩ := hq
    have e : toFl (c.Cub.map f p) = (toFl p).reidx f.unop := c.toFl_map f.unop p
    rw [e] at hb ht
    refine ⟨?_, ?_⟩
    · apply Finset.Subset.antisymm _ ?_
      · intro t ht'
        have : t ∈ ((toFl p).reidx f.unop).bot := (toFl p).mono (Fin.zero_le _) ht'
        rwa [hb] at this
      · intro t ht'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
        rcases ht' with rfl | rfl
        · exact (toFl p).h0
        · exact (toFl p).hl
    · refine Finset.eq_univ_of_forall fun t => ?_
      have : t ∈ ((toFl p).reidx f.unop).top := by rw [ht]; exact Finset.mem_univ t
      exact (toFl p).mono (Fin.le_last _) this

lemma mem_bd {q : ℕ} (p : c.Cub.obj (op ⦋q⦌)) : p ∈ c.bd.obj _ ↔ ¬ c.Int p := Iff.rfl

/-- The normal form of a cube point. -/
lemma nfh_κ {q : ℕ} (p : c.Cub.obj (op ⦋q⦌)) :
    nfh (c.κ.app _ p) = normB (c.m + 1) c.τ (toFl p) :=
  (nfF_gen' _).trans (normL_full c.τ p)

/-- The bead of an interior cube point. -/
abbrev bead {q : ℕ} (p : c.Cub.obj (op ⦋q⦌)) : NB K q := ⟨c.m, c.τ, toFl p⟩

lemma bead_normal {q : ℕ} (p : c.Cub.obj (op ⦋q⦌)) (hp : c.Int p) : (c.bead p).Normal :=
  ⟨c.nd, hp.1, hp.2⟩

lemma bead_notInL {q : ℕ} (p : c.Cub.obj (op ⦋q⦌)) : ¬ InL i (c.bead p) := c.nl

lemma nfh_κ_int {q : ℕ} (p : c.Cub.obj (op ⦋q⦌)) (hp : c.Int p) : nfh (c.κ.app _ p) = [c.bead p] :=
  (c.nfh_κ p).trans (normB_normal (c.bead p) (c.bead_normal p hp))

lemma muL_κ_int {q : ℕ} (p : c.Cub.obj (op ⦋q⦌)) (hp : c.Int p) :
    muL i (nfh (c.κ.app _ p)) = c.m := by
  rw [c.nfh_κ_int p hp, muL_cons]
  simp [c.bead_notInL p]

lemma muL_κ_le {q : ℕ} (p : c.Cub.obj (op ⦋q⦌)) : muL i (nfh (c.κ.app _ p)) ≤ c.m := by
  rw [c.nfh_κ]
  exact (muL_le_pot i _).trans ((normB_pot_le _ _ _).trans (by simp))

lemma muL_κ_bd {q : ℕ} (p : c.Cub.obj (op ⦋q⦌)) (hp : ¬ c.Int p) :
    muL i (nfh (c.κ.app _ p)) < c.m := by
  rcases Nat.lt_or_ge (muL i (nfh (c.κ.app _ p))) c.m with h | h
  · exact h
  · exfalso
    have h1 := c.muL_κ_le p
    rw [c.nfh_κ] at h h1
    have h2 : pot (normB (c.m + 1) c.τ (toFl p)) = c.m + 1 - 1 := by
      have := muL_le_pot i (normB (c.m + 1) c.τ (toFl p))
      have := normB_pot_le (c.m + 1) c.τ (toFl p)
      omega
    rcases Nat.eq_zero_or_pos c.m with h0 | h0
    · apply hp
      have hm : ∀ t : Fin (c.m + 2), t = 0 ∨ t = Fin.last (c.m + 1) := by
        intro t
        rcases Nat.eq_zero_or_pos t.val with ht | ht
        · exact Or.inl (Fin.ext ht)
        · exact Or.inr (Fin.ext (by have := t.isLt; simp; omega))
      refine ⟨?_, ?_⟩
      · ext t
        simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun _ => hm t, ?_⟩
        rintro (rfl | rfl)
        · exact (toFl p).h0
        · exact (toFl p).hl
      · refine Finset.eq_univ_of_forall fun t => ?_
        rcases hm t with rfl | rfl
        · exact (toFl p).zero_mem _
        · exact (toFl p).last_mem _
    · obtain ⟨-, hb, ht⟩ := normB_pot_eq (by omega) c.τ (toFl p) h2
      exact hp ⟨hb, ht⟩

end Cell

/-! ### The subcomplex of `L`-words and the filtration -/

variable (i) [Mono i]

/-- **Faces and degeneracies of `L`-words are `L`-words.** -/
theorem inL_face {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) {x y : K _⦋0⦌} (f : (HB x y).obj (op ⦋q⦌))
    (hf : ∀ b ∈ nfh f, InL i b) : ∀ b ∈ nfh ((HB x y).map φ.op f), InL i b := by
  obtain ⟨⟨l, hn, hc⟩, rfl⟩ := (nfEquiv q x y).surjective f
  have e1 : nfh (nfEquiv q x y ⟨l, hn, hc⟩) = l := nfF_rz l x y hc hn
  have e2 : nfh ((HB x y).map φ.op (nfEquiv q x y ⟨l, hn, hc⟩)) =
      l.flatMap fun b => normB (b.m + 1) b.τ (b.F.reidx φ) := nf_face φ l x y hc
  rw [e1] at hf
  rw [e2]
  intro b' hb'
  obtain ⟨b₀, hb₀, hb'⟩ := List.mem_flatMap.1 hb'
  obtain ⟨τ', hτ'⟩ := hf b₀ hb₀
  have := normB_inL i τ' (b₀.F.reidx φ)
  rw [hτ'] at this
  exact this b' hb'

/-- **The `L`-words** `HV a b ⊆ 𝔖K(a, b)`. -/
def HV (s t : K _⦋0⦌) : (HB s t).Subcomplex where
  obj U := {f | ∀ b ∈ nfh (q := U.unop.len) f, InL i b}
  map {_ _} φ := fun f hf => inL_face i φ.unop f hf


lemma mem_HV {s t : K _⦋0⦌} {q : ℕ} (f : (HB s t).obj (op ⦋q⦌)) :
    f ∈ (HV i s t).obj _ ↔ ∀ b ∈ nfh f, InL i b := Iff.rfl


lemma muL_HV {s t : K _⦋0⦌} {q : ℕ} (f : (HB s t).obj (op ⦋q⦌)) (hf : f ∈ (HV i s t).obj _) :
    muL i (nfh f) = 0 :=
  muL_eq_zero_of i hf

/-- **The cube filtration** `FB x y d = {f | muL f < d}`. -/
def FB (x y : K _⦋0⦌) (d : ℕ) : (HB x y).Subcomplex where
  obj U := {f | muL i (nfh (q := U.unop.len) f) < d}
  map {_ _} φ := fun f hf => lt_of_le_of_lt (muL_face i φ.unop f) hf

lemma mem_FB {x y : K _⦋0⦌} {q : ℕ} (f : (HB x y).obj (op ⦋q⦌)) (d : ℕ) :
    f ∈ (FB i x y d).obj _ ↔ muL i (nfh f) < d := Iff.rfl

lemma FB_zero (x y : K _⦋0⦌) : FB i x y 0 = ⊥ := by
  ext U f
  exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => h.elim⟩

lemma FB_mono (x y : K _⦋0⦌) : Monotone (FB i x y) :=
  fun _ _ h _ _ hf => lt_of_lt_of_le hf h

lemma FB_top (x y : K _⦋0⦌) : ⨆ d, FB i x y d = ⊤ := by
  ext U f
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.top_eq_univ,
    Set.mem_univ, iff_true]
  exact ⟨_, Nat.lt_succ_self (muL i (nfh (q := U.unop.len) f))⟩

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
