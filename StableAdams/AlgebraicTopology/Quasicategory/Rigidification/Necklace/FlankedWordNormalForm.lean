module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Flankification
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.MappingSpaceComparison
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.LetterCalculus
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normal forms of flanked words, pushforwards and the head bead

* `nB b`: the normal form of a single bead; `normB_flanked`: on a flanked flag it is the
  Eilenberg–Zilber bead;
* `ezB_push_mono`, `flatMap_push_mono`: normal forms commute with pushing along monomorphisms;
* `nfF_rH`: the normal form of `𝔖 g` (transported) applied to a realized word; `nfF_inj`: the
  normal-form functor is injective on each hom set;
* `head_cases`: a flanked bead in `Δ[M + 1] ∨ T` whose normal form starts the bead word of the
  necklace is either constant or a degeneracy of the head bead.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

variable {X Y : SSet.{u}} {q : ℕ}

/-- The normal form of a single bead. -/
noncomputable abbrev nB (b : NB X q) : List (NB X q) := normB (b.m + 1) b.τ b.F

/-- **On a flanked flag the normal form is the Eilenberg–Zilber bead.** -/
lemma normB_flanked {m : ℕ} (σ : X _⦋m + 1⦌) (F : Fl (m + 1) q)
    (hbot : F.bot = {0, Fin.last (m + 1)}) (htop : F.top = Finset.univ) :
    normB (m + 1) σ F = ezB σ F := by
  have hJ : ¬ F.intJ.Nonempty := by
    rintro ⟨t, ht⟩
    obtain ⟨h1, h2, h3⟩ := (F.mem_intJ t).1 ht
    change t ∈ F.bot at h1
    rw [hbot] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl
    · simp at h2
    · simp at h3
  exact normB_ez σ F htop hJ

lemma nB_flanked (b : NB X q) (hb : b.F.bot = {0, Fin.last (b.m + 1)} ∧ b.F.top = Finset.univ) :
    nB b = ezB b.τ b.F :=
  normB_flanked b.τ b.F hb.1 hb.2

lemma app_inj_of_mono (g : X ⟶ Y) [Mono g] (U : SimplexCategoryᵒᵖ) : Function.Injective (g.app U) :=
  (mono_iff_injective _).1 (inferInstance : Mono (g.app U))

/-- Eilenberg–Zilber beads commute with monomorphisms. -/
lemma ezB_push_mono (g : X ⟶ Y) [Mono g] {n : ℕ} (σ : X _⦋n⦌) (F : Fl n q) :
    ezB (g.app _ σ) F = (ezB σ F).map (NB.push g) := by
  obtain ⟨m, p, hp, τ, hτ⟩ := X.exists_nonDegenerate σ
  rw [ezB_eq σ F p τ hτ, ezB_eq (g.app _ σ) F p
    ⟨g.app _ τ.1, (SSet.nonDegenerate_iff_of_mono g τ.1).2 τ.2⟩
    (by rw [hτ]; exact NatTrans.naturality_apply g _ _)]
  cases m <;> rfl

/-- A word whose flags are flanked; flanked words are stable under pushforward. -/
lemma flanked_push (g : X ⟶ Y) {l : List (NB X q)} (hl : Flanked l) : Flanked (l.map (NB.push g)) := by
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
  exact hl b hb

lemma flanked_nw {l : List (NB X q)} (hl : Flanked l) : Flanked (nw.{u} l) :=
  fun c hc => (nw_normal l hl c hc).2

lemma flanked_of_normal {l : List (NB X q)} (hl : ∀ b ∈ l, b.Normal) : Flanked l :=
  fun c hc => (hl c hc).2

/-- **Normal forms of flanked words commute with monomorphisms.** -/
lemma flatMap_push_mono (g : X ⟶ Y) [Mono g] (l : List (NB X q)) (hl : Flanked l) :
    (l.map (NB.push g)).flatMap nB = (l.flatMap nB).map (NB.push g) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append,
      ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))]
    congr 1
    rw [nB_flanked (NB.push g b) (hl b List.mem_cons_self), nB_flanked b (hl b List.mem_cons_self)]
    exact ezB_push_mono g b.τ b.F

lemma push_inj (g : X ⟶ Y) [Mono g] : Function.Injective (NB.push (q := q) g) := by
  rintro ⟨m, τ, F⟩ ⟨m', τ', F'⟩ h
  simp only [NB.push, NB.mk.injEq] at h
  obtain ⟨rfl, h1, h2⟩ := h
  obtain rfl := eq_of_heq h2
  obtain rfl := app_inj_of_mono g _ (eq_of_heq h1)
  rfl

lemma map_push_inj (g : X ⟶ Y) [Mono g] {l l' : List (NB X q)}
    (h : l.map (NB.push g) = l'.map (NB.push g)) : l = l' :=
  (List.map_injective_iff.2 (push_inj g)) h

/-! ### Normal forms of transported hom maps -/

/-- **The normal form of `𝔖 g` on a realized word.** -/
lemma nfF_rH (g : X ⟶ Y) {a b : X _⦋0⦌} {a' b' : Y _⦋0⦌} (ha : g.app _ a = a')
    (hb : g.app _ b = b') (l : List (NB X q)) (h : Chn a b l) :
    (nfF q).map (X := mkO Y q a') (Y := mkO Y q b') ((rH g ha hb).app (op ⦋q⦌) (rz l a b h)) =
      (l.map (NB.push g)).flatMap nB := by
  subst ha hb
  unfold rH
  change (nfF q).map ((eqToHom (hom_transport2 Y (rfl : g.app _ a = g.app _ a)
    (rfl : g.app _ b = g.app _ b))).app (op ⦋q⦌)
    (((rigMap g).map (Rig.mk a) (Rig.mk b)).app (op ⦋q⦌) (rz l a b h))) = _
  refine (congrArg (fun f => (nfF q).map (X := mkO Y q (g.app _ a)) (Y := mkO Y q (g.app _ b)) f)
    (homS_eqToHom_app (K := Y) rfl rfl _ q
      (((rigMap g).map (Rig.mk a) (Rig.mk b)).app (op ⦋q⦌) (rz l a b h)))).trans ?_
  simp only [eqToHom_refl, Category.id_comp]
  refine Eq.trans (congrArg (nfF q).map (Category.comp_id _)) ?_
  exact (nfF_rigMap g l a b h).trans (List.flatMap_map (NB.push g) nB l).symm

/-- **The normal-form functor is injective on hom sets.** -/
lemma nfF_inj {x y : X _⦋0⦌}
    {f g : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig X) (Rig.mk y)).obj (op ⦋q⦌)}
    (h : (nfF q).map (X := mkO X q x) (Y := mkO X q y) f = (nfF q).map (X := mkO X q x) (Y := mkO X q y) g) :
    f = g := by
  have e1 := nfEquiv_symm q x y f
  have e2 := nfEquiv_symm q x y g
  exact (nfEquiv q x y).symm.injective (Subtype.ext (e1.trans (h.trans e2.symm)))

/-! ### Vertices of degeneracies -/

lemma v0_map_epi {m n : ℕ} (p : ⦋m + 1⦌ ⟶ ⦋n + 1⦌) [Epi p] (σ : X _⦋n + 1⦌) :
    v0 (X.map p.op σ) = v0 σ :=
  map_map_eq σ _ _ _ (by ext t : 3; simp [epi_zero p])

lemma v1_map_epi {m n : ℕ} (p : ⦋m + 1⦌ ⟶ ⦋n + 1⦌) [Epi p] (σ : X _⦋n + 1⦌) :
    v1 (X.map p.op σ) = v1 σ :=
  map_map_eq σ _ _ _ (by ext t : 3; simp [epi_last p])

lemma v0_cstU {m : ℕ} (x : X _⦋0⦌) : v0 (cstU ⦋m + 1⦌ x) = x :=
  (map_map_eq x _ _ (𝟙 _) (by ext t : 3; simp)).trans (by rw [op_id, Functor.map_id_apply])

lemma v1_cstU {m : ℕ} (x : X _⦋0⦌) : v1 (cstU ⦋m + 1⦌ x) = x :=
  (map_map_eq x _ _ (𝟙 _) (by ext t : 3; simp)).trans (by rw [op_id, Functor.map_id_apply])

lemma app_cstU (g : X ⟶ Y) (U : SimplexCategory) (x : X _⦋0⦌) :
    g.app _ (cstU U x) = cstU U (g.app _ x) :=
  NatTrans.naturality_apply g _ x

lemma map_zero_eq_cstU {m : ℕ} (p : ⦋m⦌ ⟶ ⦋0⦌) (x : X _⦋0⦌) : X.map p.op x = cstU ⦋m⦌ x :=
  map_eq_of x (by ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _)

instance const_zero_epi (m : ℕ) : Epi (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) :=
  SimplexCategory.epi_iff_surjective.2 fun _ => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩

lemma vtx_nonDeg (x : X _⦋0⦌) : x ∈ X.nonDegenerate 0 := by
  rw [SSet.nondegenerate_zero]; trivial

/-! ### The head bead of a list necklace -/

variable {M : ℕ} {L : List ℕ}

/-- **A flanked bead in `Δ[M + 1] ∨ T` whose normal form begins the bead word of the necklace.**
Either it is constant (and contributes nothing), or it is a degeneracy of the head bead (and
contributes exactly the head bead). -/
lemma head_cases {m : ℕ} (a : (neck.{u} (shL (M :: L))) _⦋m + 1⦌) (F : Fl (m + 1) q)
    (hF : F.bot = {0, Fin.last (m + 1)} ∧ F.top = Finset.univ) (G : Fl (M + 1) q)
    (T R : List (NB (neck.{u} (shL (M :: L))) q))
    (h : normB (m + 1) a F ++ T = ⟨M, headB M L, G⟩ :: R) :
    (normB (m + 1) a F = [] ∧ T = ⟨M, headB M L, G⟩ :: R ∧ a = cstU _ (v0 a)) ∨
      (∃ (p : ⦋m + 1⦌ ⟶ ⦋M + 1⦌) (_ : Epi p), a = (neck.{u} (shL (M :: L))).map p.op (headB M L) ∧
        F.push p (epi_zero p) (epi_last p) = G ∧ normB (m + 1) a F = [⟨M, headB M L, G⟩] ∧ T = R) := by
  rw [normB_flanked a F hF.1 hF.2] at h ⊢
  obtain ⟨d, p, hp, ρ, hρ⟩ := (neck.{u} (shL (M :: L))).exists_nonDegenerate a
  rw [ezB_eq a F p ρ hρ] at h ⊢
  cases d with
  | zero =>
    refine Or.inl ⟨rfl, h, ?_⟩
    rw [hρ, map_zero_eq_cstU, v0_cstU]
  | succ d =>
    right
    change (⟨d, ρ.1, F.push p (epi_zero p) (epi_last p)⟩ : NB _ q) :: T = _ at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    simp only [NB.mk.injEq] at h1
    obtain ⟨hd, h3, h4⟩ := h1
    subst d
    have h3' : ρ.1 = headB M L := eq_of_heq h3
    refine ⟨p, hp, by rw [hρ, h3'], eq_of_heq h4, ?_, h2⟩
    change [(⟨M, ρ.1, F.push p (epi_zero p) (epi_last p)⟩ : NB _ q)] = _
    rw [h3', eq_of_heq h4]

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
