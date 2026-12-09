module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Free.Adjunction
public import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Finite-prefix truncations of sequential spectra

For a retained sequential spectrum `X` (`StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}`), the truncation `X^[n]` keeps the levels
`X_0, …, X_n` and freely suspends above: `X^[n]_{n+j} = C^{∧j} ∧ X_n` with identity structure maps from
degree `n` on. To avoid `m - n` casts it is built by recursion on `n`:

* `cons A Y s`: the spectrum `A, Y_0, Y_1, …` with first structure map `s : C ∧ A ⟶ Y_0`;
* `trunc 0 X = Σ^∞ X_0` and `trunc (n+1) X = cons X_0 (trunc n (shift X)) (σ_0)`;
* `ι n X : X^[n] ⟶ X`, the actual comparison (identity in the levels `≤ n`, the iterated structure maps
  of `X` above), and the transitions `τ n X : X^[n] ⟶ X^[n+1]` with **`τ_ι`**: `τ ≫ ι = ι`;
* **`isIso_ι_f`**: `(ι n X)_k` is an isomorphism for every `k ≤ n` (literally an identity up to the level
  identification).
-/

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab.Trunc

open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.SeqFree

lemma smashMap_id_id (A B : PtSSet.{0}) : PtSSet.smashMap (𝟙 A) (𝟙 B) = 𝟙 _ :=
  NatTrans.ext <| funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun _ _ => rfl

lemma comp_eqToHom_eqToHom {A B C : PtSSet.{0}} (f : A ⟶ B) (h : B = C) (h' : C = B) :
    (f ≫ eqToHom h) ≫ eqToHom h' = f := by
  subst h; simp

lemma comp_eqToHom_eqToHom' {A B C D : PtSSet.{0}} (f : A ⟶ B) (h : B = C) (h' : C = D)
    (h'' : B = D) : (f ≫ eqToHom h) ≫ eqToHom h' = f ≫ eqToHom h'' := by
  subst h h'; simp

lemma smashId_comp {A B : PtSSet.{0}} (g : PtSSet.smash ptCircle A ⟶ B) :
    PtSSet.smashMap (𝟙 ptCircle) (𝟙 A) ≫ g = g := by
  rw [smashMap_id_id, Category.id_comp]

/-- Levels of `cons A Y s`: `A, Y_0, Y_1, …`. -/
def consE (A : PtSSet.{0}) (Y : Spectrum.{0}) : ℕ → PtSSet.{0}
  | 0 => A
  | m + 1 => Y.E m

/-- Structure maps of `cons A Y s`. -/
def consσ (A : PtSSet.{0}) (Y : Spectrum.{0}) (s : PtSSet.smash ptCircle A ⟶ Y.E 0) :
    ∀ m, PtSSet.smash ptCircle (consE A Y m) ⟶ consE A Y (m + 1)
  | 0 => s
  | m + 1 => Y.σ m

/-- The spectrum `A, Y_0, Y_1, …` with first structure map `s`. -/
def cons (A : PtSSet.{0}) (Y : Spectrum.{0}) (s : PtSSet.smash ptCircle A ⟶ Y.E 0) : Spectrum.{0} where
  E := consE A Y
  σ := consσ A Y s

/-- Levelwise components of a map out of `cons A Y s`. -/
def consLiftF {A : PtSSet.{0}} {Y X : Spectrum.{0}} (h0 : A ⟶ X.E 0) (h : Y ⟶ shift X) :
    ∀ m, consE A Y m ⟶ X.E m
  | 0 => h0
  | m + 1 => h.f m

/-- A map out of `cons A Y s` from its level-zero component and a map `Y ⟶ shift X`. -/
def consLift {A : PtSSet.{0}} {Y X : Spectrum.{0}} {s : PtSSet.smash ptCircle A ⟶ Y.E 0}
    (h0 : A ⟶ X.E 0) (h : Y ⟶ shift X)
    (w : s ≫ h.f 0 = PtSSet.smashMap (𝟙 ptCircle) h0 ≫ X.σ 0) : cons A Y s ⟶ X :=
  ⟨consLiftF h0 h, fun m => by
    cases m with
    | zero => exact w
    | succ m => exact h.comm m⟩

@[simp] lemma consLift_f_zero {A : PtSSet.{0}} {Y X : Spectrum.{0}} {s : PtSSet.smash ptCircle A ⟶ Y.E 0}
    (h0 : A ⟶ X.E 0) (h : Y ⟶ shift X) (w : s ≫ h.f 0 = PtSSet.smashMap (𝟙 ptCircle) h0 ≫ X.σ 0) :
    (consLift h0 h w).f 0 = h0 := rfl

@[simp] lemma consLift_f_succ {A : PtSSet.{0}} {Y X : Spectrum.{0}} {s : PtSSet.smash ptCircle A ⟶ Y.E 0}
    (h0 : A ⟶ X.E 0) (h : Y ⟶ shift X) (w : s ≫ h.f 0 = PtSSet.smashMap (𝟙 ptCircle) h0 ≫ X.σ 0)
    (m : ℕ) : (consLift h0 h w).f (m + 1) = h.f m := rfl

/-- The truncation together with its level-zero identification. -/
def truncAux : (n : ℕ) → (X : Spectrum.{0}) → {Z : Spectrum.{0} // Z.E 0 = X.E 0}
  | 0, X => ⟨seqSuspension (X.E 0), rfl⟩
  | n + 1, X => ⟨cons (X.E 0) (truncAux n (shift X)).1
      (X.σ 0 ≫ eqToHom (truncAux n (shift X)).2.symm), rfl⟩

/-- **The truncation `X^[n]`.** -/
def trunc (n : ℕ) (X : Spectrum.{0}) : Spectrum.{0} := (truncAux n X).1

lemma trunc_E_zero (n : ℕ) (X : Spectrum.{0}) : (trunc n X).E 0 = X.E 0 := (truncAux n X).2

lemma trunc_zero (X : Spectrum.{0}) : trunc 0 X = seqSuspension (X.E 0) := rfl

lemma trunc_succ (n : ℕ) (X : Spectrum.{0}) :
    trunc (n + 1) X = cons (X.E 0) (trunc n (shift X)) (X.σ 0 ≫ eqToHom (trunc_E_zero n (shift X)).symm) :=
  rfl

/-- The comparison `X^[n] ⟶ X` with its level-zero component. -/
def ιAux : (n : ℕ) → (X : Spectrum.{0}) →
    {f : trunc n X ⟶ X // f.f 0 = eqToHom (trunc_E_zero n X)}
  | 0, X => ⟨(suspHomEquiv (X.E 0) X).symm (𝟙 _), rfl⟩
  | n + 1, X => ⟨consLift (𝟙 _) (ιAux n (shift X)).1 (by
      rw [(ιAux n (shift X)).2]
      exact (comp_eqToHom_eqToHom _ _ _).trans (smashId_comp _).symm), rfl⟩

/-- **The comparison `ι : X^[n] ⟶ X`.** -/
def ι (n : ℕ) (X : Spectrum.{0}) : trunc n X ⟶ X := (ιAux n X).1

lemma ι_f_zero (n : ℕ) (X : Spectrum.{0}) : (ι n X).f 0 = eqToHom (trunc_E_zero n X) := (ιAux n X).2

lemma ι_succ_f_succ (n : ℕ) (X : Spectrum.{0}) (m : ℕ) : (ι (n + 1) X).f (m + 1) = (ι n (shift X)).f m :=
  rfl

lemma trunc_E_zero_succ (n : ℕ) (X : Spectrum.{0}) : (trunc n X).E 0 = (trunc (n + 1) X).E 0 :=
  (trunc_E_zero n X).trans (trunc_E_zero (n + 1) X).symm

/-- The transition `X^[n] ⟶ X^[n+1]` with its level-zero component. -/
def τAux : (n : ℕ) → (X : Spectrum.{0}) →
    {g : trunc n X ⟶ trunc (n + 1) X // g.f 0 = eqToHom (trunc_E_zero_succ n X)}
  | 0, X => ⟨(suspHomEquiv (X.E 0) (trunc 1 X)).symm (𝟙 _), rfl⟩
  | n + 1, X => ⟨consLift (X := trunc (n + 2) X) (𝟙 _) (τAux n (shift X)).1 (by
      rw [(τAux n (shift X)).2]
      exact (comp_eqToHom_eqToHom' _ _ _ _).trans (smashId_comp _).symm), rfl⟩

/-- **The transition `τ : X^[n] ⟶ X^[n+1]`.** -/
def τ (n : ℕ) (X : Spectrum.{0}) : trunc n X ⟶ trunc (n + 1) X := (τAux n X).1

lemma τ_succ_f_succ (n : ℕ) (X : Spectrum.{0}) (m : ℕ) : (τ (n + 1) X).f (m + 1) = (τ n (shift X)).f m :=
  rfl

/-- **`τ ≫ ι = ι`.** -/
theorem τ_ι : ∀ (n : ℕ) (X : Spectrum.{0}), τ n X ≫ ι (n + 1) X = ι n X
  | 0, X => (suspHomEquiv (X.E 0) X).injective rfl
  | n + 1, X => Spectrum.hom_ext fun m => by
      cases m with
      | zero => rfl
      | succ m =>
        change (τ n (shift X)).f m ≫ (ι (n + 1) (shift X)).f m = (ι n (shift X)).f m
        rw [← Spectrum.comp_f, τ_ι n (shift X)]

/-- **In the levels `k ≤ n`, the comparison `X^[n]_k ⟶ X_k` is an isomorphism.** -/
theorem isIso_ι_f : ∀ (n : ℕ) (X : Spectrum.{0}) (k : ℕ), k ≤ n → IsIso ((ι n X).f k)
  | 0, X, k, hk => by
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      rw [ι_f_zero]; infer_instance
  | n + 1, X, 0, _ => by rw [ι_f_zero]; infer_instance
  | n + 1, X, k + 1, hk => by
      rw [ι_succ_f_succ]; exact isIso_ι_f n (shift X) k (Nat.le_of_succ_le_succ hk)

/-! ### `X` is the sequential union of its truncations -/

/-- A cocone over an `ℕ`-diagram whose legs are isomorphisms from some stage on is a colimit. -/
noncomputable def isColimitOfEventuallyIso {D : Type*} [Category D] (F : ℕ ⥤ D) (c : Cocone F) (k : ℕ)
    (h : ∀ n, k ≤ n → IsIso (c.ι.app n)) : IsColimit c where
  desc s := have := h k le_rfl; inv (c.ι.app k) ≫ s.ι.app k
  fac s j := by
    have := h k le_rfl
    have key : ∀ N (hj : j ≤ N) (hk : k ≤ N),
        c.ι.app j ≫ inv (c.ι.app k) ≫ s.ι.app k = s.ι.app j := by
      intro N hj hk
      have := h N hk
      have e1 : c.ι.app j = F.map (homOfLE hj) ≫ c.ι.app N := (c.w _).symm
      have e2 : c.ι.app k = F.map (homOfLE hk) ≫ c.ι.app N := (c.w _).symm
      have s1 : s.ι.app j = F.map (homOfLE hj) ≫ s.ι.app N := (s.w _).symm
      have s2 : s.ι.app k = F.map (homOfLE hk) ≫ s.ι.app N := (s.w _).symm
      have : IsIso (F.map (homOfLE hk)) := by
        have e : F.map (homOfLE hk) = c.ι.app k ≫ inv (c.ι.app N) := by
          rw [e2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        rw [e]; infer_instance
      have hinv : inv (c.ι.app k) = inv (c.ι.app N) ≫ inv (F.map (homOfLE hk)) :=
        IsIso.inv_eq_of_hom_inv_id (by
          rw [e2, Category.assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id])
      rw [hinv, s2, e1, s1, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
        IsIso.inv_hom_id_assoc]
    exact key (max j k) (le_max_left _ _) (le_max_right _ _)
  uniq s m hm := by
    have := h k le_rfl
    rw [← hm k, IsIso.inv_hom_id_assoc]

/-- The truncation tower `X^[0] ⟶ X^[1] ⟶ ⋯`. -/
def truncDiagram (X : Spectrum.{0}) : ℕ ⥤ Spectrum.{0} := Functor.ofSequence (fun n => τ n X)

/-- `ι` typed by the truncation tower. -/
def ιD (X : Spectrum.{0}) (n : ℕ) : (truncDiagram X).obj n ⟶ X := ι n X

lemma truncDiagram_map_succ_ιD (X : Spectrum.{0}) (j : ℕ) :
    (truncDiagram X).map (homOfLE (Nat.le_succ j)) ≫ ιD X (j + 1) = ιD X j := by
  change (Functor.ofSequence (fun n => τ n X)).map (homOfLE (Nat.le_succ j)) ≫ ιD X (j + 1) = ιD X j
  rw [Functor.ofSequence_map_homOfLE_succ]
  exact τ_ι j X

lemma truncDiagram_map_ιD (X : Spectrum.{0}) {i j : ℕ} (hij : i ≤ j) :
    (truncDiagram X).map (homOfLE hij) ≫ ιD X j = ιD X i := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl i) = 𝟙 i from rfl, CategoryTheory.Functor.map_id, Category.id_comp]
  | succ j hij ih =>
    rw [show homOfLE (Nat.le_succ_of_le hij) = homOfLE hij ≫ homOfLE (Nat.le_succ j) from rfl,
      CategoryTheory.Functor.map_comp, Category.assoc, truncDiagram_map_succ_ιD, ih]

/-- **The cocone `ι : X^[n] ⟶ X` over the truncation tower.** -/
def truncCocone (X : Spectrum.{0}) : Cocone (truncDiagram X) where
  pt := X
  ι :=
    { app := fun n => ιD X n
      naturality := fun _ _ f =>
        (truncDiagram_map_ιD X (leOfHom f)).trans (Category.comp_id _).symm }

/-- Each level of the truncation cocone is a colimit (the legs are isomorphisms from stage `k` on). -/
noncomputable def levelIsColimit (X : Spectrum.{0}) (k : ℕ) :
    IsColimit ((Spectrum.level k).mapCocone (truncCocone X)) :=
  isColimitOfEventuallyIso _ _ k fun n hn => isIso_ι_f n X k hn

/-- The levelwise descended maps. -/
noncomputable def descF (X : Spectrum.{0}) (s : Cocone (truncDiagram X)) (k : ℕ) : X.E k ⟶ s.pt.E k :=
  (levelIsColimit X k).desc ((Spectrum.level k).mapCocone s)

lemma ι_descF (X : Spectrum.{0}) (s : Cocone (truncDiagram X)) (j k : ℕ) :
    (ι j X).f k ≫ descF X s k = (s.ι.app j).f k :=
  (levelIsColimit X k).fac _ j

/-- **`X` is the colimit of its truncations** (the actual sequential union, every level eventually
literally `X_k`). -/
noncomputable def truncIsColimit (X : Spectrum.{0}) : IsColimit (truncCocone X) where
  desc s :=
    { f := descF X s
      comm := fun k => by
        have hs : IsColimit ((PtSSet.smashLeft ptCircle).mapCocone
            ((Spectrum.level k).mapCocone (truncCocone X))) :=
          isColimitOfPreserves _ (levelIsColimit X k)
        refine hs.hom_ext fun j => ?_
        change PtSSet.smashMap (𝟙 ptCircle) ((ι j X).f k) ≫ X.σ k ≫ descF X s (k + 1) =
          PtSSet.smashMap (𝟙 ptCircle) ((ι j X).f k) ≫
            PtSSet.smashMap (𝟙 ptCircle) (descF X s k) ≫ s.pt.σ k
        have e1 : PtSSet.smashMap (𝟙 ptCircle) ((ι j X).f k) ≫ X.σ k ≫ descF X s (k + 1) =
            (trunc j X).σ k ≫ (s.ι.app j).f (k + 1) := by
          rw [← Category.assoc, ← (ι j X).comm k, Category.assoc, ι_descF]
        have e2 := (s.ι.app j).comm k
        have e3 : PtSSet.smashMap (𝟙 ptCircle) ((ι j X).f k) ≫
            PtSSet.smashMap (𝟙 ptCircle) (descF X s k) ≫ s.pt.σ k =
              PtSSet.smashMap (𝟙 ptCircle) ((s.ι.app j).f k) ≫ s.pt.σ k := by
          rw [← Category.assoc, Spectrum.smashMap_id_comp, ι_descF]
          rfl
        exact e1.trans (e2.trans e3.symm) }
  fac s j := Spectrum.hom_ext fun k => ι_descF X s j k
  uniq s m hm := Spectrum.hom_ext fun k =>
    (levelIsColimit X k).uniq ((Spectrum.level k).mapCocone s) (m.f k) fun j =>
      congrArg (fun g => Spectrum.Hom.f g k) (hm j)

end StableAdams.ConnectiveComplexKTheory.SymStab.Trunc
