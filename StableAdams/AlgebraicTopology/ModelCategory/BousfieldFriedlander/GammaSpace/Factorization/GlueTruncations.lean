module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Basic
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Assembling a diagram on `𝓕` from compatible truncations

Given diagrams `S k` on the truncations `𝓕_{≤ k}` (`FinPtLT (k+1)`) with isomorphisms
`θ k : S (k+1)|_{≤ k} ≅ S k`, there is a diagram `S∞` on `𝓕` whose restriction to every
`𝓕_{≤ k}` is identified with `S k` (`assemble`, `assembleRes`). Its value at `X` is
`S X.n` at `X`; the map of `f : X ⟶ Y` is the map of `S m` (`m ≥ X.n, Y.n`) conjugated by the
transport isomorphisms, which is independent of `m`. Compatible families of morphisms assemble
likewise (`assembleMap`).

This is the bookkeeping for rank-by-rank constructions (the BF factorizations).
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory

universe u v w

namespace StableAdams.SectionedFibrationClassification.BFGamma.Asm

/-- `𝓕_{≤ k} ⊆ 𝓕_{≤ m}`. -/
abbrev jjj (k m : ℕ) (h : k ≤ m) : FinPtLT (k + 1) ⥤ FinPtLT (m + 1) :=
  ObjectProperty.ιOfLE (fun _ hX => lt_of_lt_of_le hX (Nat.succ_le_succ h))

/-- `𝓕_{≤ k} ⊆ 𝓕_{≤ k+1}`. -/
abbrev jj (k : ℕ) : FinPtLT (k + 1) ⥤ FinPtLT (k + 2) := jjj k (k + 1) (Nat.le_succ k)

/-- The object `X` of `𝓕_{≤ X.n}`. -/
abbrev top (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) : FinPtLT (X.n + 1) := ⟨X, Nat.lt_succ_self _⟩

variable {V : Type v} [Category.{w} V] (S : ∀ k : ℕ, FinPtLT (k + 1) ⥤ V)
  (θ : ∀ k : ℕ, jj k ⋙ S (k + 1) ≅ S k)

/-- Transport isomorphisms `S m (X) ≅ S k (X)` for `X ∈ 𝓕_{≤ k}`, `k ≤ m`. -/
noncomputable def tc (k : ℕ) (X : FinPtLT (k + 1)) {m : ℕ} (h : k ≤ m) :
    (S m).obj ((jjj k m h).obj X) ≅ (S k).obj X :=
  Nat.leRec (motive := fun m h => (S m).obj ((jjj k m h).obj X) ≅ (S k).obj X)
    (Iso.refl _) (fun m h e => (θ m).app ((jjj k m h).obj X) ≪≫ e) h

lemma tc_self (k : ℕ) (X : FinPtLT (k + 1)) : tc S θ k X (le_refl k) = Iso.refl _ :=
  Nat.leRec_self _ _

lemma tc_succ (k : ℕ) (X : FinPtLT (k + 1)) {m : ℕ} (h : k ≤ m) :
    tc S θ k X (h.trans (Nat.le_succ m)) = (θ m).app ((jjj k m h).obj X) ≪≫ tc S θ k X h :=
  Nat.leRec_succ _ _ h

lemma tc_nat (k : ℕ) {X Y : FinPtLT (k + 1)} (f : X ⟶ Y) {m : ℕ} (h : k ≤ m) :
    (S m).map ((jjj k m h).map f) ≫ (tc S θ k Y h).hom = (tc S θ k X h).hom ≫ (S k).map f := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [tc_self, tc_self]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ m h ih =>
    rw [tc_succ S θ k X h, tc_succ S θ k Y h, Iso.trans_hom, Iso.trans_hom, Iso.app_hom,
      Iso.app_hom, Category.assoc ((θ m).hom.app _), ← ih, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (θ m).hom.naturality ((jjj k m h).map f)

lemma tc_trans (k : ℕ) (X : FinPtLT (k + 1)) {m m' : ℕ} (h : k ≤ m) (hm : m ≤ m') :
    tc S θ k X (h.trans hm) = tc S θ m ((jjj k m h).obj X) hm ≪≫ tc S θ k X h := by
  induction m', hm using Nat.le_induction with
  | base => rw [tc_self, Iso.refl_trans]
  | succ m' hm ih =>
    rw [tc_succ S θ k X (h.trans hm), ih, tc_succ S θ m ((jjj k m h).obj X) hm, Iso.trans_assoc]
    rfl

/-- The map of `f : X ⟶ Y`, computed at a common stage `m`. -/
noncomputable def mapAt {X Y : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : X ⟶ Y) (m : ℕ) (hX : X.n ≤ m) (hY : Y.n ≤ m) :
    (S X.n).obj (top X) ⟶ (S Y.n).obj (top Y) :=
  (tc S θ X.n (top X) hX).inv ≫
    (S m).map (ObjectProperty.homMk f : (jjj X.n m hX).obj (top X) ⟶ (jjj Y.n m hY).obj (top Y)) ≫
      (tc S θ Y.n (top Y) hY).hom

lemma mapAt_indep {X Y : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : X ⟶ Y) {m m' : ℕ} (hm : m ≤ m') (hX : X.n ≤ m)
    (hY : Y.n ≤ m) : mapAt S θ f m' (hX.trans hm) (hY.trans hm) = mapAt S θ f m hX hY := by
  have key : (tc S θ m ((jjj X.n m hX).obj (top X)) hm).inv ≫
      (S m').map (ObjectProperty.homMk f : (jjj X.n m' (hX.trans hm)).obj (top X) ⟶
        (jjj Y.n m' (hY.trans hm)).obj (top Y)) ≫ (tc S θ m ((jjj Y.n m hY).obj (top Y)) hm).hom =
      (S m).map (ObjectProperty.homMk f : (jjj X.n m hX).obj (top X) ⟶ (jjj Y.n m hY).obj (top Y)) := by
    rw [Iso.inv_comp_eq]
    exact tc_nat S θ m (ObjectProperty.homMk f : (jjj X.n m hX).obj (top X) ⟶
      (jjj Y.n m hY).obj (top Y)) hm
  unfold mapAt
  rw [tc_trans S θ X.n (top X) hX hm, tc_trans S θ Y.n (top Y) hY hm, Iso.trans_inv,
    Iso.trans_hom, Category.assoc]
  congr 1
  rw [reassoc_of% key]

lemma mapAt_eq {X Y : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : X ⟶ Y) {m m' : ℕ} (hX : X.n ≤ m) (hY : Y.n ≤ m)
    (hX' : X.n ≤ m') (hY' : Y.n ≤ m') : mapAt S θ f m hX hY = mapAt S θ f m' hX' hY' := by
  rw [← mapAt_indep S θ f (le_max_left m m') hX hY, ← mapAt_indep S θ f (le_max_right m m') hX' hY']

/-- **The assembled diagram on `𝓕`.** -/
noncomputable def assemble : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ V where
  obj X := (S X.n).obj (top X)
  map {X Y} f := mapAt S θ f (max X.n Y.n) (le_max_left _ _) (le_max_right _ _)
  map_id X := by
    rw [mapAt_eq S θ (𝟙 X) _ _ (le_refl X.n) (le_refl X.n), mapAt, tc_self]
    erw [CategoryTheory.Functor.map_id]
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp]
    exact Category.comp_id _
  map_comp {X Y W} f g := by
    have h1 : max X.n Y.n ≤ max (max X.n Y.n) W.n := le_max_left _ _
    have h2 : max Y.n W.n ≤ max (max X.n Y.n) W.n :=
      max_le ((le_max_right X.n Y.n).trans h1) (le_max_right _ _)
    have h3 : max X.n W.n ≤ max (max X.n Y.n) W.n :=
      max_le ((le_max_left X.n Y.n).trans h1) (le_max_right _ _)
    rw [← mapAt_indep S θ f h1, ← mapAt_indep S θ g h2, ← mapAt_indep S θ (f ≫ g) h3]
    unfold mapAt
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← (S _).map_comp_assoc]
    rfl

lemma assemble_map {X Y : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : X ⟶ Y) (m : ℕ) (hX : X.n ≤ m) (hY : Y.n ≤ m) :
    (assemble S θ).map f = mapAt S θ f m hX hY :=
  mapAt_eq S θ f _ _ hX hY

/-- **Restriction of the assembled diagram to `𝓕_{≤ k}`.** -/
noncomputable def assembleRes (k : ℕ) : incl (k + 1) ⋙ assemble S θ ≅ S k :=
  NatIso.ofComponents (fun X => (tc S θ X.obj.n (top X.obj) (Nat.le_of_lt_succ X.property)).symm)
    (fun {X Y} f => by
      change (assemble S θ).map f.hom ≫ _ = _ ≫ _
      rw [assemble_map S θ f.hom k (Nat.le_of_lt_succ X.property) (Nat.le_of_lt_succ Y.property)]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _)))))

/-! ### Morphisms of towers -/

variable {S θ} {S' : ∀ k : ℕ, FinPtLT (k + 1) ⥤ V} {θ' : ∀ k : ℕ, jj k ⋙ S' (k + 1) ≅ S' k}
  (φ : ∀ k, S k ⟶ S' k)
  (hφ : ∀ k (X : FinPtLT (k + 1)),
    (θ k).hom.app X ≫ (φ k).app X = (φ (k + 1)).app ((jj k).obj X) ≫ (θ' k).hom.app X)

include hφ in
lemma tc_compat (k : ℕ) (X : FinPtLT (k + 1)) {m : ℕ} (h : k ≤ m) :
    (tc S θ k X h).hom ≫ (φ k).app X = (φ m).app ((jjj k m h).obj X) ≫ (tc S' θ' k X h).hom := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [tc_self, tc_self]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ m h ih =>
    rw [tc_succ S θ k X h, tc_succ S' θ' k X h, Iso.trans_hom, Iso.trans_hom, Category.assoc, ih,
      ← Category.assoc, Iso.app_hom, hφ, Category.assoc]
    rfl

include hφ in
lemma tc_compat_inv (k : ℕ) (X : FinPtLT (k + 1)) {m : ℕ} (h : k ≤ m) :
    (tc S θ k X h).inv ≫ (φ m).app ((jjj k m h).obj X) = (φ k).app X ≫ (tc S' θ' k X h).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, tc_compat φ hφ k X h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- **Assembled morphism.** -/
noncomputable def assembleMap : assemble S θ ⟶ assemble S' θ' where
  app X := (φ X.n).app (top X)
  naturality {X Y} f := by
    change mapAt S θ f _ _ _ ≫ _ = _ ≫ mapAt S' θ' f _ _ _
    unfold mapAt
    rw [Category.assoc, Category.assoc, tc_compat φ hφ Y.n (top Y), (φ _).naturality_assoc,
      ← Category.assoc, tc_compat_inv φ hφ X.n (top X), Category.assoc]

lemma assembleMap_app (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) : (assembleMap φ hφ).app X = (φ X.n).app (top X) := rfl

lemma assembleMap_res (k : ℕ) (X : FinPtLT (k + 1)) :
    (assembleRes S θ k).hom.app X ≫ (φ k).app X =
      (assembleMap φ hφ).app X.obj ≫ (assembleRes S' θ' k).hom.app X := by
  change (tc S θ X.obj.n (top X.obj) _).inv ≫ _ = _ ≫ (tc S' θ' X.obj.n (top X.obj) _).inv
  exact tc_compat_inv φ hφ X.obj.n (top X.obj) (Nat.le_of_lt_succ X.property)

end StableAdams.SectionedFibrationClassification.BFGamma.Asm
