module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LabelledFamilyRelative
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.Localization.WeakZigzag
import StableAdams.CategoryTheory.Monoidal.OrderedTensor.PermutationIsoTensor
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Segal functor of the sum-diagram categories is a relative equivalence

For a symmetric monoidal category `C` and a multiplicative class `W` of maps containing the
isomorphisms and closed under tensor products of maps:

* `blkL_rho`, `fib_rho`, `fib_succ`: the preimage blocks and fibres along the inert `ρ^i`;
* **`segF : SObj C n ⥤ (Fin n → SObj C 1)`**, the Segal functor with components `push ρ^i`
  (`segF_eval`), relative for `WSD W` and the componentwise class `WPi W` (`segF_rel`);
* `segInv`, its inverse on singleton families, relative (`segInv_rel`);
* `segCounit : segInv ⋙ segF ⟶ 𝟭`, `segUnit : segF ⋙ segInv ⟶ 𝟭`, natural transformations with
  weak (isomorphism) components;
* **`segF_isCatEquiv`**: the actual localization `L(segF)` is a categorical equivalence
  (`LocalizedFunctorJHomotopy.relative_weak_zigzags`).
-/

open CategoryTheory MonoidalCategory MorphismProperty Limits

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

/-! ### Fibres along the inert projections -/

lemma rho_apply {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    (CoCart.ρ i).1 j = if j = i.succ then 1 else 0 := rfl

lemma blkL_rho {n : ℕ} (i : Fin n) : blkL (CoCart.ρ i).1 0 = [i] := by
  refine List.perm_singleton.1 (List.perm_of_nodup_nodup_toFinset_eq (nodup_blkL _ 0)
    (List.nodup_singleton i) ?_)
  ext k
  simp only [List.mem_toFinset, mem_blkL, List.mem_singleton, rho_apply]
  by_cases h : k = i
  · subst h
    simp
  · have h' : ¬ k.succ = i.succ := fun e => h (Fin.succ_inj.1 e)
    simp only [h', ↓reduceIte]
    exact ⟨fun e => absurd e.symm (Fin.succ_ne_zero _), fun e => absurd e h⟩

lemma fib_rho {k n : ℕ} (i : Fin n) (π : Fin k → Fin (n + 1)) :
    fibL (fun s => (CoCart.ρ i).1 (π s)) (0 : Fin 1).succ = fibL π i.succ := by
  unfold fibL
  refine List.filter_congr fun s _ => ?_
  change decide ((CoCart.ρ i).1 (π s) = (0 : Fin 1).succ) = decide (π s = i.succ)
  rw [rho_apply]
  by_cases h : π s = i.succ
  · simp [h]
  · simp only [h, ↓reduceIte, decide_eq_decide, iff_false]
    exact fun e => Fin.succ_ne_zero _ e.symm

lemma fib_succ {n : ℕ} (i : Fin n) : fibL (Fin.succ : Fin n → Fin (n + 1)) i.succ = [i] := blkL_id i

/-- A section over the subsingleton `Fin 1`. -/
def fin1Sec {P : Fin 1 → Sort*} (x : P 0) : ∀ j, P j := fun j => Subsingleton.elim 0 j ▸ x

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] {n : ℕ}

/-- The singleton fibre `T X [i] ≅ X i`. -/
def sgl (X : Fin n → C) (i : Fin n) : tensorFam X (fibL (Fin.succ : Fin n → Fin (n + 1)) i.succ) ≅ X i :=
  eqToIso (congrArg (tensorFam X) (fib_succ i)) ≪≫ ρ_ (X i)

/-! ### The Segal functor and its inverse -/

variable [SymmetricCategory C]

/-- **The Segal functor**, with components the pushforwards along the inert `ρ^i`. -/
def segF : SObj C n ⥤ (Fin n → SObj C 1) := Functor.pi' fun i => push (CoCart.ρ i).1 (CoCart.ρ i).2

lemma segF_eval (i : Fin n) : segF (C := C) ⋙ Pi.eval _ i = push (CoCart.ρ i).1 (CoCart.ρ i).2 := rfl

omit [SymmetricCategory C] in
/-- The singleton family of the fibres. -/
abbrev gObj (A : Fin n → SObj C 1) : SObj C n :=
  ⟨n, Fin.succ, fun i => tensorFam (A i).X (fibL (A i).π (0 : Fin 1).succ)⟩

omit [SymmetricCategory C] in
/-- **The inverse of the Segal functor**, on singleton families. -/
def segInv : (Fin n → SObj C 1) ⥤ SObj C n where
  obj := gObj
  map {A B} ψ := fun i => (sgl (gObj A).X i).hom ≫ ψ i 0 ≫ (sgl (gObj B).X i).inv
  map_id A := by
    funext i
    change (sgl (gObj A).X i).hom ≫ 𝟙 _ ≫ (sgl (gObj A).X i).inv = 𝟙 _
    simp
  map_comp {A B D} ψ χ := by
    funext i
    change (sgl (gObj A).X i).hom ≫ (ψ i 0 ≫ χ i 0) ≫ (sgl (gObj D).X i).inv =
      ((sgl (gObj A).X i).hom ≫ ψ i 0 ≫ (sgl (gObj B).X i).inv) ≫
        ((sgl (gObj B).X i).hom ≫ χ i 0 ≫ (sgl (gObj D).X i).inv)
    simp

/-- The componentwise weak maps of families of labelled families. -/
def WPi (W : MorphismProperty C) : MorphismProperty (Fin n → SObj C 1) := fun _ _ ψ => ∀ i, WSD W (ψ i)

instance WPi_isMultiplicative (W : MorphismProperty C) [W.IsMultiplicative] :
    (WPi (n := n) W).IsMultiplicative where
  id_mem _ _ := MorphismProperty.id_mem (WSD W) _
  comp_mem _ _ hφ hψ i := MorphismProperty.comp_mem (WSD W) _ _ (hφ i) (hψ i)

variable (W : MorphismProperty C) [W.IsMultiplicative] (hiso : MorphismProperty.isomorphisms C ≤ W)
  (htensor : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), W f → W g → W (f ⊗ₘ g))

include hiso htensor in
lemma segF_rel : WSD (n := n) W ≤ (WPi W).inverseImage (segF (C := C)) :=
  fun _ _ _ h i => push_rel W hiso htensor (CoCart.ρ i).1 (CoCart.ρ i).2 _ h

omit [SymmetricCategory C] in
include hiso in
lemma segInv_rel : WPi (n := n) W ≤ (WSD W).inverseImage (segInv (C := C)) := fun _ _ _ h i =>
  MorphismProperty.comp_mem W _ _ (hiso _ (Iso.isIso_hom _))
    (MorphismProperty.comp_mem W _ _ (h i 0) (hiso _ (Iso.isIso_inv _)))

/-! ### The singleton conjugation -/

lemma singleton_conj {ι ι' κ : Type*} [DecidableEq ι] [DecidableEq ι'] (X : ι → C) (Y : ι' → C)
    (B : κ → List ι) (B' : κ → List ι') (φ : ∀ j, tensorFam X (B j) ⟶ tensorFam Y (B' j)) (i : κ)
    (L : List κ) (hL : L = [i]) {l : List ι} {r : List ι'} (h₁ : (L.flatMap B).Perm l)
    (h₂ : (L.flatMap B').Perm r) (e₁ : l = B i) (e₂ : r = B' i) (hnd : l.Nodup) (hnd' : (L.flatMap B').Nodup) :
    permMap X h₁.symm ≫ blockMap X B B' φ L ≫ permMap Y h₂ =
      eqToHom (congrArg (tensorFam X) e₁) ≫ φ i ≫ eqToHom (congrArg (tensorFam Y) e₂).symm := by
  subst hL
  rw [blockMap_singleton, permMap_eqToHom X h₁.symm (e₁.trans (List.append_nil _).symm) hnd,
    permMap_eqToHom Y h₂ ((List.append_nil _).trans e₂.symm) hnd']
  simp only [Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_trans]

/-! ### The unit and counit -/

lemma cnt_alg {D : Type*} [Category D] {P Q R S T T' : D} (e₁ : P ⟶ Q) (sa : Q ≅ R) (f : R ⟶ S) (sb : T ≅ S)
    (e₂ : T ⟶ T') (e₃ : T' ⟶ T) (h : e₂ ≫ e₃ = 𝟙 T) :
    (e₁ ≫ (sa.hom ≫ f ≫ sb.inv) ≫ e₂) ≫ (e₃ ≫ sb.hom) = (e₁ ≫ sa.hom) ≫ f := by
  simp only [Category.assoc, reassoc_of% h, Iso.inv_hom_id, Category.comp_id]

lemma unit_alg {D : Type*} [Category D] {P Q R S T U : D} (a : P ⟶ Q) (e : Q ⟶ R) (f : R ⟶ S) (e' : S ⟶ T)
    (s : U ≅ T) (e'' : T ⟶ S) (h : e' ≫ e'' = 𝟙 S) :
    (a ≫ (e ≫ f ≫ e') ≫ s.inv) ≫ (s.hom ≫ e'') = (a ≫ e) ≫ f := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h, Category.comp_id]

/-- The counit component. -/
def cntC (A : Fin n → SObj C 1) (i : Fin n) :
    tensorFam (gObj A).X (fibL (fun s => (CoCart.ρ i).1 (Fin.succ s)) (0 : Fin 1).succ) ⟶
      tensorFam (A i).X (fibL (A i).π (0 : Fin 1).succ) :=
  eqToHom (congrArg (tensorFam (gObj A).X) (fib_rho i Fin.succ)) ≫ (sgl (gObj A).X i).hom

/-- **The counit** `segInv ⋙ segF ⟶ 𝟭`. -/
def segCounit : segInv ⋙ segF (C := C) (n := n) ⟶ 𝟭 _ where
  app A i := fin1Sec (P := fun j => tensorFam (gObj A).X (fibL (fun s => (CoCart.ρ i).1 (Fin.succ s)) j.succ) ⟶
    tensorFam (A i).X (fibL (A i).π j.succ)) (cntC A i)
  naturality {A B} ψ := by
    funext i
    apply SObj.hom_ext
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change (permMap (gObj A).X (perm_blk (gObj A).π (CoCart.ρ i).1 (CoCart.ρ i).2 0).symm ≫
        blockMap (gObj A).X (blks (gObj A)) (blks (gObj B)) (segInv.map ψ) (blkL (CoCart.ρ i).1 0) ≫
          permMap (gObj B).X (perm_blk (gObj B).π (CoCart.ρ i).1 (CoCart.ρ i).2 0)) ≫ cntC B i = cntC A i ≫ ψ i 0
    erw [singleton_conj (gObj A).X (gObj B).X (blks (gObj A)) (blks (gObj B)) (segInv.map ψ) i
      _ (blkL_rho i) (perm_blk (gObj A).π (CoCart.ρ i).1 (CoCart.ρ i).2 0)
      (perm_blk (gObj B).π (CoCart.ρ i).1 (CoCart.ρ i).2 0) (fib_rho i Fin.succ) (fib_rho i Fin.succ) (nodup_fibL _ _)
      (nodup_flat _ _ (nodup_blkL _ 0))]
    unfold cntC
    exact cnt_alg _ (sgl (gObj A).X i) (ψ i 0) (sgl (gObj B).X i) _ _ ((eqToHom_trans _ _).trans (eqToHom_refl _ _))

/-- The unit component. -/
def untC (A : SObj C n) (i : Fin n) :
    tensorFam (gObj ((segF (C := C)).obj A)).X (fibL (Fin.succ : Fin n → Fin (n + 1)) i.succ) ⟶
      tensorFam A.X (fibL A.π i.succ) :=
  (sgl (gObj ((segF (C := C)).obj A)).X i).hom ≫ eqToHom (congrArg (tensorFam A.X) (fib_rho i A.π))

/-- **The unit** `segF ⋙ segInv ⟶ 𝟭`. -/
def segUnit : segF (C := C) (n := n) ⋙ segInv ⟶ 𝟭 _ where
  app A := untC A
  naturality {A B} φ := by
    funext i
    change ((sgl (gObj ((segF (C := C)).obj A)).X i).hom ≫
      (permMap A.X (perm_blk A.π (CoCart.ρ i).1 (CoCart.ρ i).2 0).symm ≫
        blockMap A.X (blks A) (blks B) φ (blkL (CoCart.ρ i).1 0) ≫
          permMap B.X (perm_blk B.π (CoCart.ρ i).1 (CoCart.ρ i).2 0)) ≫
      (sgl (gObj ((segF (C := C)).obj B)).X i).inv) ≫ untC B i = untC A i ≫ φ i
    erw [singleton_conj A.X B.X (blks A) (blks B) φ i _ (blkL_rho i) (perm_blk A.π (CoCart.ρ i).1 (CoCart.ρ i).2 0)
      (perm_blk B.π (CoCart.ρ i).1 (CoCart.ρ i).2 0) (fib_rho i A.π)
      (fib_rho i B.π) (nodup_fibL _ _) (nodup_flat _ _ (nodup_blkL _ 0))]
    unfold untC
    exact unit_alg _ _ _ _ (sgl (gObj ((segF (C := C)).obj B)).X i) _ ((eqToHom_trans _ _).trans (eqToHom_refl _ _))

omit [W.IsMultiplicative] in
include hiso in
lemma segCounit_weak (A : Fin n → SObj C 1) : WPi W ((segCounit (C := C)).app A) := fun i j => by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact hiso _ (Iso.isIso_hom (eqToIso (congrArg (tensorFam (gObj A).X) (fib_rho i Fin.succ)) ≪≫ sgl (gObj A).X i))

omit [W.IsMultiplicative] in
include hiso in
lemma segUnit_weak (A : SObj C n) : WSD W ((segUnit (C := C)).app A) := fun i =>
  hiso _ (Iso.isIso_hom (sgl (gObj ((segF (C := C)).obj A)).X i ≪≫ eqToIso (congrArg (tensorFam A.X) (fib_rho i A.π))))

include hiso htensor in
/-- **The actual localization of the Segal functor is a categorical equivalence.** -/
theorem segF_isCatEquiv :
    JInv.IsCatEquivJ (LMap (segF (C := C) (n := n)) (segF_rel W hiso htensor)) :=
  (relative_weak_zigzags (segF (C := C) (n := n)) (segF_rel W hiso htensor) segInv (segInv_rel W hiso)
    (Relation.EqvGen.rel _ _ ⟨segUnit, segUnit_weak W hiso⟩)
    (Relation.EqvGen.rel _ _ ⟨segCounit, segCounit_weak W hiso⟩)).2.2.1

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
