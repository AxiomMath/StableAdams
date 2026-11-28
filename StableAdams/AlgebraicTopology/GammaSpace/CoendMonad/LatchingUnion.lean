module

public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.SegalAdjunction
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.AlgebraicTopology.SimplicialSet.OverPullbackPreservesColimits
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Latching unions of reduced `Π`-diagrams

For reduced `Π`-diagrams `X : Π ⥤ sSet_*`
(`UniverseGeneralGammaRectification.PiSegal.PiCat`, `redProp`):

* `Im X S`: the image of `X(ι_S)` for the ordered injection `ι_S : 𝐬 → 𝐩` (`iPi S`); it is the
  fixed-point subcomplex `Fix X S` of the idempotent `X(e_S)`, `e_S = r_S ι_S` (`Im_eq_Fix`);
* `Fix_inf`: `Fix S ⊓ Fix T = Fix (S ∩ T)`; the image of `ι_univ` is all of `X(p)` (`Im_univ`);
* `L X p = ⋃_j Im (univ.erase j)`; it is invariant under `Σ_p` (`L_perm`), and a levelwise weak
  map of reduced `Π`-diagrams induces a weak map on `L_p` (`L_weak`), by gluing along the finite
  unions (`union_weak`, mono gluing `SimplicialModelFunctionComplex`).

Universe-general version of `StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch`.
-/

open CategoryTheory Opposite Simplicial Limits

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiLatch

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma

/-! ### The maps `e_S`, `ι_S`, `r_S`, permutations -/

section Maps

variable {p : ℕ}

/-- `e_S`: keep the coordinates in `S`. -/
def eFun (S : Finset (Fin p)) : Fin (p + 1) → Fin (p + 1) :=
  Fin.cases 0 fun i => if i ∈ S then i.succ else 0

@[simp] lemma eFun_zero (S : Finset (Fin p)) : eFun S 0 = 0 := rfl
@[simp] lemma eFun_succ (S : Finset (Fin p)) (i : Fin p) :
    eFun S i.succ = if i ∈ S then i.succ else 0 := rfl

/-- `e_S` in `ℱ`. -/
def eHom (S : Finset (Fin p)) : FinPt.of p ⟶ FinPt.of p := ⟨eFun S, rfl⟩

lemma isPi_of_injOn {m q : ℕ} (α : FinPt.of m ⟶ FinPt.of q)
    (h : ∀ i j : Fin m, α.toFun i.succ = α.toFun j.succ → α.toFun i.succ ≠ 0 → i = j) :
    IsPi α := by
  rw [isPi_iff_injOn]
  intro x y hxy hx
  induction x using Fin.cases with
  | zero => exact absurd α.map_zero hx
  | succ i =>
    induction y using Fin.cases with
    | zero => exact absurd (hxy.trans α.map_zero) hx
    | succ j => rw [h i j hxy hx]

lemma eHom_isPi (S : Finset (Fin p)) : IsPi (eHom S) := by
  refine isPi_of_injOn _ fun i j hij hi => ?_
  change eFun S i.succ = eFun S j.succ at hij
  change eFun S i.succ ≠ 0 at hi
  simp only [eFun_succ] at hij hi
  split_ifs at hij hi with h1 h2
  · exact Fin.succ_injective _ hij
  · exact absurd hij (Fin.succ_ne_zero i)
  · exact absurd rfl hi
  · exact absurd rfl hi

/-- `e_S` in `Π`. -/
def ePi (S : Finset (Fin p)) : P p ⟶ P p := ⟨eHom S, eHom_isPi S⟩

lemma ePi_comp (S T : Finset (Fin p)) : ePi S ≫ ePi T = ePi (S ∩ T) := by
  refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
  induction x using Fin.cases with
  | zero => rfl
  | succ i =>
    change eFun T (eFun S i.succ) = eFun (S ∩ T) i.succ
    simp only [eFun_succ, Finset.mem_inter]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

lemma ePi_univ : ePi (Finset.univ : Finset (Fin p)) = 𝟙 (P p) := by
  refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
  induction x using Fin.cases with
  | zero => rfl
  | succ i => change eFun _ i.succ = i.succ; simp

/-- The ordered injection `ι_S : 𝐬 → 𝐩` onto `S`. -/
def iFun (S : Finset (Fin p)) : Fin (S.card + 1) → Fin (p + 1) :=
  Fin.cases 0 fun k => (S.orderEmbOfFin rfl k).succ

/-- The pointed projection `r_S : 𝐩 → 𝐬`. -/
noncomputable def rFun (S : Finset (Fin p)) : Fin (p + 1) → Fin (S.card + 1) :=
  Fin.cases 0 fun i => if h : i ∈ S then ((S.orderIsoOfFin rfl).symm ⟨i, h⟩).succ else 0

lemma orderIsoOfFin_symm_emb (S : Finset (Fin p)) (k : Fin S.card) :
    (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl k, S.orderEmbOfFin_mem rfl k⟩ = k := by
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext (Finset.coe_orderIsoOfFin_apply S rfl k).symm

lemma emb_orderIsoOfFin_symm (S : Finset (Fin p)) (i : Fin p) (h : i ∈ S) :
    S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, h⟩) = i := by
  rw [← Finset.coe_orderIsoOfFin_apply S rfl, OrderIso.apply_symm_apply]

/-- `ι_S` in `Π`. -/
def iPi (S : Finset (Fin p)) : P S.card ⟶ P p :=
  ⟨⟨iFun S, rfl⟩, isPi_of_injOn _ fun i j hij _ => (S.orderEmbOfFin rfl).injective
    (Fin.succ_injective _ hij)⟩

/-- `r_S` in `Π`. -/
noncomputable def rPi (S : Finset (Fin p)) : P p ⟶ P S.card :=
  ⟨⟨rFun S, rfl⟩, isPi_of_injOn _ fun i j hij hi => by
    change rFun S i.succ = rFun S j.succ at hij
    change rFun S i.succ ≠ 0 at hi
    simp only [rFun, Fin.cases_succ] at hij hi
    split_ifs at hij hi with h1 h2
    · have := congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective (Fin.succ_injective _ hij))
      exact this
    · exact absurd hij (Fin.succ_ne_zero _)
    · exact absurd rfl hi
    · exact absurd rfl hi⟩

lemma iPi_rPi (S : Finset (Fin p)) : iPi S ≫ rPi S = 𝟙 _ := by
  refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
  induction x using Fin.cases with
  | zero => rfl
  | succ k =>
    change rFun S (iFun S k.succ) = k.succ
    simp only [iFun, rFun, Fin.cases_succ, dite_eq_left (S.orderEmbOfFin_mem rfl k),
      orderIsoOfFin_symm_emb]

lemma rPi_iPi (S : Finset (Fin p)) : rPi S ≫ iPi S = ePi S := by
  refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
  induction x using Fin.cases with
  | zero => rfl
  | succ i =>
    change iFun S (rFun S i.succ) = eFun S i.succ
    by_cases h : i ∈ S
    · simp only [rFun, Fin.cases_succ, dite_eq_left h, iFun, eFun_succ, ite_eq_left h,
        emb_orderIsoOfFin_symm]
    · simp only [rFun, Fin.cases_succ, dite_eq_right h, eFun_succ, ite_eq_right h]
      rfl

/-- The permutation `σ` of the nonzero coordinates. -/
def permFun (σ : Equiv.Perm (Fin p)) : Fin (p + 1) → Fin (p + 1) :=
  Fin.cases 0 fun i => (σ i).succ

/-- `σ` in `Π`. -/
def permPi (σ : Equiv.Perm (Fin p)) : P p ⟶ P p :=
  ⟨⟨permFun σ, rfl⟩, isPi_of_injOn _ fun i j hij _ => σ.injective (Fin.succ_injective _ hij)⟩

lemma ePi_permPi (σ : Equiv.Perm (Fin p)) (S : Finset (Fin p)) :
    ePi S ≫ permPi σ = permPi σ ≫ ePi (S.map σ.toEmbedding) := by
  refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
  induction x using Fin.cases with
  | zero => rfl
  | succ i =>
    change permFun σ (eFun S i.succ) = eFun (S.map σ.toEmbedding) (permFun σ i.succ)
    simp only [permFun, Fin.cases_succ, eFun_succ, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    split_ifs <;> rfl

lemma erase_map (σ : Equiv.Perm (Fin p)) (j : Fin p) :
    (Finset.univ.erase j).map σ.toEmbedding = Finset.univ.erase (σ j) := by
  ext x
  simp only [Finset.mem_map_equiv, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
  constructor
  · intro h hx; exact h (by rw [hx, Equiv.symm_apply_apply])
  · intro h hx; exact h (by rw [← hx, Equiv.apply_symm_apply])

end Maps

/-! ### Images, fixed points and their intersections -/

section Sub

variable (X : PiCat ⥤ PtSSet.{u}) {p : ℕ}

/-- `X(𝐩)` as a simplicial set. -/
abbrev Xp (p : ℕ) : SSet.{u} := PtSSet.toSSet.obj (X.obj (P p))

/-- `X(α)` as a map of simplicial sets. -/
abbrev Xm {m q : ℕ} (α : P m ⟶ P q) : Xp X m ⟶ Xp X q := PtSSet.toSSet.map (X.map α)

lemma Xm_comp {m q r : ℕ} (α : P m ⟶ P q) (β : P q ⟶ P r) : Xm X (α ≫ β) = Xm X α ≫ Xm X β := by
  simp only [Xm, CategoryTheory.Functor.map_comp]

lemma Xm_comp_apply {m q r : ℕ} (α : P m ⟶ P q) (β : P q ⟶ P r) {k : SimplexCategoryᵒᵖ}
    (x : (Xp X m).obj k) : (Xm X (α ≫ β)).app k x = (Xm X β).app k ((Xm X α).app k x) := by
  rw [Xm_comp]; rfl

/-- The image of the ordered injection `ι_S`. -/
def Im (S : Finset (Fin p)) : (Xp X p).Subcomplex := SSet.Subcomplex.range (Xm X (iPi S))

/-- The fixed points of the idempotent `X(e_S)` (as its range). -/
def Fix (S : Finset (Fin p)) : (Xp X p).Subcomplex := SSet.Subcomplex.range (Xm X (ePi S))

lemma mem_Fix_iff (S : Finset (Fin p)) {k : SimplexCategoryᵒᵖ} (x : (Xp X p).obj k) :
    x ∈ (Fix X S).obj k ↔ (Xm X (ePi S)).app k x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← Xm_comp_apply, ePi_comp, Finset.inter_self]
  · intro h; exact ⟨x, h⟩

lemma Im_eq_Fix (S : Finset (Fin p)) : Im X S = Fix X S := by
  ext k x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(Xm X (iPi S)).app k y, ?_⟩
    rw [← Xm_comp_apply, ← rPi_iPi, ← Category.assoc, iPi_rPi, Category.id_comp]
  · rintro ⟨y, rfl⟩
    exact ⟨(Xm X (rPi S)).app k y, by rw [← Xm_comp_apply, rPi_iPi]⟩

lemma Fix_inf (S T : Finset (Fin p)) : Fix X S ⊓ Fix X T = Fix X (S ∩ T) := by
  ext k x
  simp only [Subfunctor.min_obj, Set.mem_inter_iff, mem_Fix_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← ePi_comp, Xm_comp_apply, h1, h2]
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h, ← Xm_comp_apply, ePi_comp,
        show S ∩ T ∩ S = S ∩ T by ext; simp only [Finset.mem_inter]; tauto]
    · rw [← h, ← Xm_comp_apply, ePi_comp, Finset.inter_assoc, Finset.inter_self]

/-- The empty intersection: the image of `ι_univ` is all of `X(𝐩)`. -/
theorem Im_univ : Im X (Finset.univ : Finset (Fin p)) = ⊤ := by
  rw [Im_eq_Fix, Fix, ePi_univ, Xm, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact SSet.Subcomplex.range_eq_top _

/-- **The latching union** `L_p X = ⋃_j Im(ι_{𝐩 ∖ j})`. -/
def L (p : ℕ) : (Xp X p).Subcomplex := ⨆ j : Fin p, Im X (Finset.univ.erase j)

/-- The latching inclusion is a monomorphism. -/
instance (p : ℕ) : Mono (L X p).ι := inferInstance

/-- **`L_p X` is invariant under `Σ_p`.** -/
theorem L_perm (σ : Equiv.Perm (Fin p)) : L X p ≤ (L X p).preimage (Xm X (permPi σ)) := by
  refine iSup_le fun j => ?_
  rw [Im_eq_Fix]
  rintro k x ⟨y, rfl⟩
  change (Xm X (permPi σ)).app k ((Xm X (ePi _)).app k y) ∈ (L X p).obj k
  rw [← Xm_comp_apply, ePi_permPi, Xm_comp_apply, erase_map]
  have : Fix X (Finset.univ.erase (σ j)) ≤ L X p := by
    rw [← Im_eq_Fix]; exact le_iSup (fun j => Im X (Finset.univ.erase j)) (σ j)
  exact this k ⟨_, rfl⟩

end Sub

/-! ### Gluing finite unions of subcomplexes -/

section Union

variable {A A' : SSet.{u}} (g : A ⟶ A')

/-- The restriction of `g` to subcomplexes `Q ⟶ Q'`. -/
def res (Q : A.Subcomplex) (Q' : A'.Subcomplex) (h : Q ≤ Q'.preimage g) :
    (Q : SSet.{u}) ⟶ (Q' : SSet.{u}) :=
  SSet.Subcomplex.lift (Q.ι ≫ g) (by rintro k _ ⟨x, rfl⟩; exact h k x.2)

@[reassoc]
lemma res_ι (Q : A.Subcomplex) (Q' : A'.Subcomplex) (h : Q ≤ Q'.preimage g) :
    res g Q Q' h ≫ Q'.ι = Q.ι ≫ g := rfl

lemma res_congr {Q₁ Q₂ : A.Subcomplex} {Q₁' Q₂' : A'.Subcomplex} (e : Q₁ = Q₂) (e' : Q₁' = Q₂')
    (h₁ : Q₁ ≤ Q₁'.preimage g) (h₂ : Q₂ ≤ Q₂'.preimage g)
    (hw : SSetW.IsWeakEquivalence (res g Q₁ Q₁' h₁)) : SSetW.IsWeakEquivalence (res g Q₂ Q₂' h₂) := by
  subst e e'; exact hw

lemma res_homOfLE {Q R : A.Subcomplex} {Q' R' : A'.Subcomplex} (hQ : Q ≤ R) (hQ' : Q' ≤ R')
    (h : Q ≤ Q'.preimage g) (h' : R ≤ R'.preimage g) :
    SSet.Subcomplex.homOfLE hQ ≫ res g R R' h' = res g Q Q' h ≫ SSet.Subcomplex.homOfLE hQ' := by
  rw [← cancel_mono R'.ι]
  simp only [Category.assoc, res_ι, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.homOfLE_ι_assoc]

lemma res_bot (h : (⊥ : A.Subcomplex) ≤ (⊥ : A'.Subcomplex).preimage g) :
    SSetW.IsWeakEquivalence (res g ⊥ ⊥ h) := by
  have : IsIso (res g ⊥ ⊥ h) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun k => (isIso_iff_bijective _).2
      ⟨fun x => x.2.elim, fun y => y.2.elim⟩
  exact SSetW.isWeakEquivalence_of_isIso _

lemma sub_inf_sup_left {Y : SSet.{u}} (a b c : Y.Subcomplex) : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  ext m x
  simp only [Subfunctor.max_obj, Subfunctor.min_obj, Set.mem_union, Set.mem_inter_iff]
  tauto

lemma inf_sup_image {ι : Type*} [DecidableEq ι] {Y : SSet.{u}} (F : ι → Y.Subcomplex)
    (meet : ι → ι → ι) (hF : ∀ i j, F i ⊓ F j = F (meet i j)) (T : ι) (𝒮 : Finset ι) :
    F T ⊓ 𝒮.sup F = (𝒮.image (meet T)).sup F := by
  induction 𝒮 using Finset.induction_on with
  | empty => simp
  | insert U 𝒮 _ ih =>
    rw [Finset.sup_insert, sub_inf_sup_left, ih, hF, Finset.image_insert, Finset.sup_insert]

lemma sup_le_preimage {ι : Type*} (F : ι → A.Subcomplex) (F' : ι → A'.Subcomplex)
    (hmap : ∀ i, F i ≤ (F' i).preimage g) (𝒮 : Finset ι) :
    𝒮.sup F ≤ (𝒮.sup F').preimage g :=
  Finset.sup_le fun i hi => (hmap i).trans
    (SSet.Subcomplex.preimage_monotone g (Finset.le_sup (f := F') hi))

/-- **Finite unions of a meet-closed family of weak restrictions are weak.** -/
theorem union_weak {ι : Type*} [DecidableEq ι] (F : ι → A.Subcomplex) (F' : ι → A'.Subcomplex)
    (meet : ι → ι → ι) (hF : ∀ i j, F i ⊓ F j = F (meet i j))
    (hF' : ∀ i j, F' i ⊓ F' j = F' (meet i j)) (hmap : ∀ i, F i ≤ (F' i).preimage g)
    (hw : ∀ i, SSetW.IsWeakEquivalence (res g (F i) (F' i) (hmap i))) :
    ∀ (N : ℕ) (𝒮 : Finset ι), 𝒮.card ≤ N →
      SSetW.IsWeakEquivalence (res g (𝒮.sup F) (𝒮.sup F') (sup_le_preimage g F F' hmap 𝒮)) := by
  intro N
  induction N with
  | zero =>
    intro 𝒮 h𝒮
    obtain rfl : 𝒮 = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 h𝒮)
    exact res_bot g _
  | succ N ih =>
    intro 𝒮 h𝒮
    induction 𝒮 using Finset.induction_on with
    | empty => exact res_bot g _
    | insert T 𝒮' hT _ =>
      have hc' : 𝒮'.card ≤ N := by rw [Finset.card_insert_of_notMem hT] at h𝒮; omega
      set V := 𝒮'.sup F
      set V' := 𝒮'.sup F'
      have hV : V ≤ V'.preimage g := sup_le_preimage g F F' hmap 𝒮'
      have hTV : F T ⊓ V ≤ (F' T ⊓ V').preimage g := le_inf
        (inf_le_left.trans (hmap T)) (inf_le_right.trans hV)
      have hU : F T ⊔ V ≤ (F' T ⊔ V').preimage g :=
        sup_le ((hmap T).trans (SSet.Subcomplex.preimage_monotone g le_sup_left))
          (hV.trans (SSet.Subcomplex.preimage_monotone g le_sup_right))
      have wI : SSetW.IsWeakEquivalence (res g _ _ hTV) :=
        res_congr g (inf_sup_image F meet hF T 𝒮').symm (inf_sup_image F' meet hF' T 𝒮').symm _ _
          (ih _ ((Finset.card_image_le).trans hc'))
      have wV : SSetW.IsWeakEquivalence (res g V V' hV) := ih 𝒮' hc'
      have wU : SSetW.IsWeakEquivalence (res g _ _ hU) :=
        SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout (ProperModelDerivedPullback.subcomplex_union_isPushout (F T) V)
          (ProperModelDerivedPullback.subcomplex_union_isPushout (F' T) V') (res g _ _ hTV) (res g _ _ (hmap T))
          (res g V V' hV) (res g _ _ hU) (res_homOfLE g _ _ _ _) (res_homOfLE g _ _ _ _)
          (res_homOfLE g _ _ _ _) (res_homOfLE g _ _ _ _) wI (hw T) wV
      exact res_congr g Finset.sup_insert.symm Finset.sup_insert.symm _ _ wU

end Union

/-! ### Weak invariance of `L_p` -/

section Weak

variable {X Y : PiCat ⥤ PtSSet.{u}} (f : X ⟶ Y) {p : ℕ}

/-- `f(𝐩)` as a map of simplicial sets. -/
abbrev fp (p : ℕ) : Xp X p ⟶ Xp Y p := PtSSet.toSSet.map (f.app (P p))

lemma fp_nat {m q : ℕ} (α : P m ⟶ P q) : Xm X α ≫ fp f q = fp f m ≫ Xm Y α := by
  simp only [Xm, fp, ← CategoryTheory.Functor.map_comp, f.naturality]

lemma Fix_le_preimage (S : Finset (Fin p)) : Fix X S ≤ (Fix Y S).preimage (fp f p) := by
  rintro k _ ⟨z, rfl⟩
  refine ⟨(fp f p).app k z, ?_⟩
  change (fp f p ≫ Xm Y (ePi S)).app k z = (Xm X (ePi S) ≫ fp f p).app k z
  rw [fp_nat]

attribute [local instance] KanQuillen.modelCategory in
lemma Fix_weak (hf : SSetW.IsWeakEquivalence (fp f p)) (S : Finset (Fin p)) :
    SSetW.IsWeakEquivalence (res (fp f p) (Fix X S) (Fix Y S) (Fix_le_preimage f S)) := by
  let rX : Xp X p ⟶ (Fix X S : SSet) := SSet.Subcomplex.lift (Xm X (ePi S)) le_rfl
  let rY : Xp Y p ⟶ (Fix Y S : SSet) := SSet.Subcomplex.lift (Xm Y (ePi S)) le_rfl
  have hr : rX ≫ res (fp f p) (Fix X S) (Fix Y S) (Fix_le_preimage f S) = fp f p ≫ rY := by
    rw [← cancel_mono (Fix Y S).ι]
    simp only [Category.assoc, res_ι, rX, rY]
    exact fp_nat f (ePi S)
  have hi : (Fix X S).ι ≫ rX = 𝟙 _ := by
    ext k x
    exact Subtype.ext ((mem_Fix_iff X S x.1).1 x.2)
  have hi' : (Fix Y S).ι ≫ rY = 𝟙 _ := by
    ext k x
    exact Subtype.ext ((mem_Fix_iff Y S x.1).1 x.2)
  let R : RetractArrow (res (fp f p) (Fix X S) (Fix Y S) (Fix_le_preimage f S)) (fp f p) :=
    { i := Arrow.homMk (Fix X S).ι (Fix Y S).ι (res_ι (fp f p) (Fix X S) (Fix Y S) (Fix_le_preimage f S)).symm
      r := Arrow.homMk rX rY hr
      retract := Arrow.hom_ext _ _ hi hi' }
  exact (HomotopicalAlgebra.weakEquivalences SSet.{u}).of_retract R hf

lemma L_eq_sup (Z : PiCat ⥤ PtSSet.{u}) (p : ℕ) :
    L Z p = ((Finset.univ : Finset (Fin p)).image fun j => Finset.univ.erase j).sup (Fix Z) := by
  rw [L, Finset.sup_image, ← Finset.sup_univ_eq_iSup]
  congr 1
  funext j
  exact Im_eq_Fix Z _

lemma L_le_preimage (p : ℕ) : L X p ≤ (L Y p).preimage (fp f p) := by
  rw [L_eq_sup, L_eq_sup]
  exact sup_le_preimage _ _ _ (Fix_le_preimage f) _

/-- The induced map `L_p X ⟶ L_p Y`. -/
def Lmap (p : ℕ) : (L X p : SSet.{u}) ⟶ (L Y p : SSet.{u}) := res (fp f p) _ _ (L_le_preimage f p)

/-- **A levelwise weak map of reduced `Π`-diagrams induces a weak map on `L_p`.** -/
theorem L_weak (hf : ∀ n, SSetW.IsWeakEquivalence (fp f n)) (p : ℕ) :
    SSetW.IsWeakEquivalence (Lmap f p) := by
  have h := union_weak (fp f p) (Fix X) (Fix Y) (· ∩ ·) (Fix_inf X) (Fix_inf Y)
    (Fix_le_preimage f) (Fix_weak f (hf p)) _
    ((Finset.univ : Finset (Fin p)).image fun j => Finset.univ.erase j) le_rfl
  exact res_congr _ (L_eq_sup X p).symm (L_eq_sup Y p).symm _ _ h

end Weak

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiLatch
