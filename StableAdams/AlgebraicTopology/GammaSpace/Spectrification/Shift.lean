module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import StableAdams.AlgebraicTopology.GammaSpace.Special
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Shifted Γ-spaces `A_S = A(S ∧ -)`

For a Γ-space `A` and a finite pointed set `S`, the shifted Γ-space `A_S := A(S ∧ -)`
(`shift A S`, the composite of `T ↦ S ∧ T` with `A`).

* `smashLeftFunctor_eq`: `S ∧ - ` is `(FinPt.smash).obj (S, -)`.
* `shift_isSpecial`: `A_S` is special when `A` is (the Segal map of `A_S` at `𝐧`, followed by
  the `n`-th power of the Segal map of `A` at `S ∧ 𝟏`, is the Segal map of `A` at `S ∧ 𝐧`
  up to a reindexing isomorphism).
* `shift_isGrouplike`: `A_S` is grouplike when `A` is (inverses are produced coordinatewise
  through the Segal bijections `π₀ A(S ∧ 𝐧) ≃ π₀ A(𝟏)^{|S| n}`).
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

/-! ### The functor `S ∧ -` -/

/-- The functor `T ↦ S ∧ T` on finite pointed sets. -/
@[simps]
def smashLeftFunctor (S : FinPt) : FinPt ⥤ FinPt where
  obj T := FinPt.smashObj S T
  map f := FinPt.smashHom (𝟙 S) f
  map_id T := FinPt.smash_hom_ext fun i j => by simp
  map_comp f g := FinPt.smash_hom_ext fun i j => by simp

/-- `S ∧ -` is the partial evaluation `(FinPt.smash).obj (S, -)` of the smash bifunctor. -/
lemma smashLeftFunctor_eq (S : FinPt) :
    smashLeftFunctor S = Functor.prod' ((Functor.const FinPt).obj S) (𝟭 FinPt) ⋙ FinPt.smash :=
  rfl

/-- The shifted Γ-space `A_S = A(S ∧ -)`. -/
def shift (A : GammaSpace.{u}) (S : FinPt) : GammaSpace.{u} :=
  ⟨smashLeftFunctor S ⋙ A.obj, fun K => A.property K⟩

lemma shift_act (A : GammaSpace.{u}) (S : FinPt) {X Y : FinPt} (f : X ⟶ Y)
    (K : SimplexCategoryᵒᵖ) (x : ((shift A S).obj.obj X).obj K) :
    (shift A S).act f K x = A.act (FinPt.smashHom (𝟙 S) f) K x := rfl

/-! ### Index bookkeeping -/

/-- The reindexing `Fin n × Fin (|S|·1) ≃ Fin (|S|·n)`, `(i, (a, 0)) ↦ (a, i)`. -/
def eIdx (m n : ℕ) : Fin n × Fin (m * 1) ≃ Fin (m * n) :=
  ((Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv.symm.trans (Equiv.prodUnique _ _))).trans
    (Equiv.prodComm _ _)).trans finProdFinEquiv

@[simp] lemma eIdx_apply (m n : ℕ) (i : Fin n) (a : Fin m) (z : Fin 1) :
    eIdx m n (i, finProdFinEquiv (a, z)) = finProdFinEquiv (a, i) := by
  simp [eIdx]

lemma proj_apply {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    (FinPt.proj n i).toFun j = if j = i.succ then 1 else 0 := rfl

lemma fold_apply (n : ℕ) (j : Fin (n + 1)) :
    (FinPt.fold n).toFun j = if j = 0 then 0 else 1 := rfl

lemma fin_one_eq_zero (z : Fin 1) : z = 0 := Subsingleton.elim _ _

@[simp] lemma zero_eq_succ_iff' {n : ℕ} (j : Fin n) : ((0 : Fin (n + 1)) = j.succ) ↔ False :=
  iff_false_intro (Fin.succ_ne_zero j).symm

/-- `(S ∧ pᵢ) ≫ p_{(a,0)} = p_{(a,i)}`. -/
lemma smash_proj_proj (S : FinPt) (n : ℕ) (i : Fin n) (k : Fin (S.n * 1)) :
    FinPt.smashHom (𝟙 S) (FinPt.proj n i) ≫ FinPt.proj (S.n * 1) k =
      FinPt.proj (S.n * n) (eIdx S.n n (i, k)) := by
  obtain ⟨⟨a, z⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain rfl := fin_one_eq_zero z
  refine FinPt.smash_hom_ext fun s t => ?_
  rw [FinPt.comp_toFun, Function.comp_apply, FinPt.smashHom_smashPair, eIdx_apply]
  change (FinPt.proj (S.n * 1) _).toFun (FinPt.smashPair (m := S.n) (n := 1) s _) =
    (FinPt.proj (S.n * n) _).toFun (FinPt.smashPair (m := S.n) (n := n) s t)
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
  · simp [proj_apply]
  rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩
  · simp [proj_apply]
  rw [proj_apply i t.succ, proj_apply, proj_apply]
  by_cases ht : t = i
  · subst ht
    rw [ite_eq_left rfl, show (1 : Fin (1 + 1)) = (0 : Fin 1).succ from rfl,
      FinPt.smashPair_succ_succ, FinPt.smashPair_succ_succ]
    simp only [Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  · have h1 : ¬ t.succ = i.succ := fun h => ht (Fin.succ_injective _ h)
    have h2 : ¬ (finProdFinEquiv (s, t)).succ = (finProdFinEquiv (a, i)).succ := by
      rw [Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      exact fun h => ht h.2
    rw [ite_eq_right h1, FinPt.smashPair_zero_right, FinPt.smashPair_succ_succ,
      ite_eq_right (Fin.succ_ne_zero _).symm, ite_eq_right h2]

/-! ### Specialness -/

/-- The reindexing `Xᵐⁿ → (Xᵐ)ⁿ` along `eIdx`. -/
def reidx (X : SSet.{u}) (m n : ℕ) : SSetPow X (m * n) ⟶ SSetPow (SSetPow X (m * 1)) n where
  app _ := TypeCat.ofHom fun x i k => x (eIdx m n (i, k))
  naturality _ _ _ := rfl

instance isIso_reidx (X : SSet.{u}) (m n : ℕ) : IsIso (reidx X m n) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun x y h => funext fun j => ?_, fun y => ⟨fun j => y ((eIdx m n).symm j).1
    ((eIdx m n).symm j).2, ?_⟩⟩
  · obtain ⟨⟨i, k⟩, rfl⟩ := (eIdx m n).surjective j
    exact congrFun (congrFun h i) k
  · funext i k
    change y ((eIdx m n).symm (eIdx m n (i, k))).1 ((eIdx m n).symm (eIdx m n (i, k))).2 = y i k
    rw [Equiv.symm_apply_apply]

lemma shift_segal_comp (A : GammaSpace.{u}) (S : FinPt) (n : ℕ) :
    (shift A S).segalMap n ≫ powMap (A.segalMap (S.n * 1)) n =
      A.segalMap (S.n * n) ≫ reidx _ S.n n := by
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro x
  funext i k
  change A.act (FinPt.proj (S.n * 1) k) K (A.act (FinPt.smashHom (𝟙 S) (FinPt.proj n i)) K x) =
    A.act (FinPt.proj (S.n * n) (eIdx S.n n (i, k))) K x
  exact (A.act_comp _ _ K x).symm.trans (congrArg (fun f => A.act f K x) (smash_proj_proj S n i k))

/-- **The shifted Γ-space of a special Γ-space is special.** -/
theorem shift_isSpecial (A : GammaSpace.{u}) (hA : A.IsSpecial) (S : FinPt) :
    (shift A S).IsSpecial := by
  intro n
  have h : SSetW.IsWeakEquivalence ((shift A S).segalMap n ≫ powMap (A.segalMap (S.n * 1)) n) := by
    rw [shift_segal_comp]
    exact (hA _).comp (SSetW.isWeakEquivalence_of_isIso _)
  exact SSetW.IsWeakEquivalence.of_comp_left (isWeakEquivalence_powMap (hA _) n) h

/-! ### Segal coordinates on components -/

section Coord

variable (A : GammaSpace.{u}) (hA : A.IsSpecial)

/-- The Segal coordinates `π₀ A(𝐍) ≃ (Fin N → π₀ A(𝟏))`, `c ↦ (π₀ A(pᵢ) c)ᵢ`. -/
def coordπ₀ (N : ℕ) :
    (PtSSet.toSSet.obj (A.obj.obj (FinPt.of N))).π₀ ≃
      (Fin N → (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))).π₀) :=
  (Equiv.ofBijective _ (SSetW.IsWeakEquivalence.bijective_mapπ₀ (hA N))).trans
    (piZeroPowEquiv _ N)

lemma coordπ₀_mk (N : ℕ) (x : (PtSSet.toSSet.obj (A.obj.obj (FinPt.of N))) _⦋0⦌) (i : Fin N) :
    coordπ₀ A hA N (SSet.π₀.mk x) i = SSet.π₀.mk (A.act (FinPt.proj N i) _ x) := rfl

end Coord

/-! ### Grouplikeness -/

/-- Grouplikeness from right inverses on simplicial components. -/
lemma isGrouplike_of_pi0 (A : SpecialGamma.{u})
    (h : ∀ c : (lev A 1).π₀, ∃ d, c * d = 1) : IsGrouplike A := by
  refine (isGrouplike_iff A).2 fun a => ?_
  obtain ⟨d, hd⟩ := h (piZeroEquiv A a)
  refine ⟨(piZeroEquiv A).symm d, (piZeroEquiv A).injective ?_⟩
  rw [piZeroEquiv_mul, Equiv.apply_symm_apply, hd]
  exact ((piZeroEquiv A).apply_symm_apply 1).symm

/-- Right inverses on simplicial components from grouplikeness. -/
lemma exists_inv_of_isGrouplike (A : SpecialGamma.{u}) (hg : IsGrouplike A)
    (c : (lev A 1).π₀) : ∃ d, c * d = 1 := by
  obtain ⟨b, hb⟩ := (isGrouplike_iff A).1 hg ((piZeroEquiv A).symm c)
  refine ⟨piZeroEquiv A b, ?_⟩
  have h := congrArg (piZeroEquiv A) hb
  rw [piZeroEquiv_mul, Equiv.apply_symm_apply] at h
  exact h.trans ((piZeroEquiv A).apply_symm_apply 1)

/-- The map `S ∧ 𝟐 → 𝟐` collapsing everything off `{a} × 𝟐`. -/
def rIdx (S : FinPt) (k : Fin (S.n * 1)) : FinPt.of (S.n * 2) ⟶ FinPt.of 2 :=
  ⟨fun x => if x = (eIdx S.n 2 (0, k)).succ then 1 else
    if x = (eIdx S.n 2 (1, k)).succ then 2 else 0, by
      rw [ite_eq_right (Fin.succ_ne_zero _).symm, ite_eq_right (Fin.succ_ne_zero _).symm]⟩

lemma eIdx_ne (S : FinPt) (k : Fin (S.n * 1)) : eIdx S.n 2 (0, k) ≠ eIdx S.n 2 (1, k) := by
  intro h
  have := congrArg Prod.fst ((eIdx S.n 2).injective h)
  simp at this

lemma rIdx_proj (S : FinPt) (k : Fin (S.n * 1)) (i : Fin 2) :
    rIdx S k ≫ FinPt.proj 2 i = FinPt.proj (S.n * 2) (eIdx S.n 2 (i, k)) := by
  have hne := eIdx_ne S k
  refine FinPt.hom_ext fun x => ?_
  rw [FinPt.comp_toFun, Function.comp_apply, proj_apply, proj_apply]
  change (if (if x = (eIdx S.n 2 (0, k)).succ then 1 else
    if x = (eIdx S.n 2 (1, k)).succ then 2 else (0 : Fin 3)) = i.succ then 1 else 0) = _
  fin_cases i
  · by_cases h0 : x = (eIdx S.n 2 (0, k)).succ
    · simp [h0]
    · by_cases h1 : x = (eIdx S.n 2 (1, k)).succ
      · simp [h1]
      · simp [h0, h1]
  · by_cases h0 : x = (eIdx S.n 2 (0, k)).succ
    · simp [h0, hne, Fin.succ_inj]
    · by_cases h1 : x = (eIdx S.n 2 (1, k)).succ
      · simp [h1]
      · simp [h0, h1]

lemma smash_fold_proj (S : FinPt) (k : Fin (S.n * 1)) :
    FinPt.smashHom (𝟙 S) (FinPt.fold 2) ≫ FinPt.proj (S.n * 1) k = rIdx S k ≫ FinPt.fold 2 := by
  obtain ⟨⟨a, z⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain rfl := fin_one_eq_zero z
  refine FinPt.smash_hom_ext fun s t => ?_
  rw [FinPt.comp_toFun, Function.comp_apply, FinPt.smashHom_smashPair, FinPt.comp_toFun,
    Function.comp_apply]
  change (FinPt.proj (S.n * 1) _).toFun (FinPt.smashPair (m := S.n) (n := 1) s _) =
    (FinPt.fold 2).toFun ((rIdx S _).toFun (FinPt.smashPair (m := S.n) (n := 2) s t))
  simp only [rIdx, eIdx_apply, fold_apply, proj_apply]
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
  · simp
  rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩
  · simp
  rw [ite_eq_right (Fin.succ_ne_zero t), show (1 : Fin (1 + 1)) = (0 : Fin 1).succ from rfl,
    FinPt.smashPair_succ_succ, FinPt.smashPair_succ_succ]
  simp only [Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  by_cases hs : s = a
  · subst hs
    fin_cases t <;> simp
  · simp [hs]

/-- **The shifted Γ-space of a special grouplike Γ-space is grouplike.** -/
theorem shift_isGrouplike_gen (A : SpecialGamma.{u}) (hg : IsGrouplike A) (S : FinPt) :
    IsGrouplike (⟨shift A.obj S, shift_isSpecial A.obj A.property S⟩ : SpecialGamma.{u}) := by
  set T : SpecialGamma.{u} := ⟨shift A.obj S, shift_isSpecial A.obj A.property S⟩
  refine isGrouplike_of_pi0 T fun c => ?_
  -- Segal coordinates of `c ∈ π₀ A(S ∧ 𝟏)` and their inverses
  let γ : Fin (S.n * 1) → (lev A 1).π₀ := coordπ₀ A.obj A.property (S.n * 1) c
  have hδ := fun k => exists_inv_of_isGrouplike A hg (γ k)
  let δ : Fin (S.n * 1) → (lev A 1).π₀ := fun k => (hδ k).choose
  have hγδ : ∀ k, γ k * δ k = 1 := fun k => (hδ k).choose_spec
  -- a vertex of `A(S ∧ 𝟐)` with coordinates `(γ, δ)`
  let v : Fin (S.n * 2) → (lev A 1).π₀ := fun j =>
    if ((eIdx S.n 2).symm j).1 = 0 then γ ((eIdx S.n 2).symm j).2 else δ ((eIdx S.n 2).symm j).2
  obtain ⟨cx, hcx⟩ := (coordπ₀ A.obj A.property (S.n * 2)).surjective v
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective cx
  have hv : ∀ i k, SSet.π₀.mk (A.obj.act (FinPt.proj (S.n * 2) (eIdx S.n 2 (i, k))) _ x) =
      if i = 0 then γ k else δ k := fun i k => by
    rw [← coordπ₀_mk A.obj A.property, hcx]
    simp only [v, Equiv.symm_apply_apply]
  -- the composites `A(S ∧ 𝟐) → A(S ∧ 𝟏) → A(𝟏)`
  have hpk : ∀ (i : Fin 2) (k : Fin (S.n * 1)),
      A.obj.act (FinPt.proj (S.n * 1) k) _
          (A.obj.act (FinPt.smashHom (𝟙 S) (FinPt.proj 2 i)) _ x) =
        A.obj.act (FinPt.proj (S.n * 2) (eIdx S.n 2 (i, k))) _ x := fun i k =>
    (A.obj.act_comp _ _ _ x).symm.trans
      (congrArg (fun f => A.obj.act f _ x) (smash_proj_proj S 2 i k))
  set d : (lev T 1).π₀ := SSet.π₀.mk (A.obj.act (FinPt.smashHom (𝟙 S) (FinPt.proj 2 1)) _ x)
  refine ⟨d, ?_⟩
  have hc : SSet.π₀.mk (X := lev T 1)
      (A.obj.act (FinPt.smashHom (𝟙 S) (FinPt.proj 2 0)) _ x) = c := by
    refine (coordπ₀ A.obj A.property (S.n * 1)).injective (funext fun k => ?_)
    exact ((congrArg SSet.π₀.mk (hpk 0 k)).trans (hv 0 k)).trans (ite_eq_left rfl)
  have hseg : segπ₀ T (SSet.π₀.mk x) = (c, d) := (segπ₀_mk T x).trans (Prod.ext hc rfl)
  refine (π₀_mul_spec T hseg).trans ?_
  change SSet.π₀.mk (X := lev A (S.n * 1))
      (A.obj.act (FinPt.smashHom (𝟙 S) (FinPt.fold 2)) _ x) =
    SSet.π₀.mk ((A.obj.obj.obj (FinPt.of (S.n * 1))).obj (op ⦋0⦌)).point
  refine (coordπ₀ A.obj A.property (S.n * 1)).injective (funext fun k => ?_)
  have e : A.obj.act (FinPt.proj (S.n * 1) k) _
      (A.obj.act (FinPt.smashHom (𝟙 S) (FinPt.fold 2)) _ x) =
        A.obj.act (FinPt.fold 2) _ (A.obj.act (rIdx S k) _ x) :=
    (A.obj.act_comp _ _ _ x).symm.trans ((congrArg (fun f => A.obj.act f _ x)
      (smash_fold_proj S k)).trans (A.obj.act_comp _ _ _ x))
  have hs : segπ₀ A (SSet.π₀.mk (A.obj.act (rIdx S k) _ x)) = (γ k, δ k) := by
    refine (segπ₀_mk A _).trans (Prod.ext ?_ ?_)
    · exact (congrArg SSet.π₀.mk ((A.obj.act_comp _ _ _ x).symm.trans
        (congrArg (fun f => A.obj.act f _ x) (rIdx_proj S k 0)))).trans ((hv 0 k).trans (ite_eq_left rfl))
    · exact (congrArg SSet.π₀.mk ((A.obj.act_comp _ _ _ x).symm.trans
        (congrArg (fun f => A.obj.act f _ x) (rIdx_proj S k 1)))).trans
          ((hv 1 k).trans (ite_eq_right (by decide)))
  have hm := π₀_mul_spec A hs
  rw [hγδ] at hm
  refine (congrArg SSet.π₀.mk e).trans (hm.symm.trans ?_)
  change SSet.π₀.mk (basepoint A) = SSet.π₀.mk (A.obj.act (FinPt.proj (S.n * 1) k) _ _)
  rw [GammaSpace.act_point]

end StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification
