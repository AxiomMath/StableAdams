module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Equivariant.PushoutPullback
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.OneDegreeExtension
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.Lifting
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# One stage of the rank-by-rank BF factorization

Record `proof-bf-gamma-degreewise-lifting-and-factorization`, factorization step: given a
factorization `A|_{<n} → T → B|_{<n}` (functorial in a parameter category `C`), form the
equivariant canonical map
`rel : A(n₊) ⨿_{L_n A} L_n T → B(n₊) ×_{M_n B} M_n T`
(on `A(n₊)`: `f(n₊)` and `A(n₊) → M_n A → M_n T`; on `L_n T`: `L_n T → L_n B → B(n₊)` and the
canonical `L_n T → M_n T`), factor it with a chosen functorial group factorization
`rel = π ∘ ι` through `Z`, and extend `T` by `(Z, inr ≫ ι, π ≫ snd)` with the one-degree extension
theorem. The new maps `A|_{≤ n} → T' → B|_{≤ n}` are obtained by full faithfulness of `extRes`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u v w

namespace StableAdams.SectionedFibrationClassification.BFGamma

open OneDeg

lemma tCan_nat {n : ℕ} {D D' : FinPtLT n ⥤ PtSSet.{u}} (φ : D ⟶ D') :
    tLatchMap φ ≫ tCan D' = tCan D ≫ tMatchMap φ :=
  Action.Hom.ext (tLatch_hom_ext fun i => tMatch_hom_ext fun p => by
    simp only [Action.comp_hom, Category.assoc]
    rw [tLatchι_map_assoc, tCan_component, tMatchπ_map, tCan_component_assoc]
    exact (φ.naturality _).symm)

lemma latchFunctor_eq {n : ℕ} {A B : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) :
    latchFunctor n A f = tLatchMap ((resLT n).map f) := rfl

lemma matchFunctor_eq {n : ℕ} {A B : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) :
    matchFunctor n A f = tMatchMap ((resLT n).map f) := rfl

lemma latchToMatch_eq (n : ℕ) (A : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}) :
    latchMap n A ≫ matchMap n A = tCan ((resLT n).obj A) := (tCan_resLT A).symm

section Step

variable {C : Type v} [Category.{w} C] (LA LB : C ⥤ (StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u})) (F : LA ⟶ LB)
  (n : ℕ) (T : C ⥤ (FinPtLT n ⥤ PtSSet.{u})) (α : LA ⋙ resLT n ⟶ T) (β : T ⟶ LB ⋙ resLT n)
  (hfac : ∀ c, α.app c ≫ β.app c = (resLT n).map (F.app c))

/-- The source `A(n₊) ⨿_{L_n A} L_n T`. -/
noncomputable abbrev relSrc (c : C) : Action PtSSet.{u} (Sym n) :=
  actPushout (latchMap n (LA.obj c)) (tLatchMap (α.app c))

/-- The target `B(n₊) ×_{M_n B} M_n T`. -/
noncomputable abbrev relTgt (c : C) : Action PtSSet.{u} (Sym n) :=
  actPullback (matchMap n (LB.obj c)) (tMatchMap (β.app c))

include hfac in
lemma rel_w₁ (c : C) : actMap (F.app c) n ≫ matchMap n (LB.obj c) =
    (matchMap n (LA.obj c) ≫ tMatchMap (α.app c)) ≫ tMatchMap (β.app c) := by
  rw [matchMap_naturality, matchFunctor_eq, ← hfac, tMatchMap_comp, Category.assoc]

lemma rel_w₂ (c : C) : (tLatchMap (β.app c) ≫ latchMap n (LB.obj c)) ≫ matchMap n (LB.obj c) =
    tCan (T.obj c) ≫ tMatchMap (β.app c) := by
  rw [Category.assoc, latchToMatch_eq]
  exact tCan_nat (β.app c)

include hfac in
lemma rel_w₃ (c : C) :
    latchMap n (LA.obj c) ≫ aLift _ _ (actMap (F.app c) n) (matchMap n (LA.obj c) ≫
      tMatchMap (α.app c)) (rel_w₁ LA LB F n T α β hfac c) =
    tLatchMap (α.app c) ≫ aLift _ _ (tLatchMap (β.app c) ≫ latchMap n (LB.obj c))
      (tCan (T.obj c)) (rel_w₂ LB n T β c) := by
  apply aLift_hom_ext
  · rw [Category.assoc, Category.assoc, aLift_fst, aLift_fst, ← latchMap_naturality,
      latchFunctor_eq, ← hfac, tLatchMap_comp_assoc]
  · rw [Category.assoc, Category.assoc, aLift_snd, aLift_snd, ← Category.assoc, latchToMatch_eq]
    exact (tCan_nat (α.app c)).symm

end Step

/-! ### Stage data -/

section Data

variable {C : Type v} [Category.{w} C] {LA LB : C ⥤ (StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u})} (F : LA ⟶ LB)

variable (LA LB) in
/-- A factorization `A|_{< n} → T → B|_{< n}`, functorial in `c : C`. -/
structure StIn (n : ℕ) where
  /-- the middle truncated diagram -/
  T : C ⥤ (FinPtLT n ⥤ PtSSet.{u})
  /-- the first map -/
  α : LA ⋙ resLT n ⟶ T
  /-- the second map -/
  β : T ⟶ LB ⋙ resLT n
  hfac : ∀ c, α.app c ≫ β.app c = (resLT n).map (F.app c)

variable {F} {n : ℕ} (S : StIn LA LB F n)

/-- The canonical equivariant map `rel : A(n₊) ⨿_{L_n A} L_n T → B(n₊) ×_{M_n B} M_n T`. -/
noncomputable def rel (c : C) : relSrc LA n S.T S.α c ⟶ relTgt LB n S.T S.β c :=
  aDesc _ _ (aLift _ _ (actMap (F.app c) n) (matchMap n (LA.obj c) ≫ tMatchMap (S.α.app c))
      (rel_w₁ LA LB F n S.T S.α S.β S.hfac c))
    (aLift _ _ (tLatchMap (S.β.app c) ≫ latchMap n (LB.obj c)) (tCan (S.T.obj c))
      (rel_w₂ LB n S.T S.β c))
    (rel_w₃ LA LB F n S.T S.α S.β S.hfac c)

@[reassoc (attr := simp)]
lemma inl_rel_fst (c : C) : aInl _ _ ≫ rel S c ≫ aFst _ _ = actMap (F.app c) n := by
  rw [rel, aInl_desc_assoc, aLift_fst]

@[reassoc (attr := simp)]
lemma inl_rel_snd (c : C) :
    aInl _ _ ≫ rel S c ≫ aSnd _ _ = matchMap n (LA.obj c) ≫ tMatchMap (S.α.app c) := by
  rw [rel, aInl_desc_assoc, aLift_snd]

@[reassoc (attr := simp)]
lemma inr_rel_fst (c : C) :
    aInr _ _ ≫ rel S c ≫ aFst _ _ = tLatchMap (S.β.app c) ≫ latchMap n (LB.obj c) := by
  rw [rel, aInr_desc_assoc, aLift_fst]

@[reassoc (attr := simp)]
lemma inr_rel_snd (c : C) : aInr _ _ ≫ rel S c ≫ aSnd _ _ = tCan (S.T.obj c) := by
  rw [rel, aInr_desc_assoc, aLift_snd]

lemma actMap_id' (A : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}) : actMap (𝟙 A) n = 𝟙 _ := Action.Hom.ext rfl

lemma actMap_comp' {A A' A'' : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}} (f : A ⟶ A') (g : A' ⟶ A'') :
    actMap (f ≫ g) n = actMap f n ≫ actMap g n := Action.Hom.ext rfl

lemma α_nat {c c' : C} (s : c ⟶ c') :
    (resLT n).map (LA.map s) ≫ S.α.app c' = S.α.app c ≫ S.T.map s := S.α.naturality s

lemma β_nat {c c' : C} (s : c ⟶ c') :
    S.T.map s ≫ S.β.app c' = S.β.app c ≫ (resLT n).map (LB.map s) := S.β.naturality s

lemma srcMap_w {c c' : C} (s : c ⟶ c') :
    latchMap n (LA.obj c) ≫ actMap (LA.map s) n ≫
      aInl (latchMap n (LA.obj c')) (tLatchMap (S.α.app c')) =
    tLatchMap (S.α.app c) ≫ tLatchMap (S.T.map s) ≫
      aInr (latchMap n (LA.obj c')) (tLatchMap (S.α.app c')) := by
  rw [← Category.assoc, ← latchMap_naturality, Category.assoc, aInl_comm, latchFunctor_eq,
    ← tLatchMap_comp_assoc, ← tLatchMap_comp_assoc, α_nat]

lemma tgtMap_w {c c' : C} (s : c ⟶ c') :
    (aFst (matchMap n (LB.obj c)) (tMatchMap (S.β.app c)) ≫ actMap (LB.map s) n) ≫
      matchMap n (LB.obj c') =
    (aSnd (matchMap n (LB.obj c)) (tMatchMap (S.β.app c)) ≫ tMatchMap (S.T.map s)) ≫
      tMatchMap (S.β.app c') := by
  rw [Category.assoc, matchMap_naturality, ← Category.assoc, aFst_comm, Category.assoc,
    Category.assoc, matchFunctor_eq, ← tMatchMap_comp, ← tMatchMap_comp, β_nat]

/-- The induced map of sources. -/
noncomputable def relSrcMap {c c' : C} (s : c ⟶ c') :
    relSrc LA n S.T S.α c ⟶ relSrc LA n S.T S.α c' :=
  aDesc _ _ (actMap (LA.map s) n ≫ aInl _ _) (tLatchMap (S.T.map s) ≫ aInr _ _) (srcMap_w S s)

/-- The induced map of targets. -/
noncomputable def relTgtMap {c c' : C} (s : c ⟶ c') :
    relTgt LB n S.T S.β c ⟶ relTgt LB n S.T S.β c' :=
  aLift _ _ (aFst _ _ ≫ actMap (LB.map s) n) (aSnd _ _ ≫ tMatchMap (S.T.map s)) (tgtMap_w S s)

@[reassoc (attr := simp)]
lemma inl_relSrcMap {c c' : C} (s : c ⟶ c') :
    aInl _ _ ≫ relSrcMap S s = actMap (LA.map s) n ≫ aInl _ _ :=
  aInl_desc _ _ _ _ (srcMap_w S s)

@[reassoc (attr := simp)]
lemma inr_relSrcMap {c c' : C} (s : c ⟶ c') :
    aInr _ _ ≫ relSrcMap S s = tLatchMap (S.T.map s) ≫ aInr _ _ :=
  aInr_desc _ _ _ _ (srcMap_w S s)

@[reassoc (attr := simp)]
lemma relTgtMap_fst {c c' : C} (s : c ⟶ c') :
    relTgtMap S s ≫ aFst _ _ = aFst _ _ ≫ actMap (LB.map s) n :=
  aLift_fst _ _ _ _ (tgtMap_w S s)

@[reassoc (attr := simp)]
lemma relTgtMap_snd {c c' : C} (s : c ⟶ c') :
    relTgtMap S s ≫ aSnd _ _ = aSnd _ _ ≫ tMatchMap (S.T.map s) :=
  aLift_snd _ _ _ _ (tgtMap_w S s)

lemma relSq {c c' : C} (s : c ⟶ c') : relSrcMap S s ≫ rel S c' = rel S c ≫ relTgtMap S s := by
  apply aDesc_hom_ext <;> apply aLift_hom_ext
  · simp only [Category.assoc, inl_relSrcMap_assoc, inl_rel_fst, relTgtMap_fst, inl_rel_fst_assoc]
    rw [← actMap_comp', ← actMap_comp', F.naturality]
  · simp only [Category.assoc, inl_relSrcMap_assoc, inl_rel_snd, relTgtMap_snd, inl_rel_snd_assoc]
    rw [← Category.assoc, matchMap_naturality, Category.assoc, matchFunctor_eq,
      ← tMatchMap_comp, ← tMatchMap_comp, α_nat]
  · simp only [Category.assoc, inr_relSrcMap_assoc, inr_rel_fst, relTgtMap_fst, inr_rel_fst_assoc]
    rw [← tLatchMap_comp_assoc, β_nat, tLatchMap_comp_assoc, ← latchFunctor_eq,
      latchMap_naturality]
  · simp only [Category.assoc, inr_relSrcMap_assoc, inr_rel_snd, relTgtMap_snd, inr_rel_snd_assoc]
    exact tCan_nat (S.T.map s)

/-- The canonical maps, as a functor to arrows of `Σₙ`-objects. -/
noncomputable def Rel : C ⥤ CategoryTheory.Arrow (Action PtSSet.{u} (Sym n)) where
  obj c := CategoryTheory.Arrow.mk (rel S c)
  map s := CategoryTheory.Arrow.homMk (relSrcMap S s) (relTgtMap S s) (relSq S s)
  map_id c := by
    apply CategoryTheory.Arrow.hom_ext
    · apply aDesc_hom_ext
      · simp only [CategoryTheory.Arrow.homMk_left, inl_relSrcMap, CategoryTheory.Functor.map_id,
          actMap_id', Category.id_comp]
        exact (Category.comp_id _).symm
      · simp only [CategoryTheory.Arrow.homMk_left, inr_relSrcMap, CategoryTheory.Functor.map_id,
          tLatchMap_id, Category.id_comp]
        exact (Category.comp_id _).symm
    · apply aLift_hom_ext
      · simp only [CategoryTheory.Arrow.homMk_right, relTgtMap_fst, CategoryTheory.Functor.map_id,
          actMap_id', Category.comp_id]
        exact (Category.id_comp _).symm
      · simp only [CategoryTheory.Arrow.homMk_right, relTgtMap_snd, CategoryTheory.Functor.map_id,
          tMatchMap_id, Category.comp_id]
        exact (Category.id_comp _).symm
  map_comp s s' := by
    apply CategoryTheory.Arrow.hom_ext
    · apply aDesc_hom_ext
      · simp only [CategoryTheory.Arrow.homMk_left, CategoryTheory.Arrow.comp_left, inl_relSrcMap,
          inl_relSrcMap_assoc, CategoryTheory.Functor.map_comp, actMap_comp', Category.assoc]
      · simp only [CategoryTheory.Arrow.homMk_left, CategoryTheory.Arrow.comp_left, inr_relSrcMap,
          inr_relSrcMap_assoc, CategoryTheory.Functor.map_comp, tLatchMap_comp, Category.assoc]
    · apply aLift_hom_ext
      · simp only [CategoryTheory.Arrow.homMk_right, CategoryTheory.Arrow.comp_right, relTgtMap_fst,
          relTgtMap_fst_assoc, CategoryTheory.Functor.map_comp, actMap_comp', Category.assoc]
      · simp only [CategoryTheory.Arrow.homMk_right, CategoryTheory.Arrow.comp_right, relTgtMap_snd,
          relTgtMap_snd_assoc, CategoryTheory.Functor.map_comp, tMatchMap_comp, Category.assoc]

end Data

lemma extRes_res_a' (n : ℕ) (A : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}) :
    ((extRes.{u} n).obj ((resLT (n + 1)).obj A)).a = latchMap n A :=
  Action.Hom.ext (extRes_res_a n A)

lemma extRes_res_b' (n : ℕ) (A : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}) :
    ((extRes.{u} n).obj ((resLT (n + 1)).obj A)).b = matchMap n A :=
  Action.Hom.ext (extRes_res_b n A)

/-- `𝓕_{< n} ⊆ 𝓕_{≤ n}`. -/
abbrev Jn (n : ℕ) : FinPtLT n ⥤ FinPtLT (n + 1) :=
  ObjectProperty.ιOfLE (fun _ h => Nat.lt_succ_of_lt h)

section Ext

variable {C : Type v} [Category.{w} C] {LA LB : C ⥤ (StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u})} {F : LA ⟶ LB}
  {n : ℕ} (S : StIn LA LB F n) {P₁ P₂ : MorphismProperty (Action PtSSet.{u} (Sym n))}
  (GF : MorphismProperty.FunctorialFactorizationData P₁ P₂)

/-- The middle object of the chosen group factorization of `rel`. -/
noncomputable abbrev Zc (c : C) : Action PtSSet.{u} (Sym n) := GF.Z.obj ((Rel S).obj c)

/-- `ι : A(n₊) ⨿_{L_n A} L_n T → Z`. -/
noncomputable def iZ (c : C) : relSrc LA n S.T S.α c ⟶ Zc S GF c := GF.i.app ((Rel S).obj c)

/-- `π : Z → B(n₊) ×_{M_n B} M_n T`. -/
noncomputable def pZ (c : C) : Zc S GF c ⟶ relTgt LB n S.T S.β c := GF.p.app ((Rel S).obj c)

lemma iZ_pZ (c : C) : iZ S GF c ≫ pZ S GF c = rel S c := GF.fac_app

@[reassoc]
lemma iZ_pZ' (c : C) {W : Action PtSSet.{u} (Sym n)} (h : relTgt LB n S.T S.β c ⟶ W) :
    iZ S GF c ≫ pZ S GF c ≫ h = rel S c ≫ h := by
  rw [← Category.assoc, iZ_pZ]

lemma iZ_nat {c c' : C} (s : c ⟶ c') :
    relSrcMap S s ≫ iZ S GF c' = iZ S GF c ≫ GF.Z.map ((Rel S).map s) :=
  GF.i.naturality ((Rel S).map s)

lemma pZ_nat {c c' : C} (s : c ⟶ c') :
    GF.Z.map ((Rel S).map s) ≫ pZ S GF c' = pZ S GF c ≫ relTgtMap S s :=
  GF.p.naturality ((Rel S).map s)

/-- The extension data at rank `n`: `(T, Z, inr ≫ ι, π ≫ snd)`. -/
noncomputable def exObj (c : C) : ExtData.{u} n where
  D := S.T.obj c
  Z := Zc S GF c
  a := aInr _ _ ≫ iZ S GF c
  b := pZ S GF c ≫ aSnd _ _
  w := by
    change (aInr _ _ ≫ iZ S GF c) ≫ (pZ S GF c ≫ aSnd _ _) = _
    rw [Category.assoc, iZ_pZ']
    exact inr_rel_snd S c

/-- Functoriality of the extension data. -/
noncomputable def exMap {c c' : C} (s : c ⟶ c') : exObj S GF c ⟶ exObj S GF c' where
  φ := S.T.map s
  z := GF.Z.map ((Rel S).map s)
  wa := (Category.assoc _ _ _).trans ((congrArg (aInr _ _ ≫ ·) (iZ_nat S GF s).symm).trans
    ((inr_relSrcMap_assoc S s _).trans rfl))
  wb := (congrArg (· ≫ aSnd _ _) (pZ_nat S GF s) |> fun h => (Category.assoc _ _ _).symm.trans h).trans
    ((Category.assoc _ _ _).trans ((congrArg (pZ S GF c ≫ ·) (relTgtMap_snd S s)).trans
      (Category.assoc _ _ _).symm))

/-- The functor of extension data. -/
noncomputable abbrev Ex : C ⥤ ExtData.{u} n where
  obj := exObj S GF
  map := exMap S GF
  map_id c := ExtData.hom_ext (S.T.map_id c) (by
    change GF.Z.map ((Rel S).map (𝟙 c)) = 𝟙 _
    rw [(Rel S).map_id, GF.Z.map_id])
  map_comp s s' := ExtData.hom_ext (S.T.map_comp s s') (by
    change GF.Z.map ((Rel S).map (s ≫ s')) = GF.Z.map ((Rel S).map s) ≫ GF.Z.map ((Rel S).map s')
    rw [(Rel S).map_comp, GF.Z.map_comp])

lemma mA_wa (c : C) :
    latchMap n (LA.obj c) ≫ aInl _ _ ≫ iZ S GF c = tLatchMap (S.α.app c) ≫ aInr _ _ ≫ iZ S GF c :=
  (reassoc_of% (aInl_comm (latchMap n (LA.obj c)) (tLatchMap (S.α.app c)))) (iZ S GF c)

lemma mA_wb (c : C) :
    (aInl _ _ ≫ iZ S GF c) ≫ pZ S GF c ≫ aSnd _ _ = matchMap n (LA.obj c) ≫ tMatchMap (S.α.app c) := by
  rw [Category.assoc, iZ_pZ']
  exact inl_rel_snd S c

lemma mB_wa (c : C) :
    (aInr _ _ ≫ iZ S GF c) ≫ pZ S GF c ≫ aFst _ _ = tLatchMap (S.β.app c) ≫ latchMap n (LB.obj c) := by
  rw [Category.assoc, iZ_pZ']
  exact inr_rel_fst S c

lemma mB_wb (c : C) :
    (pZ S GF c ≫ aFst _ _) ≫ matchMap n (LB.obj c) = (pZ S GF c ≫ aSnd _ _) ≫ tMatchMap (S.β.app c) :=
  (Category.assoc _ _ _).trans ((congrArg (pZ S GF c ≫ ·)
    (aFst_comm (matchMap n (LB.obj c)) (tMatchMap (S.β.app c)))).trans (Category.assoc _ _ _).symm)

/-- The comparison from the restriction of `A`. -/
noncomputable def mA (c : C) : (extRes.{u} n).obj ((resLT (n + 1)).obj (LA.obj c)) ⟶ exObj S GF c where
  φ := S.α.app c
  z := aInl _ _ ≫ iZ S GF c
  wa := Action.Hom.ext (by
    change ((extRes.{u} n).obj ((resLT (n + 1)).obj (LA.obj c))).a.hom ≫ (aInl _ _ ≫ iZ S GF c).hom =
      (tLatchMap (S.α.app c)).hom ≫ (aInr _ _ ≫ iZ S GF c).hom
    rw [extRes_res_a]
    exact congrArg Action.Hom.hom (mA_wa S GF c))
  wb := Action.Hom.ext (by
    change (aInl _ _ ≫ iZ S GF c).hom ≫ (pZ S GF c ≫ aSnd _ _).hom =
      ((extRes.{u} n).obj ((resLT (n + 1)).obj (LA.obj c))).b.hom ≫ (tMatchMap (S.α.app c)).hom
    rw [extRes_res_b]
    exact congrArg Action.Hom.hom (mA_wb S GF c))

/-- The comparison to the restriction of `B`. -/
noncomputable def mB (c : C) : exObj S GF c ⟶ (extRes.{u} n).obj ((resLT (n + 1)).obj (LB.obj c)) where
  φ := S.β.app c
  z := pZ S GF c ≫ aFst _ _
  wa := Action.Hom.ext (by
    change (aInr _ _ ≫ iZ S GF c).hom ≫ (pZ S GF c ≫ aFst _ _).hom =
      (tLatchMap (S.β.app c)).hom ≫ ((extRes.{u} n).obj ((resLT (n + 1)).obj (LB.obj c))).a.hom
    rw [extRes_res_a]
    exact congrArg Action.Hom.hom (mB_wa S GF c))
  wb := Action.Hom.ext (by
    change (pZ S GF c ≫ aFst _ _).hom ≫ ((extRes.{u} n).obj ((resLT (n + 1)).obj (LB.obj c))).b.hom =
      (pZ S GF c ≫ aSnd _ _).hom ≫ (tMatchMap (S.β.app c)).hom
    rw [extRes_res_b]
    exact congrArg Action.Hom.hom (mB_wb S GF c))

lemma mA_nat {c c' : C} (s : c ⟶ c') :
    (extRes.{u} n).map ((resLT (n + 1)).map (LA.map s)) ≫ mA S GF c' = mA S GF c ≫ (Ex S GF).map s := by
  refine ExtData.hom_ext (α_nat S s) ?_
  change actMap (LA.map s) n ≫ aInl _ _ ≫ iZ S GF c' = (aInl _ _ ≫ iZ S GF c) ≫ GF.Z.map ((Rel S).map s)
  rw [Category.assoc, ← iZ_nat, inl_relSrcMap_assoc]

lemma mB_nat {c c' : C} (s : c ⟶ c') :
    (Ex S GF).map s ≫ mB S GF c' = mB S GF c ≫ (extRes.{u} n).map ((resLT (n + 1)).map (LB.map s)) := by
  refine ExtData.hom_ext (β_nat S s) ?_
  change GF.Z.map ((Rel S).map s) ≫ pZ S GF c' ≫ aFst _ _ = (pZ S GF c ≫ aFst _ _) ≫ actMap (LB.map s) n
  rw [← Category.assoc, pZ_nat, Category.assoc, relTgtMap_fst, Category.assoc]

lemma mA_mB (c : C) : mA S GF c ≫ mB S GF c = (extRes.{u} n).map ((resLT (n + 1)).map (F.app c)) := by
  refine ExtData.hom_ext (S.hfac c) ?_
  change (aInl _ _ ≫ iZ S GF c) ≫ pZ S GF c ≫ aFst _ _ = actMap (F.app c) n
  rw [Category.assoc, iZ_pZ']
  exact inl_rel_fst S c

/-- The counit of the extension equivalence. -/
noncomputable abbrev eps (n : ℕ) := (extRes.{u} n).asEquivalence.counitIso

/-- The extended middle diagram on ranks `≤ n`. -/
noncomputable def T' : C ⥤ (FinPtLT (n + 1) ⥤ PtSSet.{u}) := Ex S GF ⋙ (extRes.{u} n).inv

/-- The counit, inverse direction, at `c`. -/
noncomputable def epsInv (c : C) : exObj S GF c ⟶ (extRes.{u} n).obj ((T' S GF).obj c) :=
  (eps n).inv.app ((Ex S GF).obj c)

/-- The counit at `c`. -/
noncomputable def epsHom (c : C) : (extRes.{u} n).obj ((T' S GF).obj c) ⟶ exObj S GF c :=
  (eps n).hom.app ((Ex S GF).obj c)

@[reassoc (attr := simp)]
lemma epsInv_hom (c : C) : epsInv S GF c ≫ epsHom S GF c = 𝟙 _ :=
  (eps n).inv_hom_id_app ((Ex S GF).obj c)

@[reassoc (attr := simp)]
lemma epsHom_inv (c : C) : epsHom S GF c ≫ epsInv S GF c = 𝟙 _ :=
  (eps n).hom_inv_id_app ((Ex S GF).obj c)

lemma epsInv_nat {c c' : C} (s : c ⟶ c') :
    epsInv S GF c ≫ (extRes.{u} n).map ((T' S GF).map s) = (Ex S GF).map s ≫ epsInv S GF c' :=
  ((eps n).inv.naturality ((Ex S GF).map s)).symm

lemma epsHom_nat {c c' : C} (s : c ⟶ c') :
    (extRes.{u} n).map ((T' S GF).map s) ≫ epsHom S GF c' = epsHom S GF c ≫ (Ex S GF).map s :=
  (eps n).hom.naturality ((Ex S GF).map s)

/-- The extended first map. -/
noncomputable def α' : LA ⋙ resLT (n + 1) ⟶ T' S GF where
  app c := (extRes.{u} n).preimage (mA S GF c ≫ epsInv S GF c)
  naturality {c c'} s := (extRes.{u} n).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
    change (extRes.{u} n).map ((resLT (n + 1)).map (LA.map s)) ≫ _ = _ ≫
      (extRes.{u} n).map ((T' S GF).map s)
    rw [← Category.assoc, mA_nat, Category.assoc, Category.assoc, epsInv_nat])

/-- The extended second map. -/
noncomputable def β' : T' S GF ⟶ LB ⋙ resLT (n + 1) where
  app c := (extRes.{u} n).preimage (epsHom S GF c ≫ mB S GF c)
  naturality {c c'} s := (extRes.{u} n).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
    change (extRes.{u} n).map ((T' S GF).map s) ≫ _ = _ ≫
      (extRes.{u} n).map ((resLT (n + 1)).map (LB.map s))
    rw [← Category.assoc, epsHom_nat, Category.assoc, Category.assoc, mB_nat])

lemma extRes_α' (c : C) :
    (extRes.{u} n).map ((α' S GF).app c) = mA S GF c ≫ epsInv S GF c :=
  (extRes.{u} n).map_preimage _

lemma extRes_β' (c : C) :
    (extRes.{u} n).map ((β' S GF).app c) = epsHom S GF c ≫ mB S GF c :=
  (extRes.{u} n).map_preimage _

lemma hfac' (c : C) :
    (α' S GF).app c ≫ (β' S GF).app c = (resLT (n + 1)).map (F.app c) :=
  (extRes.{u} n).map_injective (by
    rw [Functor.map_comp, extRes_α', extRes_β', Category.assoc, epsInv_hom_assoc]
    exact mA_mB S GF c)

/-- The next stage. -/
noncomputable def stepIn : StIn LA LB F (n + 1) where
  T := T' S GF
  α := α' S GF
  β := β' S GF
  hfac := hfac' S GF

/-- The restriction isomorphism `T'|_{< n} ≅ T`. -/
noncomputable def θc (c : C) : Jn n ⋙ (T' S GF).obj c ≅ S.T.obj c where
  hom := (epsHom S GF c).φ
  inv := (epsInv S GF c).φ
  hom_inv_id := congrArg ExtData.Hom.φ (epsHom_inv S GF c)
  inv_hom_id := congrArg ExtData.Hom.φ (epsInv_hom S GF c)

lemma θc_nat {c c' : C} (s : c ⟶ c') :
    Functor.whiskerLeft (Jn n) ((T' S GF).map s) ≫ (θc S GF c').hom =
      (θc S GF c).hom ≫ S.T.map s :=
  congrArg ExtData.Hom.φ (epsHom_nat S GF s)

lemma θc_α (c : C) :
    Functor.whiskerLeft (Jn n) ((α' S GF).app c) ≫ (θc S GF c).hom = S.α.app c := by
  have h3 : (extRes.{u} n).map ((α' S GF).app c) ≫ epsHom S GF c = mA S GF c := by
    rw [extRes_α', Category.assoc, epsInv_hom, Category.comp_id]
  exact congrArg ExtData.Hom.φ h3

lemma θc_β (c : C) :
    (θc S GF c).hom ≫ S.β.app c = Functor.whiskerLeft (Jn n) ((β' S GF).app c) :=
  (congrArg ExtData.Hom.φ (extRes_β' S GF c)).symm

end Ext

end StableAdams.SectionedFibrationClassification.BFGamma
