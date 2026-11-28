module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bousfield–Friedlander conventions for reduced Γ-diagrams


* `𝓕 = StableAdams.GammaSpaceHomotopyTheory.FinPt` (objects `n₊ = {0,…,n}`, pointed maps).
* `FinPtLT b` is the full rank truncation on ranks `< b`; `𝓕_{≤ m} = FinPtLT (m+1)`.
* `skLT b`, `cskLT b` are the left/right Kan extensions along the truncation inclusion
  (pointwise (co)limits over the comma categories `(k₊ → n₊)`, `(n₊ → k₊)`, `k < b`),
  adjoint to restriction `resLT b`.
* `latchObj n A = (sk_{<n} A)(n₊)`, `matchObj n A = (csk_{<n} A)(n₊)` with their `Σₙ = Aut n₊`
  actions (functoriality of the Kan extensions at automorphisms), the canonical maps
  `L_n A → A(n₊) → M_n A` (counit / unit), and the relative arrows `λ_n(f)`, `μ_n(f)`.
* The three classes `BFCof`, `BFFib`, `BFWeak` on `StableAdams.GammaSpaceHomotopyTheory.GammaSpace`.

Reduction: `StableAdams.GammaSpaceHomotopyTheory.IsReduced` asks that every simplicial level of `B(0₊)` is a
subsingleton, i.e. `B(0₊)` is (uniquely isomorphic to) the pointed point; this is the
retained meaning of "strictly the point" (an equality of objects is not meaningful).
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

/-! ### Rank truncations -/

/-- Ranks `< b`. -/
abbrev rankLT (b : ℕ) : ObjectProperty FinPt := fun X => X.n < b

/-- The full rank truncation of `𝓕` on ranks `< b`. -/
abbrev FinPtLT (b : ℕ) := (rankLT b).FullSubcategory

/-- The inclusion of the truncation. -/
abbrev incl (b : ℕ) : FinPtLT b ⥤ FinPt := (rankLT b).ι

/-- The object `k₊` of the truncation. -/
abbrev tobj (b k : ℕ) (h : k < b) : FinPtLT b := ⟨FinPt.of k, h⟩

/-- `𝓕_{≤ m}`. -/
abbrev FinPtLe (m : ℕ) := FinPtLT (m + 1)

/-- `Σₙ = Aut(n₊)`, acting on the nonzero labels. -/
abbrev Sym (n : ℕ) := Aut (FinPt.of n)

/-! ### Truncated reduced diagrams -/

/-- Restriction to the truncation. -/
abbrev resLT (b : ℕ) : (FinPt ⥤ PtSSet.{u}) ⥤ (FinPtLT b ⥤ PtSSet.{u}) :=
  (Functor.whiskeringLeft _ _ _).obj (incl b)

/-- `sk_{<b}`: the left Kan extension along the truncation (pointwise colimit over
`(k₊ → n₊)`, `k < b`). -/
noncomputable abbrev skLT (b : ℕ) : (FinPtLT b ⥤ PtSSet.{u}) ⥤ (FinPt ⥤ PtSSet.{u}) :=
  (incl b).lan

/-- `csk_{<b}`: the right Kan extension along the truncation (pointwise limit over
`(n₊ → k₊)`, `k < b`). -/
noncomputable abbrev cskLT (b : ℕ) : (FinPtLT b ⥤ PtSSet.{u}) ⥤ (FinPt ⥤ PtSSet.{u}) :=
  (incl b).ran

/-- `sk_{<b} ⊣ res`. -/
noncomputable abbrev skAdj (b : ℕ) : skLT.{u} b ⊣ resLT.{u} b := (incl b).lanAdjunction PtSSet.{u}

/-- `res ⊣ csk_{<b}`. -/
noncomputable abbrev cskAdj (b : ℕ) : resLT.{u} b ⊣ cskLT.{u} b :=
  (incl b).ranAdjunction PtSSet.{u}

/-- `sk_m = sk_{< m+1}` and `csk_m = csk_{< m+1}`. -/
noncomputable abbrev sk (m : ℕ) := skLT.{u} (m + 1)
noncomputable abbrev csk (m : ℕ) := cskLT.{u} (m + 1)

/-! #### Subsingleton transport and empty (co)limits -/

lemma subsingleton_of_iso {X Y : PtSSet.{u}} (e : X ≅ Y) (K : SimplexCategoryᵒᵖ)
    [Subsingleton (Y.obj K)] : Subsingleton (X.obj K) := by
  constructor
  intro a b
  have h : ∀ x : X.obj K, (e.inv.app K).toFun ((e.hom.app K).toFun x) = x := fun x =>
    congrFun (congrArg Pointed.Hom.toFun (congrArg (fun φ => NatTrans.app φ K) e.hom_inv_id)) x
  rw [← h a, ← h b, Subsingleton.elim ((e.hom.app K).toFun a) ((e.hom.app K).toFun b)]

/-- The constant pointed point is terminal. -/
def isTerminalPtPt : IsTerminal PointedSimplicialSetModel.PointedModel.ptPt.{u} :=
  IsTerminal.ofUniqueHom
    (fun X => { app := fun K => ⟨fun _ => PUnit.unit, rfl⟩, naturality := fun _ _ _ => rfl })
    (fun X m => by
      ext K x
      rfl)

lemma subsingleton_ptPt (K : SimplexCategoryᵒᵖ) :
    Subsingleton ((PointedSimplicialSetModel.PointedModel.ptPt.{u}).obj K) :=
  inferInstanceAs (Subsingleton PUnit)

/-- A colimit over an empty category of pointed simplicial sets is the point. -/
lemma subsingleton_of_isColimit_empty {J : Type*} [Category J] [IsEmpty J] {F : J ⥤ PtSSet.{u}}
    {c : Cocone F} (hc : IsColimit c) (K : SimplexCategoryᵒᵖ) : Subsingleton (c.pt.obj K) := by
  have hi : IsInitial c.pt := (isColimitEquivIsInitialOfIsEmpty _ c) hc
  have := subsingleton_ptPt.{u} K
  exact subsingleton_of_iso (hi.uniqueUpToIso PointedSimplicialSetModel.PointedModel.isInitialPtPt) K

/-- A limit over an empty category of pointed simplicial sets is the point. -/
lemma subsingleton_of_isLimit_empty {J : Type*} [Category J] [IsEmpty J] {F : J ⥤ PtSSet.{u}}
    {c : Cone F} (hc : IsLimit c) (K : SimplexCategoryᵒᵖ) : Subsingleton (c.pt.obj K) := by
  have ht : IsTerminal c.pt := (isLimitEquivIsTerminalOfIsEmpty _ c) hc
  have := subsingleton_ptPt.{u} K
  exact subsingleton_of_iso (ht.uniqueUpToIso isTerminalPtPt) K

/-! #### Identity-value comparisons in the truncation range -/

/-- For `n < b` the unit `A(n₊) → (sk_{<b} A)(n₊)` is an isomorphism. -/
instance isIso_skUnit (b : ℕ) (A : FinPtLT b ⥤ PtSSet.{u}) (X : FinPtLT b) :
    IsIso (((skAdj.{u} b).unit.app A).app X) := by
  have : IsIso ((skAdj.{u} b).unit.app A) := inferInstance
  infer_instance

/-- For `n < b` the counit `(csk_{<b} A)(n₊) → A(n₊)` is an isomorphism. -/
instance isIso_cskCounit (b : ℕ) (A : FinPtLT b ⥤ PtSSet.{u}) (X : FinPtLT b) :
    IsIso (((cskAdj.{u} b).counit.app A).app X) := by
  have : IsIso ((cskAdj.{u} b).counit.app A) := inferInstance
  infer_instance

instance isEmpty_costr_zero (Y : FinPt) : IsEmpty (CostructuredArrow (incl 0) Y) :=
  ⟨fun f => Nat.not_lt_zero _ f.left.property⟩

instance isEmpty_str_zero (Y : FinPt) : IsEmpty (StructuredArrow Y (incl 0)) :=
  ⟨fun f => Nat.not_lt_zero _ f.right.property⟩

/-! #### The reduced adjunctions -/

/-! ### Σₙ-objects -/

/-- The `Σₙ`-object `F(n₊)` of a diagram, with `σ` acting by `F(σ)`. -/
abbrev actOf (F : FinPt ⥤ PtSSet.{u}) (n : ℕ) : Action PtSSet.{u} (Sym n) where
  V := F.obj (FinPt.of n)
  ρ := (F.mapEnd (FinPt.of n)).comp Aut.toEnd

@[simp] lemma actOf_V (F : FinPt ⥤ PtSSet.{u}) (n : ℕ) : (actOf F n).V = F.obj (FinPt.of n) := rfl

@[simp] lemma actOf_ρ_apply (F : FinPt ⥤ PtSSet.{u}) (n : ℕ) (σ : Sym n) :
    ((actOf F n).ρ σ).asHom = F.map σ.asIso.hom := rfl

/-- A natural transformation gives an equivariant map at `n₊`. -/
@[simps]
def actMap {F G : FinPt ⥤ PtSSet.{u}} (φ : F ⟶ G) (n : ℕ) : actOf F n ⟶ actOf G n where
  hom := φ.app (FinPt.of n)
  comm σ := φ.naturality σ.asIso.hom

/-! ### Latching and matching objects -/

variable (n : ℕ)

/-- The latching diagram `sk_{<n} A` of a diagram `A` on `𝓕`. -/
noncomputable abbrev latchDiag (A : FinPt ⥤ PtSSet.{u}) : FinPt ⥤ PtSSet.{u} :=
  (skLT n).obj ((resLT n).obj A)

/-- The matching diagram `csk_{<n} A`. -/
noncomputable abbrev matchDiag (A : FinPt ⥤ PtSSet.{u}) : FinPt ⥤ PtSSet.{u} :=
  (cskLT n).obj ((resLT n).obj A)

/-- The latching object `L_n A = (sk_{n-1} A)(n₊)` with its `Σₙ` action
`σ[i,x] = [σ i, x]`. -/
noncomputable abbrev latchAct (A : FinPt ⥤ PtSSet.{u}) : Action PtSSet.{u} (Sym n) :=
  actOf (latchDiag n A) n

/-- The matching object `M_n A = (csk_{n-1} A)(n₊)` with its `Σₙ` action
`(σ y)_p = y_{p σ}`. -/
noncomputable abbrev matchAct (A : FinPt ⥤ PtSSet.{u}) : Action PtSSet.{u} (Sym n) :=
  actOf (matchDiag n A) n

/-- The latching object as a pointed simplicial set. -/
noncomputable abbrev latchObj (A : FinPt ⥤ PtSSet.{u}) : PtSSet.{u} := (latchAct n A).V

/-- The matching object as a pointed simplicial set. -/
noncomputable abbrev matchObj (A : FinPt ⥤ PtSSet.{u}) : PtSSet.{u} := (matchAct n A).V

/-- The canonical latching transformation `sk_{<n} A ⟶ A` (the counit). -/
noncomputable abbrev latchNat (A : FinPt ⥤ PtSSet.{u}) : latchDiag n A ⟶ A :=
  (skAdj.{u} n).counit.app A

/-- The canonical matching transformation `A ⟶ csk_{<n} A` (the unit). -/
noncomputable abbrev matchNat (A : FinPt ⥤ PtSSet.{u}) : A ⟶ matchDiag n A :=
  (cskAdj.{u} n).unit.app A

/-- The canonical equivariant map `L_n A → A(n₊)`. -/
noncomputable def latchMap (A : FinPt ⥤ PtSSet.{u}) : latchAct n A ⟶ actOf A n :=
  actMap (latchNat n A) n

/-- The canonical equivariant map `A(n₊) → M_n A`. -/
noncomputable def matchMap (A : FinPt ⥤ PtSSet.{u}) : actOf A n ⟶ matchAct n A :=
  actMap (matchNat n A) n

/-- The canonical equivariant map `L_n A → M_n A`. -/
noncomputable def latchToMatch (A : FinPt ⥤ PtSSet.{u}) : latchAct n A ⟶ matchAct n A :=
  latchMap n A ≫ matchMap n A

/-- Functoriality of the latching object. -/
noncomputable def latchFunctor (f : FinPt ⥤ PtSSet.{u}) {g : FinPt ⥤ PtSSet.{u}} (φ : f ⟶ g) :
    latchAct n f ⟶ latchAct n g :=
  actMap ((skLT n).map ((resLT n).map φ)) n

/-- Functoriality of the matching object. -/
noncomputable def matchFunctor (f : FinPt ⥤ PtSSet.{u}) {g : FinPt ⥤ PtSSet.{u}} (φ : f ⟶ g) :
    matchAct n f ⟶ matchAct n g :=
  actMap ((cskLT n).map ((resLT n).map φ)) n

lemma latchMap_naturality {A B : FinPt ⥤ PtSSet.{u}} (φ : A ⟶ B) :
    latchFunctor n A φ ≫ latchMap n B = latchMap n A ≫ actMap φ n := by
  apply Action.Hom.ext
  exact congrArg (fun ψ => NatTrans.app ψ (FinPt.of n)) ((skAdj.{u} n).counit.naturality φ)

lemma matchMap_naturality {A B : FinPt ⥤ PtSSet.{u}} (φ : A ⟶ B) :
    actMap φ n ≫ matchMap n B = matchMap n A ≫ matchFunctor n A φ := by
  apply Action.Hom.ext
  exact congrArg (fun ψ => NatTrans.app ψ (FinPt.of n)) ((cskAdj.{u} n).unit.naturality φ)

/-! #### Component formulas -/

/-- The latching cocone leg at an incoming `i : k₊ → n₊`, `k < n`. -/
noncomputable def latchι (A : FinPt ⥤ PtSSet.{u}) (i : CostructuredArrow (incl n) (FinPt.of n)) :
    A.obj i.left.obj ⟶ latchObj n A :=
  ((skAdj.{u} n).unit.app ((resLT n).obj A)).app i.left ≫ (latchDiag n A).map i.hom

/-- The matching cone leg at an outgoing `p : n₊ → l₊`, `l < n`. -/
noncomputable def matchπ (A : FinPt ⥤ PtSSet.{u}) (p : StructuredArrow (FinPt.of n) (incl n)) :
    matchObj n A ⟶ A.obj p.right.obj :=
  (matchDiag n A).map p.hom ≫ ((cskAdj.{u} n).counit.app ((resLT n).obj A)).app p.right

/-- The latching map restricted along an incoming map `i` is `A(i)`. -/
@[reassoc]
lemma latchι_latchMap (A : FinPt ⥤ PtSSet.{u})
    (i : CostructuredArrow (incl n) (FinPt.of n)) :
    latchι n A i ≫ (latchMap n A).hom = A.map i.hom := by
  have h1 : ((skAdj.{u} n).unit.app ((resLT n).obj A)).app i.left ≫
      ((skAdj.{u} n).counit.app A).app ((incl n).obj i.left) = 𝟙 _ := by
    have := (skAdj.{u} n).right_triangle_components A
    exact congrArg (fun ψ => NatTrans.app ψ i.left) this
  have h2 := (latchNat n A).naturality i.hom
  change (((skAdj.{u} n).unit.app ((resLT n).obj A)).app i.left ≫ (latchDiag n A).map i.hom) ≫
    (latchNat n A).app (FinPt.of n) = A.map i.hom
  rw [Category.assoc, h2, ← Category.assoc]
  erw [h1]
  exact Category.id_comp _

/-- The matching map followed by projection at an outgoing map `p` is `A(p)`. -/
lemma matchMap_matchπ (A : FinPt ⥤ PtSSet.{u})
    (p : StructuredArrow (FinPt.of n) (incl n)) :
    (matchMap n A).hom ≫ matchπ n A p = A.map p.hom := by
  have h1 : ((cskAdj.{u} n).unit.app A).app ((incl n).obj p.right) ≫
      ((cskAdj.{u} n).counit.app ((resLT n).obj A)).app p.right = 𝟙 _ := by
    have := (cskAdj.{u} n).left_triangle_components A
    exact congrArg (fun ψ => NatTrans.app ψ p.right) this
  have h2 := (matchNat n A).naturality p.hom
  change (matchNat n A).app (FinPt.of n) ≫ ((matchDiag n A).map p.hom ≫
    ((cskAdj.{u} n).counit.app ((resLT n).obj A)).app p.right) = A.map p.hom
  rw [← Category.assoc, ← h2, Category.assoc]
  erw [h1]
  exact Category.comp_id _

/-- The canonical map `L_n A → M_n A` at incoming `i` and outgoing `p` is `A(p ∘ i)`. -/
lemma latchToMatch_component (A : FinPt ⥤ PtSSet.{u})
    (i : CostructuredArrow (incl n) (FinPt.of n)) (p : StructuredArrow (FinPt.of n) (incl n)) :
    latchι n A i ≫ (latchToMatch n A).hom ≫ matchπ n A p = A.map (i.hom ≫ p.hom) := by
  change latchι n A i ≫ (latchMap n A).hom ≫ ((matchMap n A).hom ≫ matchπ n A p) = _
  rw [matchMap_matchπ, latchι_latchMap_assoc, Functor.map_comp]

/-- The latching cocone legs are jointly epimorphic (they form a colimit cocone). -/
lemma latch_hom_ext (A : FinPt ⥤ PtSSet.{u}) {Z : PtSSet.{u}} {g h : latchObj n A ⟶ Z}
    (w : ∀ i, latchι n A i ≫ g = latchι n A i ≫ h) : g = h :=
  ((incl n).isPointwiseLeftKanExtensionLeftKanExtensionUnit ((resLT n).obj A)
    (FinPt.of n)).hom_ext fun i => by
      have h := w i
      simp only [latchι, Functor.lanAdjunction_unit] at h
      exact h

/-- The matching cone legs are jointly monomorphic (they form a limit cone). -/
lemma match_hom_ext (A : FinPt ⥤ PtSSet.{u}) {Z : PtSSet.{u}} {g h : Z ⟶ matchObj n A}
    (w : ∀ p, g ≫ matchπ n A p = h ≫ matchπ n A p) : g = h :=
  ((incl n).isPointwiseRightKanExtensionRanCounit ((resLT n).obj A)
    (FinPt.of n)).hom_ext fun p => by
      have h := w p
      simp only [matchπ, Functor.ranAdjunction_counit] at h
      exact h

/-! #### Rank zero -/

lemma latchObj_zero_subsingleton (A : FinPt ⥤ PtSSet.{u}) (K : SimplexCategoryᵒᵖ) :
    Subsingleton ((latchObj 0 A).obj K) :=
  subsingleton_of_isColimit_empty
    ((incl 0).isPointwiseLeftKanExtensionLeftKanExtensionUnit ((resLT 0).obj A) (FinPt.of 0)) K

lemma matchObj_zero_subsingleton (A : FinPt ⥤ PtSSet.{u}) (K : SimplexCategoryᵒᵖ) :
    Subsingleton ((matchObj 0 A).obj K) :=
  subsingleton_of_isLimit_empty
    ((incl 0).isPointwiseRightKanExtensionRanCounit ((resLT 0).obj A) (FinPt.of 0)) K

/-! ### Relative latching and matching arrows -/

section Relative

variable {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B)

/-- The source `A(n₊) ⨿_{L_n A} L_n B` of `λ_n(f)`. -/
noncomputable abbrev relLatchSrc : PtSSet.{u} :=
  pushout (latchMap n A).hom (latchFunctor n A f).hom

/-- `λ_n(f) : A(n₊) ⨿_{L_n A} L_n B → B(n₊)`. -/
noncomputable def relLatch : relLatchSrc n f ⟶ B.obj (FinPt.of n) :=
  pushout.desc (f.app (FinPt.of n)) (latchMap n B).hom
    (congrArg Action.Hom.hom (latchMap_naturality n f)).symm

@[reassoc (attr := simp)]
lemma inl_relLatch : pushout.inl _ _ ≫ relLatch n f = f.app (FinPt.of n) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_relLatch : pushout.inr _ _ ≫ relLatch n f = (latchMap n B).hom :=
  pushout.inr_desc _ _ _

/-- The `Σₙ` action on the source of `λ_n(f)`, induced on the pushout. -/
noncomputable def relLatchSrcρ (σ : Sym n) : relLatchSrc n f ⟶ relLatchSrc n f :=
  pushout.map _ _ _ _ ((actOf A n).ρ σ).asHom ((latchAct n B).ρ σ).asHom ((latchAct n A).ρ σ).asHom
    ((latchMap n A).comm σ).symm ((latchFunctor n A f).comm σ).symm

/-- `λ_n(f)` is `Σₙ`-equivariant. -/
lemma relLatch_equivariant (σ : Sym n) :
    relLatchSrcρ n f σ ≫ relLatch n f = relLatch n f ≫ ((actOf B n).ρ σ).asHom := by
  apply pushout.hom_ext
  · simp only [relLatchSrcρ, pushout.inl_desc_assoc, inl_relLatch, inl_relLatch_assoc,
      Category.assoc, pushout.map]
    exact f.naturality σ.asIso.hom
  · simp only [relLatchSrcρ, pushout.inr_desc_assoc, inr_relLatch, inr_relLatch_assoc,
      Category.assoc, pushout.map]
    exact (latchMap n B).comm σ

/-- The target `B(n₊) ×_{M_n B} M_n A` of `μ_n(f)`. -/
noncomputable abbrev relMatchTgt : PtSSet.{u} :=
  pullback (matchMap n B).hom (matchFunctor n A f).hom

/-- `μ_n(f) : A(n₊) → B(n₊) ×_{M_n B} M_n A`. -/
noncomputable def relMatch : A.obj (FinPt.of n) ⟶ relMatchTgt n f :=
  pullback.lift (f.app (FinPt.of n)) (matchMap n A).hom
    (congrArg Action.Hom.hom (matchMap_naturality n f))

@[reassoc (attr := simp)]
lemma relMatch_fst : relMatch n f ≫ pullback.fst _ _ = f.app (FinPt.of n) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma relMatch_snd : relMatch n f ≫ pullback.snd _ _ = (matchMap n A).hom :=
  pullback.lift_snd _ _ _

/-- The `Σₙ` action on the target of `μ_n(f)`, induced on the pullback. -/
noncomputable def relMatchTgtρ (σ : Sym n) : relMatchTgt n f ⟶ relMatchTgt n f :=
  pullback.map _ _ _ _ ((actOf B n).ρ σ).asHom ((matchAct n A).ρ σ).asHom ((matchAct n B).ρ σ).asHom
    ((matchMap n B).comm σ).symm ((matchFunctor n A f).comm σ).symm

/-- `μ_n(f)` is `Σₙ`-equivariant. -/
lemma relMatch_equivariant (σ : Sym n) :
    ((actOf A n).ρ σ).asHom ≫ relMatch n f = relMatch n f ≫ relMatchTgtρ n f σ := by
  apply pullback.hom_ext
  · simp only [relMatchTgtρ, Category.assoc, pullback.lift_fst, relMatch_fst, relMatch_fst_assoc,
      pullback.map]
    exact f.naturality σ.asIso.hom
  · simp only [relMatchTgtρ, Category.assoc, pullback.lift_snd, relMatch_snd, relMatch_snd_assoc,
      pullback.map]
    exact (matchMap n A).comm σ

end Relative

/-! ### Pointed group cofibrations and the three BF classes -/

/-- A map `X → Y` of pointed simplicial sets with `G`-action on `Y` is a *pointed
`G`-cofibration* if it is a monomorphism and `G` acts freely on the simplices of `Y` off its
image. -/
def IsPtGCof {G : Type} [Group G] {X : PtSSet.{u}} (Y : Action PtSSet.{u} G) (i : X ⟶ Y.V) :
    Prop :=
  Mono i ∧ ∀ (K : SimplexCategoryᵒᵖ) (y : Y.V.obj K), y ∉ Set.range (i.app K).toFun →
    ∀ g : G, ((Y.ρ g).asHom.app K).toFun y = y → g = 1

/-- BF-cofibrations: every positive-rank `λ_n(f)` is an equivariant mono with free `Σₙ`
action off its image. -/
def BFCof : MorphismProperty GammaSpace.{u} := fun _ B f =>
  ∀ n : ℕ, 1 ≤ n → IsPtGCof (actOf B.obj n) (relLatch n f.hom)

/-- BF-fibrations: every `μ_n(f)` is an underlying Kan fibration. -/
def BFFib : MorphismProperty GammaSpace.{u} := fun _ _ f =>
  ∀ n : ℕ, PointedSimplicialSetModel.PointedModel.fibP (relMatch n f.hom)

/-- Weak maps: every value is a Kan–Quillen weak equivalence. -/
def BFWeak : MorphismProperty GammaSpace.{u} := fun _ _ f =>
  ∀ X : FinPt, PointedSimplicialSetModel.PointedModel.weP (f.hom.app X)

/-- Specialness is the retained Segal condition. -/
abbrev IsSpecialGamma (A : GammaSpace.{u}) : Prop := A.IsSpecial

end StableAdams.SectionedFibrationClassification.BFGamma
