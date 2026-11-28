/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Cohomology.Pullback
public import StableAdams.Algebra.Homology.DerivedCategory.Ext.CoresolutionNaturality
public import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegree
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegreeRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the sheaf/singular comparison along continuous maps

The comparison `singExtConstCohSucc : Ext^{n+1}(ℤ_U, zSheaf0) ≃+ H^{n+1}(Sing U; k)` is natural for
inclusions of opens (`singExtConstCohSucc_natural`). Here it is made natural for an arbitrary continuous
`g : X ⟶ Y`, with the class on `X` given by the inverse image `g^*` (`extPull`).

* `restrMap g U : g⁻¹U ⟶ U`; `singPull`: pullback of singular cochains along it;
* `singPull_locZero`: locally zero cochains pull back to locally zero cochains;
* **`qPull g m : Q^m_Y ⟶ g_* Q^m_X`**, compatible with the coboundaries (`qPull_qD`), as sheaf maps `qSheafPull`;
* `qAdj g m : g^* Q^m_Y ⟶ Q^m_X` (adjoint) and `zPull g : g^* zSheaf0_Y ⟶ zSheaf0_X`, forming the `FunMap` `qFunMap g`;
* `secEquiv_qAdj`: on sections over `g⁻¹U`, the cocycle map of `qFunMap` is `qPull` over `U`;
* **`singExtConstCohSucc_pull`**: the square
  `Ext^{n+1}(ℤ_U, zSheaf0_Y) ⟶ Ext^{n+1}(ℤ_{g⁻¹U}, zSheaf0_X)` (`x ↦ ε^* (zPull)_* g^*(x)`) over
  `H^{n+1}(Sing U) ⟶ H^{n+1}(Sing g⁻¹U)` (`Hmap` of `restrMap`) commutes.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Simplicial Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {X Y : TopCat.{0}} (g : X ⟶ Y) (k : Type) [Field k]

/-- The restriction `g⁻¹U ⟶ U` of `g`. -/
def restrMap (U : Opens Y) : TopCat.of ((Opens.map g).obj U) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x => ⟨g x.1, x.2⟩, (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma restrMap_incl {V U : Opens Y} (h : V ⟶ U) :
    inclOp (homOfLE ((Opens.map g).monotone (leOfHom h))) ≫ restrMap g U = restrMap g V ≫ inclOp h := rfl

/-- Pullback of singular cochains along `g⁻¹U ⟶ U`. -/
abbrev singPull (U : Opens Y) (m : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of U)) _⦋m⦌ → k) →+
      ((TopCat.toSSet.obj (TopCat.of ((Opens.map g).obj U))) _⦋m⦌ → k) :=
  precompK k ((TopCat.toSSet.map (restrMap g U)).app _)

lemma singPull_res {V U : Opens Y} (h : V ⟶ U) (m : ℕ) (c : (cochPre (X := Y) k m).obj (op U)) :
    (cochPre (X := X) k m).map (homOfLE ((Opens.map g).monotone (leOfHom h))).op (singPull g k U m c) =
      singPull g k V m ((cochPre (X := Y) k m).map h.op c) := rfl

/-- **Locally zero cochains pull back to locally zero cochains.** -/
lemma singPull_locZero (U : Opens Y) (m : ℕ) {c : (cochPre (X := Y) k m).obj (op U)} (hc : c ∈ locZero k m U) :
    singPull g k U m c ∈ locZero k m ((Opens.map g).obj U) := by
  intro x hx
  obtain ⟨W, h, hgx, e⟩ := hc (g x) hx
  refine ⟨(Opens.map g).obj W, homOfLE ((Opens.map g).monotone (leOfHom h)), hgx, ?_⟩
  rw [singPull_res, e]
  exact map_zero (singPull g k W m)

/-- The pullback on `Qᵐ` over an open. -/
def qPullApp (U : Opens Y) (m : ℕ) :
    (qPre (X := Y) k m).obj (op U) →+ (qPre (X := X) k m).obj (op ((Opens.map g).obj U)) :=
  QuotientAddGroup.map _ _ (singPull g k U m) (fun _ hc => singPull_locZero g k U m hc)

/-- **The pullback `Qᵐ_Y ⟶ g_* Qᵐ_X`** of presheaves. -/
def qPull (m : ℕ) : qPre (X := Y) k m ⟶ (Opens.map g).op ⋙ qPre (X := X) k m where
  app U := AddCommGrpCat.ofHom (qPullApp g k U.unop m)
  naturality {U V} i := by
    ext q
    induction q using QuotientAddGroup.induction_on with
    | H c => rfl

lemma qPull_app (U : Opens Y) (m : ℕ) (c : (cochPre (X := Y) k m).obj (op U)) :
    (qPull g k m).app (op U) (QuotientAddGroup.mk c) = QuotientAddGroup.mk (singPull g k U m c) := rfl

/-- **The pullback commutes with the coboundaries.** -/
lemma qPull_qD (m : ℕ) :
    qPull g k m ≫ Functor.whiskerLeft (Opens.map g).op (qD (X := X) k m) = qD (X := Y) k m ≫ qPull g k (m + 1) := by
  ext U q
  induction q using QuotientAddGroup.induction_on with
  | H c =>
    change (QuotientAddGroup.mk (simpD k _ m (singPull g k U.unop m c)) : _ ⧸ _) =
      QuotientAddGroup.mk (singPull g k U.unop (m + 1) (simpD k _ m c))
    exact congrArg QuotientAddGroup.mk (simpD_naturality k (TopCat.toSSet.map (restrMap g U.unop)) m c).symm

variable (hX : OpensParaNormal X) (hY : OpensParaNormal Y)

/-- The pullback as a map of sheaves `Qᵐ_Y ⟶ g_* Qᵐ_X`. -/
def qSheafPull (m : ℕ) : (qCx k hY).X m ⟶ (oPush g).obj ((qCx k hX).X m) := ⟨qPull g k m⟩

lemma qSheafPull_d (m : ℕ) :
    qSheafPull g k hX hY m ≫ (oPush g).map ((qCx k hX).d m (m + 1)) =
      (qCx k hY).d m (m + 1) ≫ qSheafPull g k hX hY (m + 1) := by
  rw [qCx_d, qCx_d]
  ext1
  exact qPull_qD g k m

/-- **The adjoint pullback `g^* Qᵐ_Y ⟶ Qᵐ_X`.** -/
def qAdj (m : ℕ) : (oPull g).obj ((qCx k hY).X m) ⟶ (qCx k hX).X m :=
  ((oAdj g).homEquiv _ _).symm (qSheafPull g k hX hY m)

lemma qAdj_d (m : ℕ) :
    (oPull g).map ((qCx k hY).d m (m + 1)) ≫ qAdj g k hX hY (m + 1) = qAdj g k hX hY m ≫ (qCx k hX).d m (m + 1) := by
  apply ((oAdj g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, qAdj, qAdj,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, qSheafPull_d]

/-- **The pullback of the singular 0-cocycle sheaves** `g^* zSheaf0_Y ⟶ zSheaf0_X`. -/
def zPull : (oPull g).obj (zSheaf0 k hY) ⟶ zSheaf0 k hX :=
  kernel.lift (qSheafD k hX 0) ((oPull g).map (kIncl k hY) ≫ qAdj g k hX hY 0) (by
    have h : ((oPull g).map (kIncl k hY) ≫ qAdj g k hX hY 0) ≫ (qCx k hX).d 0 1 = 0 := by
      rw [Category.assoc, ← qAdj_d, ← Category.assoc, ← Functor.map_comp, kIncl_d, Functor.map_zero, zero_comp]
    rw [qCx_d] at h
    exact h)

lemma zPull_kIncl : zPull g k hX hY ≫ kIncl k hX = (oPull g).map (kIncl k hY) ≫ qAdj g k hX hY 0 :=
  kernel.lift_ι _ _ _

/-- **The singular cochain resolutions as a map of coresolutions across `g^*`.** -/
def qFunMap : CoResFun.FunMap (oPull g) (qCx k hY) (qCx k hX) (kIncl k hY) (kIncl k hX) where
  φ := qAdj g k hX hY
  hφ := qAdj_d g k hX hY
  ψ := zPull g k hX hY
  hψ := zPull_kIncl g k hX hY

/-- `qPullApp` on the sections of the complexes. -/
abbrev qPullAppX (U : Opens Y) (m : ℕ) :
    ((qCx k hY).X m).obj.obj (op U) →+ ((qCx k hX).X m).obj.obj (op ((Opens.map g).obj U)) :=
  qPullApp g k U m

/-- **On sections, the cocycle map of `qFunMap` is the pullback `qPull`.** -/
lemma secEquiv_qAdj (U : Opens Y) (m : ℕ) (a : freeOpen U ⟶ (qCx k hY).X m) :
    secEquiv ((Opens.map g).obj U) ((qCx k hX).X m)
        ((freePullOpenIso g U).inv ≫ (oPull g).map a ≫ qAdj g k hX hY m) =
      qPullAppX g k hX hY U m (secEquiv U ((qCx k hY).X m) a) := by
  rw [freePullOpenIso_inv_comp, secEquiv_freePullOpenEquiv, Adjunction.homEquiv_naturality_left, qAdj,
    Equiv.apply_symm_apply, secEquiv_comp]
  rfl

lemma qPullApp_d (U : Opens Y) (m : ℕ) (x : ((qCx k hY).X m).obj.obj (op U)) :
    qPullAppX g k hX hY U (m + 1) (((qCx k hY).d m (m + 1)).hom.app (op U) x) =
      ((qCx k hX).d m (m + 1)).hom.app (op ((Opens.map g).obj U)) (qPullAppX g k hX hY U m x) := by
  have h := congrArg (fun t => (ConcreteCategory.hom (t.hom.app (op U))) x) (qSheafPull_d g k hX hY m)
  exact h.symm

lemma qPullApp_qD (U : Opens Y) (m : ℕ) (x : (qPre (X := Y) k m).obj (op U)) :
    qPullApp g k U (m + 1) ((qD k m).app (op U) x) = (qD k m).app (op ((Opens.map g).obj U)) (qPullApp g k U m x) := by
  have := congrArg (fun φ => φ x) (congrArg ConcreteCategory.hom
    (congrArg (fun t => NatTrans.app t (op U)) (qPull_qD g k m)))
  exact this.symm

/-- Pullback of section cocycles of `Q^•`. -/
def secCocycPull (U : Opens Y) (m : ℕ) :
    secCocyc (qCx k hY) U m →+ secCocyc (qCx k hX) ((Opens.map g).obj U) m where
  toFun z := ⟨qPullAppX g k hX hY U m z.1, by
    change ((qCx k hX).d m (m + 1)).hom.app _ (qPullAppX g k hX hY U m z.1) = 0
    rw [← qPullApp_d]
    have hz : ((qCx k hY).d m (m + 1)).hom.app (op U) z.1 = 0 := z.2
    rw [hz, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

/-- **Pullback on the cohomology of sections.** -/
def secHPull (U : Opens Y) (n : ℕ) : secH (qCx k hY) U (n + 1) →+ secH (qCx k hX) ((Opens.map g).obj U) (n + 1) :=
  QuotientAddGroup.map _ _ (secCocycPull g k hX hY U (n + 1)) (by
    rintro ⟨z, hz⟩ ⟨b, hb⟩
    refine ⟨qPullAppX g k hX hY U n b, ?_⟩
    change ((qCx k hX).d n (n + 1)).hom.app _ (qPullAppX g k hX hY U n b) = qPullAppX g k hX hY U (n + 1) z
    rw [← qPullApp_d]
    exact congrArg _ hb)

variable (U : Opens Y)

/-- **`Hom(ℤ_U, Q^•) ≃ Q^•(U)` carries the cocycle map of `qFunMap` to the pullback of sections.** -/
theorem cohEquivSecH_pull (n : ℕ) (x : CoResolution.cohH (qCx k hY) (freeOpen U) (n + 1)) :
    cohEquivSecH (qCx k hX) ((Opens.map g).obj U) (n + 1)
        (CoResFun.cohMapF (qFunMap g k hX hY) (freeOpen U) (freeOpen ((Opens.map g).obj U))
          (freePullOpenIso g U).inv (n + 1) x) =
      secHPull g k hX hY U n (cohEquivSecH (qCx k hY) U (n + 1) x) := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    change (QuotientAddGroup.mk (cocycSecEquiv (qCx k hX) _ (n + 1)
        (CoResFun.cocycMapF (qFunMap g k hX hY) (freeOpen U) _ (freePullOpenIso g U).inv (n + 1) a)) :
        secH (qCx k hX) _ (n + 1)) =
      QuotientAddGroup.mk (secCocycPull g k hX hY U (n + 1) (cocycSecEquiv (qCx k hY) U (n + 1) a))
    congr 1
    apply Subtype.ext
    rw [cocycSecEquiv_apply]
    exact secEquiv_qAdj g k hX hY U (n + 1) a.1

lemma secHPull_eq (n : ℕ) (x : secH (qCx k hY) U (n + 1)) :
    secHEquivConcH (qCx k hX) ((Opens.map g).obj U) (n + 1) (secHPull g k hX hY U n x) =
      Resolution.concHMap (fun m => qPullAppX g k hX hY U m) (qPullApp_d g k hX hY U) n
        (secHEquivConcH (qCx k hY) U (n + 1) x) := by
  induction x using QuotientAddGroup.induction_on with
  | H z => rfl

/-- **The identification with `concH` commutes with the pullback.** -/
theorem qSecHEquiv_pull (n : ℕ) (x : secH (qCx k hY) U (n + 1)) :
    qSecHEquiv k hX ((Opens.map g).obj U) (n + 1) (secHPull g k hX hY U n x) =
      Resolution.concHMap (fun m => qPullApp g k U m) (qPullApp_qD g k U) n (qSecHEquiv k hY U (n + 1) x) := by
  change concHCongr _ (n + 1) (secHEquivConcH (qCx k hX) _ (n + 1) (secHPull g k hX hY U n x)) =
    Resolution.concHMap (fun m => qPullApp g k U m) (qPullApp_qD g k U) n
      (concHCongr _ (n + 1) (secHEquivConcH (qCx k hY) U (n + 1) x))
  rw [secHPull_eq]
  exact concHCongr_natural (A := fun m => (qPre (X := Y) k m).obj (op U))
    (A' := fun m => (qPre (X := X) k m).obj (op ((Opens.map g).obj U)))
    (d := fun m => (((qCx k hY).d m (m + 1)).hom.app (op U)).hom)
    (e := fun m => (((qCx k hX).d m (m + 1)).hom.app (op ((Opens.map g).obj U))).hom)
    (funext fun m => congrArg AddCommGrpCat.Hom.hom (qCx_d_app k hY U m))
    (funext fun m => congrArg AddCommGrpCat.Hom.hom (qCx_d_app k hX ((Opens.map g).obj U) m))
    (fun m => qPullApp g k U m) (qPullApp_d g k hX hY U) (qPullApp_qD g k U) n _

/-- **The small-cochain identification commutes with the pullback.** -/
theorem qCohEquiv_pull (n : ℕ)
    (y : Resolution.concH (fun m => (TopCat.toSSet.obj (TopCat.of U)) _⦋m⦌ → k)
      (simpD k (TopCat.toSSet.obj (TopCat.of U))) (n + 1)) :
    qCohEquiv k ((Opens.map g).obj U) n
        (Resolution.concHMap (singPull g k U) (simpD_naturality k (TopCat.toSSet.map (restrMap g U))) n y) =
      Resolution.concHMap (fun m => qPullApp g k U m) (qPullApp_qD g k U) n (qCohEquiv k U n y) := by
  induction y using QuotientAddGroup.induction_on with
  | H z => rfl

theorem qCohEquiv_symm_pull (n : ℕ)
    (y : Resolution.concH (fun m => (qPre (X := Y) k m).obj (op U)) (fun m => ((qD k m).app (op U)).hom) (n + 1)) :
    (qCohEquiv k ((Opens.map g).obj U) n).symm
        (Resolution.concHMap (fun m => qPullApp g k U m) (qPullApp_qD g k U) n y) =
      Resolution.concHMap (singPull g k U) (simpD_naturality k (TopCat.toSSet.map (restrMap g U))) n
        ((qCohEquiv k U n).symm y) := by
  apply (qCohEquiv k ((Opens.map g).obj U) n).injective
  rw [AddEquiv.apply_symm_apply, qCohEquiv_pull, AddEquiv.apply_symm_apply]

variable (hlocX : ∀ (n : ℕ) (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0)
  (hlocY : ∀ (n : ℕ) (y : Y) (O : Opens Y), y ∈ O → ∃ N : Opens Y, y ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0)

/-- The coresolution hypotheses of the singular cochain sheaves. -/
lemma qCoResHyp (Z : TopCat.{0}) (hZ : OpensParaNormal Z)
    (hloc : ∀ (n : ℕ) (x : Z) (O : Opens Z), x ∈ O → ∃ N : Opens Z, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0) :
    CoResFun.CoResHyp (qCx k hZ) (kIncl k hZ) (kIncl_d k hZ) :=
  ⟨mono_kIncl k hZ, kIncl_exact k hZ, qCx_exact k hZ hloc⟩

/-- The transfer of a class on `U` to `g⁻¹U`: `x ↦ ε^* (zPull)_* g^*(x)`. -/
def zTransfer (n : ℕ) (x : Ext.{0} (freeOpen U) (zSheaf0 k hY) n) :
    Ext.{0} (freeOpen ((Opens.map g).obj U)) (zSheaf0 k hX) n :=
  (Ext.mk₀ (freePullOpenIso g U).inv).comp ((x.mapExactFunctor (oPull g)).comp (Ext.mk₀ (zPull g k hX hY))
    (add_zero n)) (zero_add n)

/-! The helpers below keep the kernel from comparing terms that differ only in instance arguments: they are
elaborated without `UnivLE.zero` or over an arbitrary universe, and junctions between additive equivalences are
stated for the equivalences, not for their values. -/

private lemma addEquiv_apply_of_toEquiv {M N P : Type*} [Add M] [Add N] [Add P] (s : M ≃+ P) (e : N ≃+ M)
    (f : N ≃+ P) (h : s.toEquiv = e.toEquiv.symm.trans f.toEquiv) (c : N) : s (e c) = f c :=
  (congrArg (fun E : M ≃ P => E (e c)) h).trans (congrArg f (e.toEquiv.symm_apply_apply c))

private lemma singExtConstCohSucc_apply_aux.{u} {Z : TopCat.{u}} (K : Type u) [Field K] (hZ : OpensParaNormal Z)
    (hloc : ∀ (n : ℕ) (x : Z) (O : Opens Z), x ∈ O → ∃ N : Opens Z, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H K (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0) (W : Opens Z) (n : ℕ)
    (y : Ext.{u} (freeOpen W) (zSheaf0 K hZ) (n + 1)) :
    singExtConstCohSucc K hZ hloc W n y =
      concHEquivConstCoh K _ (n + 1) ((qCohEquiv K W n).symm (qSecHEquiv K hZ W (n + 1)
        (singExtSecEquiv W K hZ hloc (n + 1) y))) := rfl

private lemma singExtSecEquiv_toEquiv_aux.{u} {Z : TopCat.{u}} (K : Type u) [Field K] (hZ : OpensParaNormal Z)
    (hloc : ∀ (n : ℕ) (x : Z) (O : Opens Z), x ∈ O → ∃ N : Opens Z, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H K (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0) (W : Opens Z) (n : ℕ) :
    (singExtSecEquiv W K hZ hloc (n + 1)).toEquiv =
      (singExtEquivSucc K hZ hloc W n).toEquiv.symm.trans (cohEquivSecH (qCx K hZ) W (n + 1)).toEquiv := id rfl

private lemma singExtConstCohSucc_singExtEquivSucc_aux.{u} {Z : TopCat.{u}} (K : Type u) [Field K]
    (hZ : OpensParaNormal Z)
    (hloc : ∀ (n : ℕ) (x : Z) (O : Opens Z), x ∈ O → ∃ N : Opens Z, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H K (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0) (W : Opens Z) (n : ℕ)
    (c : CoResolution.cohH (qCx K hZ) (freeOpen W) (n + 1)) :
    singExtConstCohSucc K hZ hloc W n (singExtEquivSucc K hZ hloc W n c) =
      concHEquivConstCoh K _ (n + 1) ((qCohEquiv K W n).symm (qSecHEquiv K hZ W (n + 1)
        (cohEquivSecH (qCx K hZ) W (n + 1) c))) :=
  (singExtConstCohSucc_apply_aux K hZ hloc W n _).trans
    (congrArg (fun t => concHEquivConstCoh K _ (n + 1) ((qCohEquiv K W n).symm (qSecHEquiv K hZ W (n + 1) t)))
      (addEquiv_apply_of_toEquiv _ _ _ (singExtSecEquiv_toEquiv_aux K hZ hloc W n) c))

private lemma singExtEquivSucc_eq_aux.{u} {Z : TopCat.{u}} (K : Type u) [Field K] (hZ : OpensParaNormal Z)
    (hloc : ∀ (n : ℕ) (x : Z) (O : Opens Z), x ∈ O → ∃ N : Opens Z, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H K (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0) (W : Opens Z) (n : ℕ)
    (hR : CoResFun.CoResHyp (qCx K hZ) (kIncl K hZ) (kIncl_d K hZ))
    (hacyc : ∀ (p q : ℕ) (y : Ext.{u} (freeOpen W) ((qCx K hZ).X p) (q + 1)), y = 0) :
    singExtEquivSucc K hZ hloc W n =
      CoResolution.cohEquivExtSucc (freeOpen W) hR.mono hR.exact₀ hR.exact hacyc n := rfl

attribute [-instance] UnivLE.zero in
private lemma zTransfer_singExtEquivSucc_aux
    (M : CoResFun.FunMap (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
      (D := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (oPull g) (qCx k hY) (qCx k hX)
      (kIncl k hY) (kIncl k hX))
    (hM : M.ψ = zPull g k hX hY)
    (hRY : CoResFun.CoResHyp (qCx k hY) (kIncl k hY) (kIncl_d k hY))
    (hRX : CoResFun.CoResHyp (qCx k hX) (kIncl k hX) (kIncl_d k hX))
    (n : ℕ) (c : CoResolution.cohH (qCx k hY) (freeOpen U) (n + 1))
    (c' : CoResolution.cohH (qCx k hX) (freeOpen ((Opens.map g).obj U)) (n + 1))
    (hc' : c' = CoResFun.cohMapF (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
      (D := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) M (freeOpen U)
      (freeOpen ((Opens.map g).obj U)) (freePullOpenIso g U).inv (n + 1) c) :
    zTransfer g k hX hY U (n + 1) (singExtEquivSucc k hY hlocY U n c) =
      singExtEquivSucc k hX hlocX ((Opens.map g).obj U) n c' := by
  subst hc'
  have hacycY : ∀ (p q : ℕ) (y : Ext.{0} (freeOpen U) ((qCx k hY).X p) (q + 1)), y = 0 :=
    fun p q y => @ext_succ_eq_zero_of_isFlasque Y U q ((qCx k hY).X p) (isFlasque_qSheaf k hY p) y
  have hacycX : ∀ (p q : ℕ) (y : Ext.{0} (freeOpen ((Opens.map g).obj U)) ((qCx k hX).X p) (q + 1)), y = 0 :=
    fun p q y => @ext_succ_eq_zero_of_isFlasque X _ q ((qCx k hX).X p) (isFlasque_qSheaf k hX p) y
  have eY := singExtEquivSucc_eq_aux k hY hlocY U n hRY hacycY
  have eX := singExtEquivSucc_eq_aux k hX hlocX ((Opens.map g).obj U) n hRX hacycX
  have hnat := CoResFun.cohEquivExtSucc_natural_fun (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
    (D := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) M hRY (freeOpen U)
    (freeOpen ((Opens.map g).obj U)) (freePullOpenIso g U).inv hacycY hRX hacycX n c
  rw [hM] at hnat
  have hz : ∀ y : Ext.{0} (freeOpen U) (zSheaf0 k hY) (n + 1), zTransfer g k hX hY U (n + 1) y =
      (Ext.mk₀ (C := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (freePullOpenIso g U).inv).comp
        ((y.mapExactFunctor (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
          (D := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (oPull g)).comp
            (Ext.mk₀ (zPull g k hX hY)) (add_zero (n + 1))) (zero_add (n + 1)) := fun _ => rfl
  exact (congrArg (zTransfer g k hX hY U (n + 1)) (DFunLike.congr_fun eY c)).trans
    ((hz _).trans (hnat.symm.trans (DFunLike.congr_fun eX.symm _)))

include hlocX hlocY in
/-- **Naturality of the sheaf/singular comparison along a continuous map.** -/
theorem singExtConstCohSucc_pull (n : ℕ) (x : Ext.{0} (freeOpen U) (zSheaf0 k hY) (n + 1)) :
    singExtConstCohSucc k hX hlocX ((Opens.map g).obj U) n (zTransfer g k hX hY U (n + 1) x) =
      ConstCoh.Hmap k (TopCat.toSSet.map (restrMap g U)) (n + 1) (singExtConstCohSucc k hY hlocY U n x) := by
  obtain ⟨c, rfl⟩ : ∃ c, singExtEquivSucc k hY hlocY U n c = x :=
    ⟨_, (singExtEquivSucc k hY hlocY U n).apply_symm_apply x⟩
  refine (congrArg (singExtConstCohSucc k hX hlocX ((Opens.map g).obj U) n)
    (zTransfer_singExtEquivSucc_aux g k hX hY U hlocX hlocY (qFunMap g k hX hY) rfl (qCoResHyp k Y hY hlocY)
      (qCoResHyp k X hX hlocX) n c
      (CoResFun.cohMapF (qFunMap g k hX hY) (freeOpen U) (freeOpen ((Opens.map g).obj U))
        (freePullOpenIso g U).inv (n + 1) c) rfl)).trans ?_
  refine (singExtConstCohSucc_singExtEquivSucc_aux k hX hlocX _ n _).trans ?_
  refine Eq.trans ?_ (congrArg (ConstCoh.Hmap k (TopCat.toSSet.map (restrMap g U)) (n + 1))
    (singExtConstCohSucc_singExtEquivSucc_aux k hY hlocY U n c).symm)
  rw [cohEquivSecH_pull, qSecHEquiv_pull, qCohEquiv_symm_pull, ← concHEquivConstCoh_naturality]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
