module

public import StableAdams.Topology.Sheaves.Cohomology.CoresolutionSourceNaturality
public import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegree
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the sheaf/singular comparison under restriction to smaller opens

For opens `V ≤ U`, the identification
`singExtConstCohSucc : Ext^{n+1}(ℤ_U, zSheaf0) ≃+ ConstCoh.H k (Sing U) (n + 1)` intertwines restriction —
precomposition with `ℤ_V ⟶ ℤ_U` on `Ext` — and the singular restriction `ConstCoh.Hmap` along `Sing V ⟶ Sing U`.
Each layer is checked separately: the flasque coresolution (`cohEquivExtSucc_natural`), sections (`secEquiv_restr`),
the identification with `concH`, small cochains, and `concHEquivConstCoh_naturality`.

* `secCocycRes`, `secHRes`, `cohEquivSecH_natural`;
* `concHCongr_natural`, `qRes`, `qSecHEquiv_natural`;
* `singRes`, `qCohEquiv_natural`, `qCohEquiv_symm_natural`;
* **`singExtConstCohSucc_natural`**.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Simplicial Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X : TopCat.{u}}

section sections

variable (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ) {V U : Opens X}
  (h : V ⟶ U)

/-- Restriction of section cocycles. -/
def secCocycRes (m : ℕ) : secCocyc R U m →+ secCocyc R V m where
  toFun z := ⟨(R.X m).obj.map h.op z.1, by
    change ((R.X m).obj.map h.op ≫ (R.d m (m + 1)).hom.app (op V)) z.1 = 0
    rw [NatTrans.naturality]
    change (R.X (m + 1)).obj.map h.op ((R.d m (m + 1)).hom.app (op U) z.1) = 0
    have hz : (R.d m (m + 1)).hom.app (op U) z.1 = 0 := z.2
    rw [hz, map_zero]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- **Restriction on the cohomology of sections.** -/
def secHRes (n : ℕ) : secH R U (n + 1) →+ secH R V (n + 1) :=
  QuotientAddGroup.map _ _ (secCocycRes R h (n + 1)) (by
    rintro ⟨z, hz⟩ ⟨b, hb⟩
    refine ⟨(R.X n).obj.map h.op b, ?_⟩
    change ((R.X n).obj.map h.op ≫ (R.d n (n + 1)).hom.app (op V)) b = (R.X (n + 1)).obj.map h.op z
    rw [NatTrans.naturality]
    change (R.X (n + 1)).obj.map h.op ((R.d n (n + 1)).hom.app (op U) b) = _
    exact congrArg _ hb)

/-- **`Hom(ℤ_U, R^•) ≃ R^•(U)` commutes with restriction.** -/
theorem cohEquivSecH_natural (n : ℕ) (x : CoResolution.cohH R (freeOpen U) (n + 1)) :
    cohEquivSecH R V (n + 1) (CoResolution.cohPre R (freeOpenMap h) (n + 1) x) =
      secHRes R h n (cohEquivSecH R U (n + 1) x) := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    change (QuotientAddGroup.mk (cocycSecEquiv R V (n + 1) (CoResolution.cocycPre (freeOpenMap h) (n + 1) a)) :
        secH R V (n + 1)) = QuotientAddGroup.mk (secCocycRes R h (n + 1) (cocycSecEquiv R U (n + 1) a))
    congr 1
    apply Subtype.ext
    rw [cocycSecEquiv_apply]
    exact secEquiv_restr h _ a.1

lemma secRes_d (m : ℕ) (x : (R.X m).obj.obj (op U)) :
    ((R.X (m + 1)).obj.map h.op).hom (((R.d m (m + 1)).hom.app (op U)).hom x) =
      ((R.d m (m + 1)).hom.app (op V)).hom (((R.X m).obj.map h.op).hom x) := by
  change ((R.d m (m + 1)).hom.app (op U) ≫ (R.X (m + 1)).obj.map h.op) x =
    ((R.X m).obj.map h.op ≫ (R.d m (m + 1)).hom.app (op V)) x
  rw [NatTrans.naturality]

/-- Restriction on section cohomology is the induced map on `concH`. -/
lemma secHRes_eq (n : ℕ) (x : secH R U (n + 1)) :
    secHEquivConcH R V (n + 1) (secHRes R h n x) =
      Resolution.concHMap (fun m => ((R.X m).obj.map h.op).hom) (secRes_d R h) n (secHEquivConcH R U (n + 1) x) := by
  induction x using QuotientAddGroup.induction_on with
  | H z => rfl

end sections

/-- `concHCongr` commutes with induced maps. -/
lemma concHCongr_natural {A A' : ℕ → Type u} [∀ m, AddCommGroup (A m)] [∀ m, AddCommGroup (A' m)]
    {d d' : ∀ m, A m →+ A (m + 1)} {e e' : ∀ m, A' m →+ A' (m + 1)} (h : d = d') (h' : e = e')
    (g : ∀ m, A m →+ A' m) (hg : ∀ m x, g (m + 1) (d m x) = e m (g m x))
    (hg' : ∀ m x, g (m + 1) (d' m x) = e' m (g m x)) (n : ℕ) (x : Resolution.concH A d (n + 1)) :
    concHCongr h' (n + 1) (Resolution.concHMap g hg n x) = Resolution.concHMap g hg' n (concHCongr h (n + 1) x) := by
  subst h; subst h'; rfl

variable (k : Type u) [Field k]

/-- Restriction of `Q^•`, compatibly with `qD`. -/
abbrev qRes {V U : Opens X} (h : V ⟶ U) (m : ℕ) :
    (qPre (X := X) k m).obj (op U) →+ (qPre (X := X) k m).obj (op V) := ((qPre k m).map h.op).hom

lemma qRes_d {V U : Opens X} (h : V ⟶ U) (m : ℕ) (x : (qPre (X := X) k m).obj (op U)) :
    qRes k h (m + 1) ((qD k m).app (op U) x) = (qD k m).app (op V) (qRes k h m x) := by
  have := congrArg (fun φ => φ x) (congrArg ConcreteCategory.hom ((qD (X := X) k m).naturality h.op))
  simp only [ConcreteCategory.comp_apply] at this
  exact this.symm

variable (hX : OpensParaNormal X)

/-- **The identification with `concH` commutes with restriction.** -/
theorem qSecHEquiv_natural {V U : Opens X} (h : V ⟶ U) (n : ℕ) (x : secH (qCx k hX) U (n + 1)) :
    qSecHEquiv k hX V (n + 1) (secHRes (qCx k hX) h n x) =
      Resolution.concHMap (fun m => qRes k h m) (qRes_d k h) n (qSecHEquiv k hX U (n + 1) x) := by
  change concHCongr _ (n + 1) (secHEquivConcH (qCx k hX) V (n + 1) (secHRes (qCx k hX) h n x)) =
    Resolution.concHMap (fun m => qRes k h m) (qRes_d k h) n
      (concHCongr _ (n + 1) (secHEquivConcH (qCx k hX) U (n + 1) x))
  rw [secHRes_eq]
  exact concHCongr_natural (A := fun m => (qPre (X := X) k m).obj (op U))
    (A' := fun m => (qPre (X := X) k m).obj (op V))
    (d := fun m => (((qCx k hX).d m (m + 1)).hom.app (op U)).hom)
    (e := fun m => (((qCx k hX).d m (m + 1)).hom.app (op V)).hom)
    (funext fun m => congrArg AddCommGrpCat.Hom.hom (qCx_d_app k hX U m))
    (funext fun m => congrArg AddCommGrpCat.Hom.hom (qCx_d_app k hX V m)) (fun m => qRes k h m)
    (secRes_d (qCx k hX) h) (qRes_d k h) n _

/-- Restriction of singular cochains. -/
abbrev singRes {V U : Opens X} (h : V ⟶ U) (m : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of U)) _⦋m⦌ → k) →+ ((TopCat.toSSet.obj (TopCat.of V)) _⦋m⦌ → k) :=
  precompK k ((TopCat.toSSet.map (inclOp h)).app _)

/-- **The small-cochain identification commutes with restriction.** -/
theorem qCohEquiv_natural {V U : Opens X} (h : V ⟶ U) (n : ℕ)
    (y : Resolution.concH (fun m => (TopCat.toSSet.obj (TopCat.of U)) _⦋m⦌ → k)
      (simpD k (TopCat.toSSet.obj (TopCat.of U))) (n + 1)) :
    qCohEquiv k V n (Resolution.concHMap (singRes k h) (simpD_naturality k (TopCat.toSSet.map (inclOp h))) n y) =
      Resolution.concHMap (fun m => qRes k h m) (qRes_d k h) n (qCohEquiv k U n y) := by
  induction y using QuotientAddGroup.induction_on with
  | H z => rfl

theorem qCohEquiv_symm_natural {V U : Opens X} (h : V ⟶ U) (n : ℕ)
    (y : Resolution.concH (fun m => (qPre (X := X) k m).obj (op U)) (fun m => ((qD k m).app (op U)).hom) (n + 1)) :
    (qCohEquiv k V n).symm (Resolution.concHMap (fun m => qRes k h m) (qRes_d k h) n y) =
      Resolution.concHMap (singRes k h) (simpD_naturality k (TopCat.toSSet.map (inclOp h))) n
        ((qCohEquiv k U n).symm y) := by
  apply (qCohEquiv k V n).injective
  rw [AddEquiv.apply_symm_apply, qCohEquiv_natural, AddEquiv.apply_symm_apply]

variable (hloc : ∀ (n : ℕ) (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0)

include hloc in
/-- **Naturality of the sheaf/singular comparison under restriction.** -/
theorem singExtConstCohSucc_natural {V U : Opens X} (h : V ⟶ U) (n : ℕ)
    (x : Ext.{u} (freeOpen U) (zSheaf0 k hX) (n + 1)) :
    singExtConstCohSucc k hX hloc V n ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _)) =
      ConstCoh.Hmap k (TopCat.toSSet.map (inclOp h)) (n + 1) (singExtConstCohSucc k hX hloc U n x) := by
  have hacyc : ∀ (W : Opens X) (p q : ℕ) (y : Ext.{u} (freeOpen W) ((qCx k hX).X p) (q + 1)), y = 0 :=
    fun W p q y => @ext_succ_eq_zero_of_isFlasque X W q ((qCx k hX).X p) (isFlasque_qSheaf k hX p) y
  have hA : (singExtEquivSucc k hX hloc V n).symm ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _)) =
      CoResolution.cohPre (qCx k hX) (freeOpenMap h) (n + 1) ((singExtEquivSucc k hX hloc U n).symm x) := by
    apply (singExtEquivSucc k hX hloc V n).injective
    rw [AddEquiv.apply_symm_apply]
    have := CoResolution.cohEquivExtSucc_natural (freeOpenMap h) (mono_kIncl k hX) (kIncl_exact k hX)
      (qCx_exact k hX hloc) (hacyc U) (hacyc V) n ((singExtEquivSucc k hX hloc U n).symm x)
    refine Eq.trans ?_ this.symm
    exact congrArg (CoResolution.pre (freeOpenMap h)) ((singExtEquivSucc k hX hloc U n).apply_symm_apply x).symm
  change concHEquivConstCoh k _ (n + 1) ((qCohEquiv k V n).symm (qSecHEquiv k hX V (n + 1)
      (cohEquivSecH (qCx k hX) V (n + 1) ((singExtEquivSucc k hX hloc V n).symm
        ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _)))))) =
    ConstCoh.Hmap k _ (n + 1) (concHEquivConstCoh k _ (n + 1) ((qCohEquiv k U n).symm (qSecHEquiv k hX U (n + 1)
      (cohEquivSecH (qCx k hX) U (n + 1) ((singExtEquivSucc k hX hloc U n).symm x)))))
  rw [hA, cohEquivSecH_natural, qSecHEquiv_natural, qCohEquiv_symm_natural, ← concHEquivConstCoh_naturality]

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
