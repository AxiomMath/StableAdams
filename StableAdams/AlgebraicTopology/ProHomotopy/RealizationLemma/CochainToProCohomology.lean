module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.SimplicialCochainNaturality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From concrete cochains to `ConstCoh.ProCohIso`

* `concHEquivHdual_naturality_zero`, `concHEquivConstCoh_naturality_zero`: the degree-`0` naturality
  of the identification `Hⁿ(S_• → k) ≃+ ConstCoh.H k S n` (degree `n + 1` is
  `concHEquivConstCoh_naturality`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.ArithmeticFractureSquare.FieldDuality

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {k : Type} [Field k]

/-- **Degree-`0` naturality of `concHEquivHdual`.** -/
theorem concHEquivHdual_naturality_zero {C D : ChainComplex (ModuleCat.{0} k) ℕ} (f : C ⟶ D)
    {A A' : ℕ → Type} [∀ m, AddCommGroup (A m)] [∀ m, AddCommGroup (A' m)]
    (d : ∀ m, A m →+ A (m + 1)) (d' : ∀ m, A' m →+ A' (m + 1))
    (eD : ∀ m, Cochain (k := k) (D.X m) ≃+ A m)
    (heD : ∀ m φ, eD (m + 1) (pull (dIn D m) φ) = d m (eD m φ))
    (eC : ∀ m, Cochain (k := k) (C.X m) ≃+ A' m)
    (heC : ∀ m φ, eC (m + 1) (pull (dIn C m) φ) = d' m (eC m φ))
    (g : ∀ m, A m →+ A' m) (hg : ∀ m x, g (m + 1) (d m x) = d' m (g m x))
    (hf : ∀ m φ, eC m (pull (f.f m).hom φ) = g m (eD m φ)) (x : (d 0).ker) :
    concHEquivHdual C d' eC heC 0 (Resolution.kerMap g hg 0 x) =
      Hdualmap f 0 (concHEquivHdual D d eD heD 0 x) := by
  change (Submodule.Quotient.mk _ : Hdual C 0) = (Submodule.Quotient.mk _ : Hdual C 0)
  congr 1
  apply Subtype.ext
  apply (eC 0).injective
  change eC 0 ((eC 0).symm (g 0 x.1)) = eC 0 (pull (f.f 0).hom ((eD 0).symm x.1))
  rw [AddEquiv.apply_symm_apply, hf, AddEquiv.apply_symm_apply]

/-- **Degree-`0` naturality of `concHEquivConstCoh`.** -/
theorem concHEquivConstCoh_naturality_zero {S' S : SSet.{0}} (h : S' ⟶ S)
    (x : (simpD k S 0).ker) :
    concHEquivConstCoh k S' 0
        (Resolution.kerMap (A := fun m => S _⦋m⦌ → k) (A' := fun m => S' _⦋m⦌ → k)
          (d := simpD k S) (d' := simpD k S') (fun m => precompK k (h.app _))
          (simpD_naturality k h) 0 x) =
      ConstCoh.Hmap k h 0 (concHEquivConstCoh k S 0 x) :=
  concHEquivHdual_naturality_zero (SSet.chainComplexMap h (ModuleCat.of k k)) _ _ _
    (cochainFunEquiv_pull k S) _ (cochainFunEquiv_pull k S') _ (simpD_naturality k h)
    (cochainFunEquiv_map k h) x

/-! ### Quotients of concrete cocycles -/

section quot

variable {A : ℕ → Type} [∀ m, AddCommGroup (A m)] (d : ∀ m, A m →+ A (m + 1))

lemma concH_mk_eq_iff {m : ℕ} (a b : (d (m + 1)).ker) :
    (QuotientAddGroup.mk a : (d (m + 1)).ker ⧸ (d m).range.addSubgroupOf (d (m + 1)).ker) =
      QuotientAddGroup.mk b ↔ ∃ z, (b : A (m + 1)) = a + d m z := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz]; simp⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by simp [hz]⟩

lemma concH_mk_eq_zero_iff {m : ℕ} (a : (d (m + 1)).ker) :
    (QuotientAddGroup.mk a : (d (m + 1)).ker ⧸ (d m).range.addSubgroupOf (d (m + 1)).ker) = 0 ↔
      ∃ z, (a : A (m + 1)) = d m z := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩

end quot

/-! ### Germ statements for diagrams of simplicial sets -/

section germ

variable (k) {J : Type*} [Category J] {F G : J ⥤ SSet.{0}} (α : F ⟶ G)

/-- Concrete germ surjectivity in degree `0`. -/
def GermSurj0 : Prop := ∀ (j : J) (φ : (F.obj j) _⦋0⦌ → k), simpD k _ 0 φ = 0 →
  ∃ (j' : J) (f : j' ⟶ j) (ϑ : (G.obj j') _⦋0⦌ → k), simpD k _ 0 ϑ = 0 ∧
    precompK k ((F.map f).app _) φ = precompK k ((α.app j').app _) ϑ

/-- Concrete germ surjectivity in degree `m + 1`. -/
def GermSurjS (m : ℕ) : Prop := ∀ (j : J) (φ : (F.obj j) _⦋m + 1⦌ → k), simpD k _ (m + 1) φ = 0 →
  ∃ (j' : J) (f : j' ⟶ j) (ϑ : (G.obj j') _⦋m + 1⦌ → k) (ζ : (F.obj j') _⦋m⦌ → k),
    simpD k _ (m + 1) ϑ = 0 ∧
      precompK k ((F.map f).app _) φ = precompK k ((α.app j').app _) ϑ + simpD k _ m ζ

/-- Concrete germ injectivity in degree `0`. -/
def GermInj0 : Prop := ∀ (j : J) (ϑ : (G.obj j) _⦋0⦌ → k), simpD k _ 0 ϑ = 0 →
  precompK k ((α.app j).app _) ϑ = 0 → ∃ (j' : J) (f : j' ⟶ j), precompK k ((G.map f).app _) ϑ = 0

/-- Concrete germ injectivity in degree `m + 1`. -/
def GermInjS (m : ℕ) : Prop := ∀ (j : J) (ϑ : (G.obj j) _⦋m + 1⦌ → k) (ζ : (F.obj j) _⦋m⦌ → k),
  simpD k _ (m + 1) ϑ = 0 → precompK k ((α.app j).app _) ϑ = simpD k _ m ζ →
    ∃ (j' : J) (f : j' ⟶ j) (ϑ' : (G.obj j') _⦋m⦌ → k),
      precompK k ((G.map f).app _) ϑ = simpD k _ m ϑ'

variable {k α}

/-- The class of a positive-degree cocycle in `ConstCoh.H`. -/
abbrev cls {S : SSet.{0}} {m : ℕ} (φ : (simpD k S (m + 1)).ker) : ConstCoh.H k S (m + 1) :=
  concHEquivConstCoh k S (m + 1) (QuotientAddGroup.mk φ)

lemma Hmap_cls {S' S : SSet.{0}} (h : S' ⟶ S) {m : ℕ} (φ : (simpD k S (m + 1)).ker) :
    ConstCoh.Hmap k h (m + 1) (cls φ) =
      cls (Resolution.kerMap (A := fun m => S _⦋m⦌ → k) (A' := fun m => S' _⦋m⦌ → k)
        (d := simpD k S) (d' := simpD k S') (fun m => precompK k (h.app _))
        (simpD_naturality k h) (m + 1) φ) :=
  (concHEquivConstCoh_naturality k h m (QuotientAddGroup.mk φ)).symm

lemma cls_surj {S : SSet.{0}} {m : ℕ} (c : ConstCoh.H k S (m + 1)) :
    ∃ φ : (simpD k S (m + 1)).ker, cls φ = c := by
  obtain ⟨x, rfl⟩ := (concHEquivConstCoh k S (m + 1)).surjective c
  induction x using QuotientAddGroup.induction_on with
  | H φ => exact ⟨φ, rfl⟩

lemma cls_eq_iff {S : SSet.{0}} {m : ℕ} (φ ψ : (simpD k S (m + 1)).ker) :
    cls φ = cls ψ ↔ ∃ z, (ψ : S _⦋m + 1⦌ → k) = φ + simpD k S m z :=
  (concHEquivConstCoh k S (m + 1)).injective.eq_iff.trans (concH_mk_eq_iff (simpD k S) φ ψ)

lemma cls_eq_zero_iff {S : SSet.{0}} {m : ℕ} (φ : (simpD k S (m + 1)).ker) :
    cls φ = 0 ↔ ∃ z, (φ : S _⦋m + 1⦌ → k) = simpD k S m z :=
  (map_eq_zero_iff _ (concHEquivConstCoh k S (m + 1)).injective).trans
    (concH_mk_eq_zero_iff (simpD k S) φ)

/-- The class of a degree-`0` cocycle in `ConstCoh.H`. -/
abbrev cls0 {S : SSet.{0}} (φ : (simpD k S 0).ker) : ConstCoh.H k S 0 :=
  concHEquivConstCoh k S 0 φ

lemma Hmap_cls0 {S' S : SSet.{0}} (h : S' ⟶ S) (φ : (simpD k S 0).ker) :
    ConstCoh.Hmap k h 0 (cls0 φ) =
      cls0 (Resolution.kerMap (A := fun m => S _⦋m⦌ → k) (A' := fun m => S' _⦋m⦌ → k)
        (d := simpD k S) (d' := simpD k S') (fun m => precompK k (h.app _))
        (simpD_naturality k h) 0 φ) :=
  (concHEquivConstCoh_naturality_zero h φ).symm

lemma cls0_surj {S : SSet.{0}} (c : ConstCoh.H k S 0) : ∃ φ : (simpD k S 0).ker, cls0 φ = c :=
  (concHEquivConstCoh k S 0).surjective c

lemma cls0_inj {S : SSet.{0}} {φ ψ : (simpD k S 0).ker} (h : cls0 φ = cls0 ψ) :
    (φ : S _⦋0⦌ → k) = ψ :=
  congrArg Subtype.val ((concHEquivConstCoh k S 0).injective h)

lemma cls0_eq_zero {S : SSet.{0}} {φ : (simpD k S 0).ker} (h : cls0 φ = 0) :
    (φ : S _⦋0⦌ → k) = 0 :=
  congrArg Subtype.val ((map_eq_zero_iff _ (concHEquivConstCoh k S 0).injective).1 h)

lemma cls0_zero {S : SSet.{0}} {φ : (simpD k S 0).ker} (h : (φ : S _⦋0⦌ → k) = 0) :
    cls0 φ = 0 := by
  rw [show φ = 0 from Subtype.ext h]
  exact map_zero _

end germ

end SheafCech

end StableAdams.EtaleHomotopyType
