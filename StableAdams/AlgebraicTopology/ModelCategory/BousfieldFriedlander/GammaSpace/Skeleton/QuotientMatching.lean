module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.QuotientFormula
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.PosetCocellFiltration
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local matching objects of the quotient diagram

For an equivalence relation `ρ` on `n₊` of rank `k = |n₊/ρ| - 1`, the limit of the quotient
diagram over the strictly coarser relations `ρ' > ρ` is the matching object `M_k A`,
compatibly with the canonical map from `A(n₊/ρ) = A(k₊)` and naturally in `A` (`aboveIso`,
`aboveIso_match`, `aboveIso_nat`). Hence the local relative matching map at `ρ` is, up to
isomorphism, `μ_k(f)` (`relMatchP_mem_iff`). The total limit is `csk_{<b}` at `n₊`
(`univIsoQ`).

The proof relabels the record's quotient argument through `ρ`'s least-representative labels:
`Ψ'_ρ : {ρ' > ρ} ⥤ (k₊ → j₊)` is left adjoint to the kernel functor, hence initial.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

noncomputable section

variable {n b : ℕ}

namespace QuotIdx

/-- Descend a pointed map constant on `ρ`-classes, as a pointed map. -/
def descPt (ρ : QuotIdx n b) {j : ℕ} (p : FinPt.of n ⟶ FinPt.of j)
    (_hp : ∀ x y, ρ.1 x y → p.toFun x = p.toFun y) : FinPt.of ρ.rank ⟶ FinPt.of j :=
  ⟨fun i => p.toFun (ρ.qlabel i), by rw [qlabel_zero, p.map_zero]⟩

lemma quot_descPt (ρ : QuotIdx n b) {j : ℕ} (p : FinPt.of n ⟶ FinPt.of j)
    (hp : ∀ x y, ρ.1 x y → p.toFun x = p.toFun y) : ρ.quot ≫ ρ.descPt p hp = p :=
  FinPt.hom_ext fun x => by
    change p.toFun (ρ.qlabel (ρ.classIdx x)) = p.toFun x
    rw [qlabel_classIdx]
    exact hp _ _ (ρ.1.symm' (minRep_rel ρ.1 x))

lemma quot_surjective (ρ : QuotIdx n b) : Function.Surjective ρ.quot.toFun :=
  fun j => ⟨ρ.qlabel j, ρ.classIdx_qlabel j⟩

lemma cancel_quot (ρ : QuotIdx n b) {j : ℕ} {g h : FinPt.of ρ.rank ⟶ FinPt.of j}
    (e : ρ.quot ≫ g = ρ.quot ≫ h) : g = h :=
  FinPt.hom_ext fun i => by
    obtain ⟨x, rfl⟩ := ρ.quot_surjective i
    exact congrArg (fun φ => FinPt.Hom.toFun φ x) e

lemma quot_rel_iff (ρ : QuotIdx n b) (x y : Fin (n + 1)) :
    ρ.quot.toFun x = ρ.quot.toFun y ↔ ρ.1 x y := ρ.classIdx_eq_iff x y

end QuotIdx

open QuotIdx

variable (ρ : QuotIdx n b)

/-- Strictly coarser relations. -/
abbrev AboveR := Sub (above ρ)

lemma le_of_above {ρ' : QuotIdx n b} (h : ρ' ∈ above ρ) : ∀ x y, ρ.1 x y → ρ'.1 x y :=
  (QuotIdx.le_iff ρ ρ').mp (le_of_lt h)

/-- The induced map `n₊/ρ → n₊/ρ'` in least-representative labels. -/
def dmap (ρ' : AboveR ρ) : FinPt.of ρ.rank ⟶ FinPt.of ρ'.1.rank :=
  ρ.descPt ρ'.1.quot (fun x y h => (ρ'.1.quot_rel_iff x y).mpr (le_of_above ρ ρ'.2 x y h))

lemma quot_dmap (ρ' : AboveR ρ) : ρ.quot ≫ dmap ρ ρ' = ρ'.1.quot := ρ.quot_descPt _ _

lemma dmap_surjective (ρ' : AboveR ρ) : Function.Surjective (dmap ρ ρ').toFun := by
  intro j
  obtain ⟨x, hx⟩ := ρ'.1.quot_surjective j
  refine ⟨ρ.quot.toFun x, ?_⟩
  rw [← hx]
  exact congrArg (fun φ => FinPt.Hom.toFun φ x) (quot_dmap ρ ρ')

lemma rank_lt_of_above (ρ' : AboveR ρ) : ρ'.1.rank < ρ.rank := by
  have hs := dmap_surjective ρ ρ'
  have hle := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin] at hle
  rcases Nat.lt_or_ge ρ'.1.rank ρ.rank with h | h
  · exact h
  · exfalso
    have hcard : Fintype.card (Fin (ρ.rank + 1)) = Fintype.card (Fin (ρ'.1.rank + 1)) := by
      simp only [Fintype.card_fin]; omega
    have hbij := (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs, hcard⟩
    have hle' : ρ'.1 ≤ ρ := by
      rw [QuotIdx.le_iff]
      intro x y hxy
      rw [← ρ.quot_rel_iff]
      apply hbij.1
      have e1 := congrArg (fun φ => FinPt.Hom.toFun φ x) (quot_dmap ρ ρ')
      have e2 := congrArg (fun φ => FinPt.Hom.toFun φ y) (quot_dmap ρ ρ')
      simp only [FinPt.comp_toFun, Function.comp_apply] at e1 e2
      rw [e1, e2]
      exact (ρ'.1.quot_rel_iff x y).mpr hxy
    exact absurd hle' (not_le_of_gt ρ'.2)

/-- `Ψ'_ρ(ρ')`. -/
def psiQObj (ρ' : AboveR ρ) : StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank) :=
  StructuredArrow.mk (Y := tobj ρ.rank ρ'.1.rank (rank_lt_of_above ρ ρ')) (dmap ρ ρ')

lemma hom_ext_psiQObj (ρ' : AboveR ρ) {X : StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank)}
    (φ ψ : psiQObj ρ ρ' ⟶ X) : φ = ψ := by
  apply StructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  refine FinPt.hom_ext fun j => ?_
  obtain ⟨i, rfl⟩ := dmap_surjective ρ ρ' j
  have h1 := congrArg (fun g => FinPt.Hom.toFun g i) (StructuredArrow.w φ)
  have h2 := congrArg (fun g => FinPt.Hom.toFun g i) (StructuredArrow.w ψ)
  exact h1.trans h2.symm

lemma dmap_descPt (ρ' : AboveR ρ) {j : ℕ} (p : FinPt.of n ⟶ FinPt.of j)
    (hp : ∀ x y, ρ'.1.1 x y → p.toFun x = p.toFun y) {g : FinPt.of ρ.rank ⟶ FinPt.of j}
    (hg : ρ.quot ≫ g = p) : dmap ρ ρ' ≫ ρ'.1.descPt p hp = g :=
  ρ.cancel_quot (by rw [← Category.assoc, quot_dmap, quot_descPt, hg])

/-- The map of `Ψ'_ρ` for `ρ' ≤ ρ''`. -/
def psiQMap {ρ' ρ'' : AboveR ρ} (h : ρ'.1 ≤ ρ''.1) : psiQObj ρ ρ' ⟶ psiQObj ρ ρ'' :=
  StructuredArrow.homMk (ObjectProperty.homMk (ρ'.1.descPt ρ''.1.quot (fun x y hxy =>
    (ρ''.1.quot_rel_iff x y).mpr ((QuotIdx.le_iff _ _).mp h x y hxy))))
      (dmap_descPt ρ ρ' _ (fun x y hxy =>
        (ρ''.1.quot_rel_iff x y).mpr ((QuotIdx.le_iff _ _).mp h x y hxy)) (quot_dmap ρ ρ''))

/-- `Ψ'_ρ`. -/
def psiQ : AboveR ρ ⥤ StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank) where
  obj := psiQObj ρ
  map g := psiQMap ρ (leOfHom g)
  map_id _ := hom_ext_psiQObj _ _ _ _
  map_comp _ _ := hom_ext_psiQObj _ _ _ _

/-- The kernel relation of `p ∘ quot_ρ`. -/
def kerRel (X : StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank)) : Setoid (Fin (n + 1)) :=
  Setoid.ker (fun x => X.hom.toFun (ρ.quot.toFun x))

lemma kerRel_card (X : StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank)) :
    (reps (kerRel ρ X)).card ≤ X.right.obj.n + 1 :=
  card_reps_ker_le _

lemma kerRel_card_lt (X : StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank)) :
    (reps (kerRel ρ X)).card < (reps ρ.1).card := by
  have h1 := kerRel_card ρ X
  have h2 : X.right.obj.n < ρ.rank := X.right.property
  have h3 := ρ.card_eq
  omega

lemma kerRel_le_b (X : StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank)) :
    (reps (kerRel ρ X)).card ≤ b := by
  have h1 := kerRel_card_lt ρ X
  have h2 := ρ.2
  omega

/-- The kernel of `p ∘ quot_ρ` for an outgoing `p : k₊ → j₊`. -/
def kerT (X : StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank)) : AboveR ρ :=
  ⟨⟨kerRel ρ X, kerRel_le_b ρ X⟩, by
    show ρ < _
    refine lt_of_le_of_ne ?_ ?_
    · rw [QuotIdx.le_iff]
      intro x y hxy
      change X.hom.toFun (ρ.quot.toFun x) = X.hom.toFun (ρ.quot.toFun y)
      rw [(ρ.quot_rel_iff x y).mpr hxy]
    · intro e
      have h := kerRel_card_lt ρ X
      have e' : ρ.1 = kerRel ρ X := congrArg Subtype.val e
      rw [e'] at h
      exact lt_irrefl _ h⟩

lemma kerT_mono {X Y : StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank)} (φ : X ⟶ Y) :
    (kerT ρ X).1 ≤ (kerT ρ Y).1 := by
  rw [QuotIdx.le_iff]
  intro x y hxy
  change Y.hom.toFun (ρ.quot.toFun x) = Y.hom.toFun (ρ.quot.toFun y)
  rw [← StructuredArrow.w φ]
  change φ.right.hom.toFun (X.hom.toFun (ρ.quot.toFun x)) =
    φ.right.hom.toFun (X.hom.toFun (ρ.quot.toFun y))
  rw [Setoid.ker_def.mp hxy]

/-- The kernel functor. -/
def kerTFunctor : StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank) ⥤ AboveR ρ where
  obj := kerT ρ
  map φ := homOfLE (kerT_mono ρ φ)

lemma le_kerT_of_hom {ρ' : AboveR ρ} {X : StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank)}
    (φ : psiQObj ρ ρ' ⟶ X) : ρ'.1 ≤ (kerT ρ X).1 := by
  rw [QuotIdx.le_iff]
  intro x y hxy
  change X.hom.toFun (ρ.quot.toFun x) = X.hom.toFun (ρ.quot.toFun y)
  rw [← StructuredArrow.w φ]
  change φ.right.hom.toFun ((dmap ρ ρ').toFun (ρ.quot.toFun x)) =
    φ.right.hom.toFun ((dmap ρ ρ').toFun (ρ.quot.toFun y))
  have e1 := congrArg (fun g => FinPt.Hom.toFun g x) (quot_dmap ρ ρ')
  have e2 := congrArg (fun g => FinPt.Hom.toFun g y) (quot_dmap ρ ρ')
  simp only [FinPt.comp_toFun, Function.comp_apply] at e1 e2
  rw [e1, e2, (ρ'.1.quot_rel_iff x y).mpr hxy]

/-- The factorization of an outgoing map through a relation below its kernel. -/
def factorQ {ρ' : AboveR ρ} {X : StructuredArrow (FinPt.of ρ.rank) (incl ρ.rank)}
    (h : ρ'.1 ≤ (kerT ρ X).1) : psiQObj ρ ρ' ⟶ X :=
  StructuredArrow.homMk (ObjectProperty.homMk (ρ'.1.descPt (ρ.quot ≫ X.hom)
    (fun x y hxy => (QuotIdx.le_iff _ _).mp h x y hxy)))
      (dmap_descPt ρ ρ' (ρ.quot ≫ X.hom) (fun x y hxy => (QuotIdx.le_iff _ _).mp h x y hxy) rfl)

/-- `Ψ'_ρ` is left adjoint to the kernel functor. -/
def psiQAdj : psiQ ρ ⊣ kerTFunctor ρ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun ρ' X =>
        { toFun := fun φ => homOfLE (le_kerT_of_hom ρ φ)
          invFun := fun h => factorQ ρ (leOfHom h)
          left_inv := fun _ => hom_ext_psiQObj _ _ _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => hom_ext_psiQObj _ _ _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

instance : (psiQ ρ).Initial := Functor.initial_of_adjunction (psiQAdj ρ)

/-! ### The local matching object is `M_k A` -/

variable (A : FinPt ⥤ PtSSet.{u})

/-- The quotient diagram of a full diagram. -/
abbrev QA (n b : ℕ) (A : FinPt ⥤ PtSSet.{u}) : QuotIdx n b ⥤ PtSSet.{u} :=
  quotDiagram n b ((resLT b).obj A)

/-- The quotient diagram of a transformation. -/
def QAmap (n b : ℕ) {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) : QA n b A ⟶ QA n b B :=
  Functor.whiskerLeft (toStrFunctor n b)
    (Functor.whiskerLeft (StructuredArrow.proj (FinPt.of n) (incl b)) ((resLT b).map f))

/-- Componentwise identity comparison. -/
def aboveDiagIso :
    psiQ ρ ⋙ (StructuredArrow.proj (FinPt.of ρ.rank) (incl ρ.rank) ⋙ (resLT ρ.rank).obj A) ≅
      restr (above ρ) (QA n b A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {S S'} g => by
    change A.map _ ≫ 𝟙 _ = 𝟙 _ ≫ A.map _
    rw [Category.comp_id, Category.id_comp]
    rfl)

/-- The matching cone at `ρ`, on `M_k A`. -/
def aboveCone : Cone (restr (above ρ) (QA n b A)) :=
  (Cone.postcompose (aboveDiagIso ρ A).hom).obj
    (((Functor.RightExtension.mk _ ((incl ρ.rank).ranCounit.app
      ((resLT ρ.rank).obj A))).coneAt (FinPt.of ρ.rank)).whisker (psiQ ρ))

lemma aboveCone_pt : (aboveCone ρ A).pt = matchObj ρ.rank A := rfl

lemma aboveCone_π_app (ρ' : AboveR ρ) :
    (aboveCone ρ A).π.app ρ' = matchπ ρ.rank A (psiQObj ρ ρ') := by
  have : (aboveCone ρ A).π.app ρ' = ((Functor.RightExtension.mk _
      ((incl ρ.rank).ranCounit.app ((resLT ρ.rank).obj A))).coneAt
        (FinPt.of ρ.rank)).π.app (psiQObj ρ ρ') := Category.comp_id _
  rw [this, matchπ, Functor.ranAdjunction_counit]
  rfl

/-- The local matching cone is a limit. -/
def isLimitAboveCone : IsLimit (aboveCone ρ A) :=
  (IsLimit.postcomposeHomEquiv (aboveDiagIso ρ A) _).symm
    ((Functor.Initial.isLimitWhiskerEquiv (psiQ ρ) _).symm
      ((incl ρ.rank).isPointwiseRightKanExtensionRanCounit _ (FinPt.of ρ.rank)))

/-- `M_k A ≅ lim_{ρ' > ρ} A(n₊/ρ')`. -/
def aboveIso : matchObj ρ.rank A ≅ limD (above ρ) (QA n b A) :=
  (isLimitAboveCone ρ A).conePointUniqueUpToIso (limit.isLimit _)

@[reassoc]
lemma aboveIso_πD (ρ' : QuotIdx n b) (h : ρ' ∈ above ρ) :
    (aboveIso ρ A).hom ≫ πD (above ρ) (QA n b A) ρ' h = matchπ ρ.rank A (psiQObj ρ ⟨ρ', h⟩) :=
  (IsLimit.conePointUniqueUpToIso_hom_comp _ _ _).trans (aboveCone_π_app ρ A ⟨ρ', h⟩)

lemma aboveIso_match :
    (matchMap ρ.rank A).hom ≫ (aboveIso ρ A).hom = matchP (QA n b A) ρ := by
  apply limD_hom_ext
  intro ρ' h
  rw [Category.assoc, aboveIso_πD]
  erw [matchMap_matchπ, matchP_πD]
  rfl

lemma matchπ_nat (k : ℕ) {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B)
    (p : StructuredArrow (FinPt.of k) (incl k)) :
    (matchFunctor k A f).hom ≫ matchπ k B p = matchπ k A p ≫ f.app p.right.obj := by
  unfold matchπ
  change ((cskLT k).map ((resLT k).map f)).app (FinPt.of k) ≫ (matchDiag k B).map p.hom ≫ _ = _
  rw [← Category.assoc, ← ((cskLT k).map ((resLT k).map f)).naturality, Category.assoc,
    Category.assoc]
  congr 1
  exact congrArg (fun ψ => NatTrans.app ψ p.right)
    ((cskAdj.{u} k).counit.naturality ((resLT k).map f))

lemma aboveIso_nat {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) :
    (matchFunctor ρ.rank A f).hom ≫ (aboveIso ρ B).hom =
      (aboveIso ρ A).hom ≫ limF (above ρ) (QAmap n b f) := by
  apply limD_hom_ext
  intro ρ' h
  rw [Category.assoc, aboveIso_πD, Category.assoc, limF_πD, aboveIso_πD_assoc]
  erw [matchπ_nat]
  rfl

/-- Membership of a pullback-lifted map is invariant under isomorphisms of cospans. -/
lemma mem_lift_iff_of_iso (T' : MorphismProperty PtSSet.{u}) [T'.RespectsIso]
    {Z₁ X₁ Y₁ Z₂ X₂ Y₂ W : PtSSet.{u}}
    (f₁ : X₁ ⟶ Z₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Z₂) (g₂ : Y₂ ⟶ Z₂)
    (eZ : Z₁ ≅ Z₂) (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (hf : f₁ ≫ eZ.hom = eX.hom ≫ f₂) (hg : g₁ ≫ eZ.hom = eY.hom ≫ g₂)
    (a₁ : W ⟶ X₁) (b₁ : W ⟶ Y₁) (w₁ : a₁ ≫ f₁ = b₁ ≫ g₁)
    (a₂ : W ⟶ X₂) (b₂ : W ⟶ Y₂) (w₂ : a₂ ≫ f₂ = b₂ ≫ g₂)
    (ha : a₂ = a₁ ≫ eX.hom) (hb : b₂ = b₁ ≫ eY.hom) :
    T' (pullback.lift a₁ b₁ w₁) ↔ T' (pullback.lift a₂ b₂ w₂) := by
  have hf' : f₂ ≫ eZ.inv = eX.inv ≫ f₁ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hf, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hg' : g₂ ≫ eZ.inv = eY.inv ≫ g₁ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hg, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let e : pullback f₁ g₁ ≅ pullback f₂ g₂ :=
    { hom := pullback.map _ _ _ _ eX.hom eY.hom eZ.hom hf hg
      inv := pullback.map _ _ _ _ eX.inv eY.inv eZ.inv hf' hg'
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
            Iso.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
            Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  refine (T'.arrow_mk_iso_iff (Arrow.isoMk (Iso.refl W) e ?_))
  dsimp only [Arrow.mk_hom, Arrow.mk_left, Arrow.mk_right, Iso.refl_hom]
  rw [Category.id_comp]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc,
      pullback.lift_fst, ha]
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc,
      pullback.lift_snd, hb]

/-- **The local relative matching map at `ρ` is `μ_k(f)`**: membership in any iso-closed
class agrees. -/
lemma relMatchP_mem_iff (T' : MorphismProperty PtSSet.{u}) [T'.RespectsIso]
    {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) :
    T' (relMatch ρ.rank f) ↔ T' (relMatchP ρ (QAmap n b f)) :=
  mem_lift_iff_of_iso T' _ _ _ _ (aboveIso ρ B) (Iso.refl _) (aboveIso ρ A)
    ((aboveIso_match ρ B).trans (Category.id_comp _).symm) (aboveIso_nat ρ f)
    _ _ _ _ _ _ (Category.comp_id _).symm (aboveIso_match ρ A).symm

/-! ### The total limit is `csk_{<b}` at `n₊` -/

variable (n b) in
/-- The full subposet of relations. -/
def toUnivQ : QuotIdx n b ⥤ Sub (Set.univ : Set (QuotIdx n b)) where
  obj p := ⟨p, Set.mem_univ _⟩
  map g := homOfLE (leOfHom g)

variable (n b) in
/-- The inclusion of the full subposet is a left adjoint, hence initial. -/
def univAdjQ : subι (Set.univ : Set (QuotIdx n b)) ⊣ toUnivQ n b :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun h => homOfLE (leOfHom h)
          invFun := fun h => homOfLE (leOfHom h)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

instance : (subι (Set.univ : Set (QuotIdx n b))).Initial :=
  Functor.initial_of_adjunction (univAdjQ n b)

variable (n b) in
/-- `(csk_{<b} A)(n₊) ≅ lim` over all relations. -/
def univIsoQ : ((cskLT b).obj ((resLT b).obj A)).obj (FinPt.of n) ≅
    limD (Set.univ : Set (QuotIdx n b)) (QA n b A) :=
  ((Functor.Initial.isLimitWhiskerEquiv (subι Set.univ) _).symm
    (isLimitQuotCone n b ((resLT b).obj A))).conePointUniqueUpToIso (limit.isLimit _)

@[reassoc]
lemma univIsoQ_πD (ρ' : QuotIdx n b) (h : ρ' ∈ (Set.univ : Set (QuotIdx n b))) :
    (univIsoQ n b A).hom ≫ πD Set.univ (QA n b A) ρ' h = quotLeg n b ((resLT b).obj A) ρ' :=
  (IsLimit.conePointUniqueUpToIso_hom_comp _ _ _).trans
    (quotCone_π_app n b ((resLT b).obj A) ρ')

variable (n b) in
/-- The total limit map is `csk_{<b} f` at `n₊`, as arrows. -/
def univArrowIsoQ {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) :
    Arrow.mk (((cskLT b).map ((resLT b).map f)).app (FinPt.of n)) ≅
      Arrow.mk (limF (Set.univ : Set (QuotIdx n b)) (QAmap n b f)) :=
  Arrow.isoMk (univIsoQ n b A) (univIsoQ n b B) (by
    apply limD_hom_ext
    intro ρ' h
    simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
    rw [Category.assoc, limF_πD, univIsoQ_πD_assoc, Category.assoc, univIsoQ_πD]
    exact (quotLeg_naturality n b ((resLT b).map f) ρ').symm)

end

end StableAdams.SectionedFibrationClassification.BFGamma
