module

public import StableAdams.AlgebraicGeometry.GroupScheme.GeneralLinear.Basic
public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.SplitTorus
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Paper pieces: finite principal covers and projective witnesses
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0})

/-- The global function of `𝔸^m_B` given by an integral polynomial in the coordinates. -/
noncomputable def polyFn (m : ℕ) (f : MvPolynomial (Fin m) ℤ) : Γ(AffA B m, ⊤) :=
  aeval (AffineSpace.coord B) f

variable {B}

lemma polyFn_appTop {k m : ℕ} (h : AffA B k ⟶ AffA B m) (ρ : Fin m → Fin k)
    (hρ : ∀ i, h.appTop (AffineSpace.coord B i) = AffineSpace.coord B (ρ i))
    (f : MvPolynomial (Fin m) ℤ) :
    h.appTop (polyFn B m f) = polyFn B k (rename ρ f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [polyFn]
  | add p q hp hq => simp only [polyFn] at hp hq ⊢; simp [hp, hq]
  | mul_X p i hp => simp only [polyFn] at hp ⊢; simp [hp, hρ]

lemma image_iso_hom {X Y : Scheme.{0}} (e : X ≅ Y) (S : Set X) : e.hom '' S = e.inv ⁻¹' S := by
  refine congrFun (Set.image_eq_preimage_of_inverse (f := (e.hom : X → Y)) (g := (e.inv : Y → X)) ?_ ?_) S
  · intro x
    change (e.hom ≫ e.inv) x = x
    rw [e.hom_inv_id]; rfl
  · intro y
    change (e.inv ≫ e.hom) y = y
    rw [e.inv_hom_id]; rfl

lemma preimage_polyFn {k m : ℕ} (h : AffA B k ⟶ AffA B m) (ρ : Fin m → Fin k)
    (hρ : ∀ i, h.appTop (AffineSpace.coord B i) = AffineSpace.coord B (ρ i))
    (f : MvPolynomial (Fin m) ℤ) :
    h ⁻¹' ((AffA B m).basicOpen (polyFn B m f) : Set (AffA B m)) =
      (AffA B k).basicOpen (polyFn B k (rename ρ f)) := by
  have := congrArg (fun U : (AffA B k).Opens => (U : Set (AffA B k)))
    (Scheme.preimage_basicOpen_top h (polyFn B m f))
  simp only at this
  rw [polyFn_appTop h ρ hρ] at this
  exact this

variable (B) in
/-- An open subscheme of some `𝔸^m_B` (over `B`) whose image is a finite union of principal opens
of integral coordinate polynomials. -/
def IsPrincipalPiece {X : Scheme.{0}} (p : X ⟶ B) : Prop :=
  ∃ (m : ℕ) (j : X ⟶ AffA B m) (F : Finset (MvPolynomial (Fin m) ℤ)), IsOpenImmersion j ∧
    j ≫ pA B m = p ∧
    Set.range j = ⋃ f ∈ F, ((AffA B m).basicOpen (polyFn B m f) : Set (AffA B m))

lemma IsPrincipalPiece.iso {X Y : Scheme.{0}} (e : X ≅ Y) {q : Y ⟶ B} (h : IsPrincipalPiece B q) :
    IsPrincipalPiece B (e.hom ≫ q) := by
  obtain ⟨m, j, F, hj, hq, hr⟩ := h
  refine ⟨m, e.hom ≫ j, F, inferInstance, by rw [Category.assoc, hq], ?_⟩
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr, Set.image_univ, hr]
  exact (ConcreteCategory.bijective_of_isIso e.hom.base).2

lemma range_isIso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] : Set.range f = Set.univ :=
  Set.range_eq_univ.mpr (ConcreteCategory.bijective_of_isIso f.base).2

lemma polyFn_one (m : ℕ) : ((AffA B m).basicOpen (polyFn B m 1) : Set (AffA B m)) = Set.univ := by
  rw [polyFn, map_one, Scheme.basicOpen_one]; rfl

lemma isPrincipalPiece_aff (a : ℕ) : IsPrincipalPiece B (pA B a) :=
  ⟨a, 𝟙 _, {1}, inferInstance, Category.id_comp _, by
    rw [range_isIso, Finset.set_biUnion_singleton, polyFn_one]⟩

lemma isPrincipalPiece_base : IsPrincipalPiece B (𝟙 B) :=
  ⟨0, inv (pA B 0), {1}, inferInstance, IsIso.inv_hom_id _, by
    rw [range_isIso, Finset.set_biUnion_singleton, polyFn_one]⟩

lemma isPrincipalPiece_punct (a : ℕ) : IsPrincipalPiece B (pU B a) := by
  refine ⟨a, (puncturedOpens B a).ι, Finset.univ.image X, inferInstance, rfl, ?_⟩
  rw [Scheme.Opens.range_ι, puncturedOpens, TopologicalSpace.Opens.coe_iSup]
  ext x
  simp [polyFn]

lemma isPrincipalPiece_tor (a : ℕ) : IsPrincipalPiece B (torStr B a) := by
  refine ⟨a, (torOpens B a).ι, {∏ i, X i}, inferInstance, rfl, ?_⟩
  rw [Scheme.Opens.range_ι, torOpens, Finset.set_biUnion_singleton, polyFn]
  simp

variable (B) in
/-- Reindexing affine space along a bijection, as an isomorphism. -/
noncomputable def reindexIso {α β : Type} (e : α ≃ β) : 𝔸(β; B) ≅ 𝔸(α; B) where
  hom := AffineSpace.reindex (e : α → β) B
  inv := AffineSpace.reindex (e.symm : β → α) B
  hom_inv_id := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.reindex_over, AffineSpace.reindex_over, Category.id_comp]
    · intro k
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.apply_symm_apply]
      rfl
  inv_hom_id := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.reindex_over, AffineSpace.reindex_over, Category.id_comp]
    · intro k
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.symm_apply_apply]
      rfl

/-- The determinant of the `n × n` matrix of coordinates of `𝔸^{n·n}`, as an integral polynomial. -/
noncomputable def detPoly (n : ℕ) : MvPolynomial (Fin (n * n)) ℤ :=
  (Matrix.of fun i j : Fin n => (X (finProdFinEquiv (i, j)) : MvPolynomial (Fin (n * n)) ℤ)).det

lemma isPrincipalPiece_gl (n : ℕ) : IsPrincipalPiece B (glStr B n) := by
  let e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  refine ⟨n * n, (glOpens B n).ι ≫ (reindexIso B e).hom, {detPoly n}, inferInstance,
    by rw [Category.assoc]; exact (congrArg ((glOpens B n).ι ≫ ·) (AffineSpace.reindex_over _ _)), ?_⟩
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, image_iso_hom, Scheme.Opens.range_ι,
    Finset.set_biUnion_singleton]
  have h := congrArg (fun U : (AffA B (n * n)).Opens => (U : Set (AffA B (n * n))))
    (Scheme.preimage_basicOpen_top (reindexIso B e).inv (univMat B n).det)
  refine h.trans (congrArg (fun r => ((AffA B (n * n)).basicOpen r : Set (AffA B (n * n)))) ?_)
  rw [RingHom.map_det, detPoly, polyFn, AlgHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    aeval_X, univMat]
  change (AffineSpace.reindex (e.symm : Fin n × Fin n → Fin (n * n)) B).appTop _ = _
  rw [AffineSpace.reindex_appTop_coord]
  rfl

lemma IsPrincipalPiece.prod {X Y : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B} (hp : IsPrincipalPiece B p)
    (hq : IsPrincipalPiece B q) : IsPrincipalPiece B (pullback.fst p q ≫ p) := by
  classical
  obtain ⟨a, j, F, hj, hjp, hrj⟩ := hp
  obtain ⟨c, k, G, hk, hkq, hrk⟩ := hq
  refine ⟨a + c, pullback.map p q (pA B a) (pA B c) j k (𝟙 B) (by rw [Category.comp_id, hjp])
      (by rw [Category.comp_id, hkq]) ≫ concatHom B a c,
    (F ×ˢ G).image (fun fg => rename (Fin.castAdd c) fg.1 * rename (Fin.natAdd a) fg.2), ?_, ?_, ?_⟩
  · have : IsOpenImmersion (pullback.map p q (pA B a) (pA B c) j k (𝟙 B)
        (by rw [Category.comp_id, hjp]) (by rw [Category.comp_id, hkq])) := by
      infer_instance
    have : IsIso (concatHom B a c) := (concatIso B a c).isIso_hom
    infer_instance
  · rw [Category.assoc, concatHom_over_fst, pbMap_fst_assoc, hjp]
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      show (concatHom B a c : _ → _) = ((concatIso B a c).hom : _ → _) from rfl, image_iso_hom,
      Scheme.Pullback.range_map, hrj, hrk, Set.preimage_inter, Set.preimage_iUnion₂,
      Set.preimage_iUnion₂, Set.preimage_iUnion₂, Set.preimage_iUnion₂]
    have e1 : ∀ S : Set (AffA B a), ((concatIso B a c).inv : _ → _) ⁻¹'
        ((pullback.fst (pA B a) (pA B c) : _ → _) ⁻¹' S) =
        (AffineSpace.reindex (Fin.castAdd c) B : _ → _) ⁻¹' S := by
      intro S
      rw [← Set.preimage_comp]
      change (((concatIso B a c).inv ≫ pullback.fst (pA B a) (pA B c) : _ ⟶ _) : _ → _) ⁻¹' S = _
      rw [show (concatIso B a c).inv = splitHom B a c from rfl, splitHom, pullback.lift_fst]
    have e2 : ∀ S : Set (AffA B c), ((concatIso B a c).inv : _ → _) ⁻¹'
        ((pullback.snd (pA B a) (pA B c) : _ → _) ⁻¹' S) =
        (AffineSpace.reindex (Fin.natAdd a) B : _ → _) ⁻¹' S := by
      intro S
      rw [← Set.preimage_comp]
      change (((concatIso B a c).inv ≫ pullback.snd (pA B a) (pA B c) : _ ⟶ _) : _ → _) ⁻¹' S = _
      rw [show (concatIso B a c).inv = splitHom B a c from rfl, splitHom, pullback.lift_snd]
    simp only [e1, e2, preimage_polyFn _ _ (AffineSpace.reindex_appTop_coord _ _)]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_image, Finset.mem_product, Prod.exists,
      exists_prop]
    constructor
    · rintro ⟨⟨f, hf, hx⟩, ⟨g, hg, hy⟩⟩
      refine ⟨_, ⟨f, g, ⟨hf, hg⟩, rfl⟩, ?_⟩
      rw [polyFn, map_mul, Scheme.basicOpen_mul]
      exact ⟨hx, hy⟩
    · rintro ⟨_, ⟨f, g, ⟨hf, hg⟩, rfl⟩, hx⟩
      rw [polyFn, map_mul, Scheme.basicOpen_mul] at hx
      exact ⟨⟨f, hf, hx.1⟩, ⟨g, hg, hx.2⟩⟩

lemma IsPrincipalPiece.quasiCompact {X : Scheme.{0}} {p : X ⟶ B} (h : IsPrincipalPiece B p) :
    QuasiCompact p := by
  obtain ⟨m, j, F, hj, rfl, hr⟩ := h
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro U hU
  have hV : IsAffineOpen (pA B m ⁻¹ᵁ U) := hU.preimage _
  change IsCompact ((j : X → AffA B m) ⁻¹' ((pA B m ⁻¹ᵁ U : (AffA B m).Opens) : Set (AffA B m)))
  rw [j.isOpenEmbedding.isEmbedding.isCompact_iff, Set.image_preimage_eq_inter_range, hr,
    Set.inter_iUnion₂]
  refine F.isCompact_biUnion fun f _ => ?_
  have := isCompact_basicOpen (AffA B m) hV.isCompact
    ((AffA B m).presheaf.map (homOfLE le_top).op (polyFn B m f))
  rwa [Scheme.basicOpen_res] at this

lemma IsPrincipalPiece.isSeparated {X : Scheme.{0}} {p : X ⟶ B} (h : IsPrincipalPiece B p) :
    IsSeparated p := by
  obtain ⟨m, j, F, hj, rfl, hr⟩ := h
  infer_instance

lemma IsPrincipalPiece.locallyOfFiniteType {X : Scheme.{0}} {p : X ⟶ B} (h : IsPrincipalPiece B p) :
    LocallyOfFiniteType p := by
  obtain ⟨m, j, F, hj, rfl, hr⟩ := h
  infer_instance

variable (B) in
/-- The paper pieces: finite fiber products over `B` of `B`, `𝔸^a_B`, `U_a`, `GL_a` and the torus
components `T_a` of `N_a` (the component of a fixed permutation), up to isomorphism over `B`. -/
inductive IsPaperPiece : ∀ {X : Scheme.{0}}, (X ⟶ B) → Prop
  | base : IsPaperPiece (𝟙 B)
  | aff (a : ℕ) : IsPaperPiece (pA B a)
  | punct (a : ℕ) : IsPaperPiece (pU B a)
  | gl (a : ℕ) : IsPaperPiece (glStr B a)
  | tor (a : ℕ) : IsPaperPiece (torStr B a)
  | prod {X Y : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B} :
      IsPaperPiece p → IsPaperPiece q → IsPaperPiece (pullback.fst p q ≫ p)
  | iso {X Y : Scheme.{0}} (e : X ≅ Y) {q : Y ⟶ B} : IsPaperPiece q → IsPaperPiece (e.hom ≫ q)

lemma IsPaperPiece.isPrincipalPiece {X : Scheme.{0}} {p : X ⟶ B} (h : IsPaperPiece B p) :
    IsPrincipalPiece B p := by
  induction h with
  | base => exact isPrincipalPiece_base
  | aff a => exact isPrincipalPiece_aff a
  | punct a => exact isPrincipalPiece_punct a
  | gl a => exact isPrincipalPiece_gl a
  | tor a => exact isPrincipalPiece_tor a
  | prod _ _ ih ih' => exact ih.prod ih'
  | iso e _ ih => exact ih.iso e

/-- Every paper piece is an open subscheme of some `𝔸^m_B` with a finite cover by principal opens of
integral coordinate polynomials; its structure morphism is separated, locally of finite type and
quasi-compact. -/
theorem IsPaperPiece.structure {X : Scheme.{0}} {p : X ⟶ B} (h : IsPaperPiece B p) :
    IsPrincipalPiece B p ∧ IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p :=
  ⟨h.isPrincipalPiece, h.isPrincipalPiece.isSeparated, h.isPrincipalPiece.locallyOfFiniteType,
    h.isPrincipalPiece.quasiCompact⟩

end StableAdams.AlgebraicPermutativeCategories
