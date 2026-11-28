module

public import StableAdams.RingTheory.Etale.ComponentRing.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.Clopen
import StableAdams.AlgebraicGeometry.Limits.AffineLimitDescent
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale acyclicity and the component rings (Hübner–Schmidt, Prop. 7.9)

**Hübner–Schmidt, Prop. 7.9 (étale case; Artin 1971, Prop. 3.2).** A ring `A` is étale acyclic
(every étale surjection onto `Spec A` has a section) iff every component ring `CompRing x` of `A`
is strictly henselian (`isEtaleAcyclic_iff_isStrictlyHenselian`). The sources cite Artin for
this and give no proof; the argument here is reconstructed.

* `⇒`. A Zariski cover `D(a) ⨿ D(1 - a)` splits over a clopen decomposition, so
  `CompRing x` is local (`isLocalRing`). Its closed point `closedPt x` is a closed point of
  `Spec A`. An étale `A`-algebra with a point over `closedPt x` therefore maps to `CompRing x`
  (`exists_algHom`, via `exists_clopen_nbhd`). Applied to standard étale algebras this gives
  Hensel's lemma (`henselianLocalRing`) and separable closedness of the residue field
  (`isSepClosed_residueField`).
* `⇐`. Spec of a strictly henselian ring is acyclic (`isEtaleAcyclic_strictlyHenselian`). The
  section over `Spec (CompRing x)` descends to a clopen `D(e) ∋ x`, because `CompRing x` is the
  filtered colimit of the `A_e` (`FiniteStage.exists_stage_hom`). The local sections are
  then glued (`exists_section_of_clopen_sections`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial IsLocalRing

namespace StableAdams.EtaleHomotopyType

/-- A **strictly henselian** local ring: henselian with separably closed residue field. -/
class IsStrictlyHenselian (R : Type u) [CommRing R] : Prop extends HenselianLocalRing R where
  isSepClosed : IsSepClosed (ResidueField R)

/-- **Zariski covers by two opens split over a clopen decomposition.** -/
theorem IsEtaleAcyclic.exists_clopen_split {T : Scheme.{u}} (hT : IsEtaleAcyclic T)
    (U V : T.Opens) (h : ∀ t : T, t ∈ U ∨ t ∈ V) :
    ∃ K : Set T, IsClopen K ∧ K ⊆ U ∧ Kᶜ ⊆ V := by
  let f : U.toScheme ⨿ V.toScheme ⟶ T := coprod.desc U.ι V.ι
  have : Etale f := etale_coprod_desc _ _
  have : Surjective f := ⟨fun t => by
    rcases h t with ht | ht
    · refine ⟨(coprod.inl : U.toScheme ⟶ U.toScheme ⨿ V.toScheme) ⟨t, ht⟩, ?_⟩
      change (coprod.inl ≫ f) _ = t
      rw [coprod.inl_desc]; rfl
    · refine ⟨(coprod.inr : V.toScheme ⟶ U.toScheme ⨿ V.toScheme) ⟨t, ht⟩, ?_⟩
      change (coprod.inr ≫ f) _ = t
      rw [coprod.inr_desc]; rfl⟩
  obtain ⟨s, hs⟩ := hT f
  have hfs : ∀ t, f (s t) = t := fun t => by rw [← Scheme.Hom.comp_apply, hs]; rfl
  refine ⟨s ⁻¹' Set.range (coprod.inl : U.toScheme ⟶ U.toScheme ⨿ V.toScheme), ?_, ?_, ?_⟩
  · have hcl : IsClopen (Set.range (coprod.inl : U.toScheme ⟶ U.toScheme ⨿ V.toScheme)) := by
      refine ⟨?_, (coprod.inl : U.toScheme ⟶ _).isOpenEmbedding.isOpen_range⟩
      rw [← (isCompl_range_inl_inr U.toScheme V.toScheme).symm.compl_eq]
      exact ((coprod.inr : V.toScheme ⟶ _).isOpenEmbedding.isOpen_range).isClosed_compl
    exact hcl.preimage s.continuous
  · rintro t ⟨y, hy⟩
    have := hfs t
    rw [← hy, ← Scheme.Hom.comp_apply, coprod.inl_desc] at this
    rw [← this]; exact y.2
  · intro t ht
    rcases coprod_point_cases (s t) with ⟨y, hy⟩ | ⟨z, hz⟩
    · exact absurd ⟨y, hy⟩ ht
    · have := hfs t
      rw [← hz, ← Scheme.Hom.comp_apply, coprod.inr_desc] at this
      rw [← this]; exact z.2

/-- **Gluing local sections over clopens.** On a quasi-compact scheme, a map with sections over
clopen neighbourhoods of every point has a global section. -/
theorem exists_section_of_clopen_sections {T W : Scheme.{u}} [CompactSpace T] (p : W ⟶ T)
    (hcov : ∀ w : T, ∃ C : T.Opens, IsClosed (C : Set T) ∧ w ∈ C ∧
      ∃ σ : C.toScheme ⟶ W, σ ≫ p = C.ι) :
    ∃ r : T ⟶ W, r ≫ p = 𝟙 T := by
  classical
  choose C hCc hwC σ₀ hσ₀ using hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun w => (C w : Set T))
    (fun w => (C w).isOpen) fun w _ => Set.mem_iUnion.mpr ⟨w, hwC w⟩
  obtain ⟨m, e⟩ : ∃ m, Nonempty (Fin m ≃ s) := ⟨_, ⟨(s.equivFin).symm⟩⟩
  let Cf : Fin m → T.Opens := fun k => C (e.some k).1
  let D : Fin m → T.Opens := fun k =>
    ⟨(Cf k : Set T) ∩ ⋂ l ∈ Finset.univ.filter (· < k), ((Cf l : Set T)ᶜ),
      (Cf k).isOpen.inter (isOpen_biInter_finset fun l _ => (hCc _).isOpen_compl)⟩
  have hDC : ∀ k, D k ≤ Cf k := fun k _ h => h.1
  have hDdisj : ∀ k l, k ≠ l → Disjoint (D k : Set T) (D l : Set T) := by
    intro k l hkl
    rw [Set.disjoint_iff]
    rintro t ⟨⟨hk, hk'⟩, ⟨hl, hl'⟩⟩
    rcases lt_or_gt_of_ne hkl with h | h
    · exact (Set.mem_iInter₂.mp hl' k (by simp [h])) hk
    · exact (Set.mem_iInter₂.mp hk' l (by simp [h])) hl
  have hDcov : iSup D = ⊤ := by
    refine top_unique fun t _ => ?_
    obtain ⟨w, hw, htw⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ t))
    let P : Fin m → Prop := fun k => t ∈ Cf k
    have hex : ∃ k, P k := ⟨e.some.symm ⟨w, hw⟩, by
      show t ∈ C (e.some (e.some.symm ⟨w, hw⟩)).1
      rw [Equiv.apply_symm_apply]; exact htw⟩
    let S := Finset.univ.filter P
    have hSne : S.Nonempty := let ⟨k, hk⟩ := hex; ⟨k, by simp [S, hk]⟩
    let k := S.min' hSne
    have hk : P k := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk, Set.mem_iInter₂.mpr fun l hl => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    intro ht
    have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    exact absurd (S.min'_le l hlS) (not_le.mpr hl)
  let sk : ∀ k, (D k).toScheme ⟶ W := fun k => T.homOfLE (hDC k) ≫ σ₀ (e.some k).1
  let 𝒰 := T.openCoverOfIsOpenCover D hDcov
  have hf : ∀ x y, pullback.fst (𝒰.f x) (𝒰.f y) ≫ sk x = pullback.snd _ _ ≫ sk y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      congr 1
      exact (cancel_mono (𝒰.f x)).mp pullback.condition
    · exact hom_ext_of_disjoint (hDdisj x y hxy) _ _
  have hsk : ∀ k : Fin m, sk k ≫ p = (D k).ι := fun k => by
    change (T.homOfLE (hDC k) ≫ σ₀ (e.some k).1) ≫ p = (D k).ι
    rw [Category.assoc, hσ₀, Scheme.homOfLE_ι]
  refine ⟨𝒰.glueMorphisms sk hf, Scheme.Cover.hom_ext 𝒰 _ _ fun k => ?_⟩
  have hι := Scheme.Cover.ι_glueMorphisms 𝒰 sk hf k
  rw [Category.comp_id, ← Category.assoc]
  erw [hι]
  exact hsk k

namespace Component

variable {A : Type u} [CommRing A] (x : PrimeSpectrum A)

lemma isUnit_of_basicOpen_le {e a : A} (he : e ∈ idemSubmonoid x)
    (h : PrimeSpectrum.basicOpen e ≤ PrimeSpectrum.basicOpen a) :
    IsUnit (algebraMap A (CompRing x) a) := by
  obtain ⟨n, hn⟩ := (PrimeSpectrum.basicOpen_le_basicOpen_iff e a).mp h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hn
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap A (CompRing x) b, ?_⟩
  rw [← map_mul, mul_comm, hb, map_pow, algebraMap_eq_one x he, one_pow]

/-- **Component rings of acyclic rings are local.** -/
theorem isLocalRing (hA : IsEtaleAcyclic (Spec (.of A))) : IsLocalRing (CompRing x) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z => ?_
  obtain ⟨a, rfl⟩ := algebraMap_surjective x z
  obtain ⟨K, hK, hKU, hKV⟩ := hA.exists_clopen_split (PrimeSpectrum.basicOpen a)
    (PrimeSpectrum.basicOpen (1 - a)) fun p => by
      by_cases ha : a ∈ p.asIdeal
      · right
        change (1 - a) ∉ p.asIdeal
        intro h1
        exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by
          simpa using p.asIdeal.add_mem ha h1))
      · exact Or.inl ha
  obtain ⟨e, he, hKe⟩ := PrimeSpectrum.isClopen_iff.mp hK
  by_cases hx : e ∈ x.asIdeal
  · right
    rw [← map_one (algebraMap A (CompRing x)), ← map_sub]
    refine isUnit_of_basicOpen_le x (one_sub_mem x he hx) fun p hp => hKV fun hpK => ?_
    have hpe : e ∉ p.asIdeal := by
      have : p ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) := hKe ▸ hpK
      exact this
    have h0 : e * (1 - e) ∈ p.asIdeal := by
      rw [mul_sub, mul_one, he.eq, sub_self]; exact p.asIdeal.zero_mem
    exact (p.isPrime.mem_or_mem h0).elim hpe hp
  · left
    exact isUnit_of_basicOpen_le x ⟨he, hx⟩ fun p hp => hKU (by rw [hKe]; exact hp)

section Local

variable [IsLocalRing (CompRing x)]

/-- The closed point of the connected component of `x`. -/
def closedPt : PrimeSpectrum A :=
  PrimeSpectrum.comap (algebraMap A (CompRing x)) (closedPoint (CompRing x))

lemma closedPt_asIdeal :
    (closedPt x).asIdeal = (maximalIdeal (CompRing x)).comap (algebraMap A (CompRing x)) := rfl

lemma isMaximal_closedPt : (closedPt x).asIdeal.IsMaximal := by
  rw [closedPt_asIdeal]
  exact Ideal.comap_isMaximal_of_surjective _ (algebraMap_surjective x)

lemma closedPt_mem : closedPt x ∈ connectedComponent x := by
  rw [← range_comap]; exact ⟨_, rfl⟩

lemma idemSubmonoid_closedPt : idemSubmonoid (closedPt x) = idemSubmonoid x :=
  idemSubmonoid_eq_of_mem x (closedPt_mem x)

lemma ker_residue_comp :
    RingHom.ker ((residue (CompRing x)).comp (algebraMap A (CompRing x))) =
      (closedPt x).asIdeal := by
  rw [← RingHom.comap_ker, ker_residue]; rfl

lemma ker_algebraMap_residueField :
    RingHom.ker (algebraMap A (ResidueField (CompRing x))) = (closedPt x).asIdeal := by
  rw [IsScalarTower.algebraMap_eq A (CompRing x) (ResidueField (CompRing x))]
  exact ker_residue_comp x

/-- **Étale algebras with a point over the closed point map to the component ring.** -/
theorem exists_algHom (hA : IsEtaleAcyclic (Spec (.of A))) {B : Type u} [CommRing B]
    [Algebra A B] [Algebra.Etale A B] (q : PrimeSpectrum B)
    (hq : q.asIdeal.comap (algebraMap A B) = (closedPt x).asIdeal) :
    Nonempty (B →ₐ[A] CompRing x) := by
  let φ : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  have : Etale (Spec.map φ) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let U : (Spec (.of A)).Opens := ⟨Set.range (Spec.map φ), (Spec.map φ).isOpenMap.isOpen_range⟩
  have hcU : closedPt x ∈ U := ⟨q, PrimeSpectrum.ext hq⟩
  have hcl : IsClosed ({closedPt x} : Set (Spec (.of A))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (isMaximal_closedPt x)
  obtain ⟨C, hCc, hcC, hCU⟩ := exists_clopen_nbhd hA U hcl hcU
  obtain ⟨e, he, hCe⟩ := PrimeSpectrum.isClopen_iff.mp hCc
  let C' : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen e
  have hC'C : (C' : Set (Spec (.of A))) = C := hCe.symm
  have hC' := isEtaleAcyclic_restrict hA C' (hC'C ▸ hCc.1)
  obtain ⟨g, hg⟩ := hC'.lift_of_range C'.ι (Spec.map φ) (by
    rw [Scheme.Opens.range_ι, hC'C]; exact hCU)
  let ψe : CommRingCat.of A ⟶ CommRingCat.of (Localization.Away e) :=
    CommRingCat.ofHom (algebraMap A _)
  have hrange : Set.range (Spec.map ψe) ⊆ Set.range C'.ι := by
    rw [Scheme.Opens.range_ι]
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away e) e).le
  let θ := IsOpenImmersion.lift C'.ι (Spec.map ψe) hrange
  have hθ : θ ≫ C'.ι = Spec.map ψe := IsOpenImmersion.lift_fac _ _ _
  let ψ : CommRingCat.of B ⟶ CommRingCat.of (Localization.Away e) := Spec.preimage (θ ≫ g)
  have hψ : φ ≫ ψ = ψe := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc, hg, hθ])
  have hex : e ∈ idemSubmonoid x := by
    rw [← idemSubmonoid_closedPt x]
    refine ⟨he, ?_⟩
    have : closedPt x ∈ (C' : Set (Spec (.of A))) := hC'C ▸ hcC
    exact this
  let e' : Idem x := ⟨e, hex⟩
  refine ⟨{ toRingHom := (toComp x e').comp ψ.hom, commutes' := fun a => ?_ }⟩
  have h1 : ψ.hom (algebraMap A B a) = algebraMap A (Localization.Away e) a :=
    congrArg (fun h => h.hom a) hψ
  change toComp x e' (ψ.hom (algebraMap A B a)) = _
  rw [h1, toComp_algebraMap]

omit [IsLocalRing (CompRing x)] in
lemma map_eval (b : A) (q : A[X]) :
    algebraMap A (CompRing x) (eval b q) =
      eval (algebraMap A (CompRing x) b) (q.map (algebraMap A (CompRing x))) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

/-- **Component rings of acyclic rings are henselian.** -/
theorem henselianLocalRing (hA : IsEtaleAcyclic (Spec (.of A))) :
    HenselianLocalRing (CompRing x) := by
  refine { is_henselian := fun f hf a₀ h₁ h₂ => ?_ }
  have hsurj := algebraMap_surjective x
  obtain ⟨F, hFf, -, hFm⟩ := lifts_and_degree_eq_and_monic
    ((mem_lifts f).mpr (map_surjective _ hsurj f)) hf
  obtain ⟨b₀, rfl⟩ := hsurj a₀
  set α := algebraMap A (CompRing x)
  let h : A[X] := (F - C (F.eval b₀)) /ₘ (X - C b₀)
  have hh : (X - C b₀) * h = F - C (F.eval b₀) :=
    mul_divByMonic_eq_iff_isRoot.mpr (by simp)
  have hder : eval b₀ (derivative F) = eval b₀ h := by
    have := congrArg (fun p => eval b₀ (derivative p)) hh
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at this
    exact this.symm
  let P : StandardEtalePair A := ⟨F, hFm, derivative F * h, ⟨h, 0, 1, by ring⟩⟩
  let K := ResidueField (CompRing x)
  have hK : ∀ b : A, algebraMap A K b = residue (CompRing x) (α b) := fun b =>
    IsScalarTower.algebraMap_apply A (CompRing x) K b
  have hFb : α (eval b₀ F) = eval (α b₀) f := by rw [map_eval, hFf]
  have hF'b : α (eval b₀ (derivative F)) = eval (α b₀) (derivative f) := by
    rw [map_eval, ← derivative_map, hFf]
  have hx : P.HasMap (algebraMap A K b₀) := by
    constructor
    · change aeval (algebraMap A K b₀) F = 0
      rw [aeval_algebraMap_apply_eq_algebraMap_eval, hK, hFb, residue_eq_zero_iff]
      exact h₁
    · change IsUnit (aeval (algebraMap A K b₀) (derivative F * h))
      rw [aeval_algebraMap_apply_eq_algebraMap_eval, hK, eval_mul, ← hder, map_mul, hF'b]
      exact ((h₂.mul h₂).map (residue (CompRing x)))
  let χ := P.lift _ hx
  let q : PrimeSpectrum P.Ring := ⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime _⟩
  have hq : q.asIdeal.comap (algebraMap A P.Ring) = (closedPt x).asIdeal := by
    change Ideal.comap _ (RingHom.ker χ.toRingHom) = _
    rw [RingHom.comap_ker, ← ker_algebraMap_residueField x]
    congr 1
    ext b
    exact χ.commutes b
  obtain ⟨σ⟩ := exists_algHom x hA q hq
  have hmap := P.hasMap_X.map σ
  set a := σ P.X
  have haev : ∀ p : A[X], aeval a p = eval a (p.map α) := fun p => by rw [aeval_def, Polynomial.eval_map]
  refine ⟨a, ?_, ?_⟩
  · change eval a f = 0
    rw [← hFf, ← haev]; exact hmap.1
  · have hu : IsUnit (aeval a h) := by
      have := hmap.2
      change IsUnit (aeval a (derivative F * h)) at this
      rw [map_mul] at this
      exact isUnit_of_mul_isUnit_right this
    have hev := congrArg (aeval a) hh
    have h0 : aeval a F = 0 := hmap.1
    simp only [map_mul, map_sub, aeval_X, aeval_C, h0] at hev
    rw [← Ideal.mul_unit_mem_iff_mem (maximalIdeal (CompRing x)) hu, hev]
    change 0 - α (eval b₀ F) ∈ _
    rw [zero_sub, hFb]
    exact neg_mem h₁

/-- **Component rings of acyclic rings have separably closed residue fields.** -/
theorem isSepClosed_residueField (hA : IsEtaleAcyclic (Spec (.of A))) :
    IsSepClosed (ResidueField (CompRing x)) := by
  refine IsSepClosed.of_exists_root _ fun p hpm hpi hps => ?_
  let K := ResidueField (CompRing x)
  have hsurj : Function.Surjective (algebraMap A K) := by
    rw [IsScalarTower.algebraMap_eq A (CompRing x) K]
    exact residue_surjective.comp (algebraMap_surjective x)
  obtain ⟨F, hFp, -, hFm⟩ := lifts_and_degree_eq_and_monic
    ((mem_lifts p).mpr (map_surjective _ hsurj p)) hpm
  let P : StandardEtalePair A := ⟨F, hFm, derivative F, ⟨1, 0, 1, by ring⟩⟩
  have : Fact (Irreducible p) := ⟨hpi⟩
  have hx : P.HasMap (AdjoinRoot.root p) := by
    constructor
    · change aeval (AdjoinRoot.root p) F = 0
      rw [← aeval_map_algebraMap K, hFp, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    · change IsUnit (aeval (AdjoinRoot.root p) (derivative F))
      rw [← aeval_map_algebraMap K, ← derivative_map, hFp, AdjoinRoot.aeval_eq]
      obtain ⟨u, v, huv⟩ := hps
      have := congrArg (AdjoinRoot.mk p) huv
      rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at this
      exact isUnit_iff_exists_inv'.mpr ⟨_, this⟩
  let χ := P.lift _ hx
  let q : PrimeSpectrum P.Ring := ⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime _⟩
  have hq : q.asIdeal.comap (algebraMap A P.Ring) = (closedPt x).asIdeal := by
    change Ideal.comap _ (RingHom.ker χ.toRingHom) = _
    rw [RingHom.comap_ker, ← ker_algebraMap_residueField x]
    have : χ.toRingHom.comp (algebraMap A P.Ring) =
        (algebraMap K (AdjoinRoot p)).comp (algebraMap A K) := by
      ext b; exact (χ.commutes b).trans (IsScalarTower.algebraMap_apply A K _ b)
    rw [this, ← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).mp
      (algebraMap K (AdjoinRoot p)).injective, ← RingHom.ker_eq_comap_bot]
  obtain ⟨σ⟩ := exists_algHom x hA q hq
  have hmap := P.hasMap_X.map σ
  refine ⟨residue (CompRing x) (σ P.X), ?_⟩
  have h0 : aeval (σ P.X) F = 0 := hmap.1
  have := congrArg (residue (CompRing x)) h0
  rw [map_zero] at this
  rw [← this, ← hFp, Polynomial.eval_map, ← aeval_def]
  change aeval ((IsScalarTower.toAlgHom A (CompRing x) K) (σ P.X)) F = _
  rw [aeval_algHom_apply]
  rfl

end Local

/-- **Hübner–Schmidt 7.9, `⇒`.** -/
theorem isStrictlyHenselian_of_isEtaleAcyclic (hA : IsEtaleAcyclic (Spec (.of A))) :
    IsStrictlyHenselian (CompRing x) := by
  have := isLocalRing x hA
  have := henselianLocalRing x hA
  exact { isSepClosed := isSepClosed_residueField x hA }

/-- **Local sections over clopen neighbourhoods**, from strict henselianity of `CompRing x`. -/
theorem exists_clopen_section [IsStrictlyHenselian (CompRing x)] {W : Scheme.{u}}
    (p : W ⟶ Spec (.of A)) [Etale p] [Surjective p] :
    ∃ C : (Spec (.of A)).Opens, IsClosed (C : Set (Spec (.of A))) ∧ x ∈ C ∧
      ∃ σ : C.toScheme ⟶ W, σ ≫ p = C.ι := by
  have : IsSepClosed (ResidueField (CompRing x)) := IsStrictlyHenselian.isSepClosed
  have hT : IsEtaleAcyclic (Spec (cocone x).pt) := isEtaleAcyclic_strictlyHenselian (CompRing x)
  let α : CommRingCat.of A ⟶ CommRingCat.of (CompRing x) := CommRingCat.ofHom (algebraMap A _)
  obtain ⟨g, hg⟩ := hT.lift (Spec.map α) p
  let j : Idem x := ⟨1, one_mem _⟩
  let t : Spec ((diagram x).obj j) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (1 : A))))
  have hjt : Spec.map ((cocone x).ι.app j) ≫ t = Spec.map α := by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext1
    exact toComp_comp x j
  obtain ⟨k, hjk, g', hg', -⟩ := FiniteStage.exists_stage_hom (diagram x) (isColimit x) hT j t p g
    (hg.trans hjt.symm)
  let αk : CommRingCat.of A ⟶ (diagram x).obj k :=
    CommRingCat.ofHom (algebraMap A _)
  have hk : Spec.map ((diagram x).map hjk) ≫ t = Spec.map αk := by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext1
    exact awayMap_comp (leOfHom hjk)
  have : IsOpenImmersion (Spec.map αk) := inferInstanceAs
    (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away k.1)))))
  let C : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen k.1
  have hrange : Set.range C.ι ⊆ Set.range (Spec.map αk) := by
    rw [Scheme.Opens.range_ι]
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away k.1) k.1).ge
  let θ : C.toScheme ⟶ Spec ((diagram x).obj k) := IsOpenImmersion.lift (Spec.map αk) C.ι hrange
  have hθ : θ ≫ Spec.map αk = C.ι := IsOpenImmersion.lift_fac _ _ _
  refine ⟨C, (isClopen_basicOpen k.2.1).1, k.2.2, θ ≫ g', ?_⟩
  rw [Category.assoc, hg', hk, hθ]

/-- **Hübner–Schmidt 7.9, `⇐`.** -/
theorem isEtaleAcyclic_of_isStrictlyHenselian
    (h : ∀ x : PrimeSpectrum A, IsStrictlyHenselian (CompRing x)) :
    IsEtaleAcyclic (Spec (.of A)) := by
  intro W p _ _
  exact exists_section_of_clopen_sections p fun w => by
    have := h w
    exact exists_clopen_section w p

end Component

/-- **Hübner–Schmidt, Prop. 7.9 (étale case; Artin, Prop. 3.2).** A ring is étale acyclic iff
all of its component rings are strictly henselian. -/
theorem isEtaleAcyclic_iff_isStrictlyHenselian (A : Type u) [CommRing A] :
    IsEtaleAcyclic (Spec (.of A)) ↔
      ∀ x : PrimeSpectrum A, IsStrictlyHenselian (Component.CompRing x) :=
  ⟨fun hA x => Component.isStrictlyHenselian_of_isEtaleAcyclic x hA,
    Component.isEtaleAcyclic_of_isStrictlyHenselian⟩

end StableAdams.EtaleHomotopyType
