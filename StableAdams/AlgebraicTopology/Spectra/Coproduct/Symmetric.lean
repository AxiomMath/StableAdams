module

public import StableAdams.AlgebraicTopology.Spectra.Coproduct.Sequential
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.IntervalSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.OmegaSpectrumReplacement
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.FilteredColimit
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.OmegaReplacement
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.Fibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.SimplicialLoopTowerIso
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# True stable homotopy groups of countable coproducts of symmetric spectra

For every family `X : ℕ → SymmetricSpectrum` and every `q : ℤ`, with the true groups
`π_q^{true} X = π_q^{seq} U (omegaRep X)` (`trueGroups`):

* `isColimitOfLevel`: colimits of strict sequential spectra are detected levelwise; **`forgetSeqIsColimit`**: the
  sequential forgetful functor `U` preserves small colimits;
* `filtered_stable_lift`: every stable class of a filtered colimit of sequential spectra whose realized legs are
  injective comes from a stage (compact support, `KanCx.exists_factor`, `CompactFactor.compact_factor`);
* **`piSeqSigmaIsColimit`**: `π_q^{seq} U (∐ R) = ⊕_i π_q^{seq} U R_i` along the actual injections, for every family
  (the sealed `countableWedgeIsColimit` transported along `U (∐ R) ≅ ∐ U R_i`);
* `wP`, `trunc`, `wPD`, `wW`: the weak product `colim_N ∏_{i < N} R_i`, with retractions `wRet`, `wR` and the actual
  comparison `wG : ∐ R ⟶ wW`; **`isIso_piSeq_wG`**: `wG` is a `π_q^{seq} U`-isomorphism (finite products,
  `bijective_stableHomotopyGroupMap_pi`, and stagewise lifting); `wW_rlp`: the weak product of `J`-fibrant spectra is `J`-fibrant;
* **`isIso_piSeq_omegaRepη_sigma`**: a countable wedge of `J`-fibrant (level-Kan `Ω`) spectra is semistable,
  `π_q^{seq} U (∐ R) ≅ π_q^{seq} U (omegaRep (∐ R))` along the replacement unit;
* **`trueGroupsSigmaIsColimit`**: the actual injections exhibit `π_q^{true} (∐ X)` as the direct sum of the
  `π_q^{true} X_i`, for every countable family (no cofibrancy hypothesis); the comparison passes through the
  sequential formula `⊕_i π_q^{seq} U (jRep X_i)` by unit isomorphisms.

No semistability of the `X_i`, idempotence or placeholder model is used.
-/

open CategoryTheory Limits Simplicial Topology
open scoped Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CWedge

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet

/-- **Colimits of spectra are detected levelwise.** -/
def isColimitOfLevel {J : Type*} [Category J] [HasColimitsOfShape J Pointed.{u}] {F : J ⥤ Spectrum.{u}}
    (s : Cocone F) (hs : ∀ n, IsColimit ((level n).mapCocone s)) : IsColimit s where
  desc t := ⟨fun n => (hs n).desc ((level n).mapCocone t), fun n => by
    have hsm := isColimitOfPreserves (smashLeft ptCircle) (hs n)
    refine hsm.hom_ext fun j => ?_
    change smashMap (𝟙 ptCircle) ((s.ι.app j).f n) ≫ s.pt.σ n ≫ (hs (n + 1)).desc ((level (n + 1)).mapCocone t) =
      smashMap (𝟙 ptCircle) ((s.ι.app j).f n) ≫
        smashMap (𝟙 ptCircle) ((hs n).desc ((level n).mapCocone t)) ≫ t.pt.σ n
    have h1 := (s.ι.app j).comm n
    have h2 := (t.ι.app j).comm n
    have f1 := (hs (n + 1)).fac ((level (n + 1)).mapCocone t) j
    have f0 := (hs n).fac ((level n).mapCocone t) j
    simp only [Functor.mapCocone_ι_app, level_map] at f1 f0
    erw [← Category.assoc, ← h1, Category.assoc, f1, h2, ← f0, ← smashMap_id_comp]
    simp only [Category.assoc]
    rfl⟩
  fac t j := hom_ext fun n => (hs n).fac ((level n).mapCocone t) j
  uniq t m hm := hom_ext fun n => (hs n).hom_ext fun j => by
    refine (congrArg (fun φ => Hom.f φ n) (hm j)).trans ?_
    exact ((hs n).fac ((level n).mapCocone t) j).symm

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

/-- **The sequential forgetful functor preserves small colimits** (levelwise). -/
def forgetSeqIsColimit {J : Type} [SmallCategory J] {K : J ⥤ SymmetricSpectrum} {c : Cocone K}
    (hc : IsColimit c) : IsColimit (forgetSeq.mapCocone c) :=
  have : PreservesColimitsOfShape J PointedSSet.toSimplicialPointed.{0} := by
    rw [← PointedSSet.simplicialPointedEquivalence_functor]; infer_instance
  isColimitOfLevel _ fun n =>
    isColimitOfPreserves PointedSSet.toSimplicialPointed (isColimitOfPreserves (evSpectrum n) hc)

open StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts
variable {K : Type u} [SmallCategory K] [IsFiltered K] {D : K ⥤ Spectrum.{u}} {c : Cocone D}
  (hc : IsColimit c)

include hc in
/-- Maps from a finite simplicial set into a level of a filtered colimit of spectra factor through a stage. -/
theorem filtered_finite_factor (n : ℕ) (A : SSet.{u}) [A.Finite] (f : A ⟶ PtSSet.toSSet.obj (c.pt.E n)) :
    ∃ (k : K) (g : A ⟶ PtSSet.toSSet.obj ((D.obj k).E n)),
      g ≫ PtSSet.toSSet.map ((c.ι.app k).f n) = f := by
  let hS : IsColimit ((level n ⋙ PtSSet.toSSet).mapCocone c) := isColimitOfPreserves (level n ⋙ PtSSet.toSSet) hc
  let e := hS.coconePointUniqueUpToIso (colimit.isColimit (D ⋙ level n ⋙ PtSSet.toSSet))
  obtain ⟨j, g, hg⟩ := KanCx.exists_factor (D ⋙ level n ⋙ PtSSet.toSSet) A (f ≫ e.hom)
  refine ⟨j, g, ?_⟩
  have h := hS.comp_coconePointUniqueUpToIso_inv (colimit.isColimit (D ⋙ level n ⋙ PtSSet.toSSet)) j
  have h2 : g ≫ colimit.ι (D ⋙ level n ⋙ PtSSet.toSSet) j ≫ e.inv = f :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) hg).trans
      ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) e.hom_inv_id).trans (Category.comp_id _))))
  exact (congrArg (g ≫ ·) h.symm).trans h2

include hc in
/-- Compact maps into a level of a filtered colimit of spectra lift to a stage. -/
theorem filtered_compact_lift (n : ℕ) {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (f : C(T, |PtSSet.toSSet.obj (c.pt.E n)|)) :
    ∃ (k : K) (g : C(T, |PtSSet.toSSet.obj ((D.obj k).E n)|)),
      ∀ t, SSet.toTop.map (PtSSet.toSSet.map ((c.ι.app k).f n)) (g t) = f t := by
  obtain ⟨A, hA, gA, hg⟩ := CompactFactor.compact_factor f
  obtain ⟨k, g, hgF⟩ := filtered_finite_factor hc n (A : SSet.{u}) A.ι
  refine ⟨k, (SSet.toTop.map g).hom.comp gA, fun t => ?_⟩
  rw [← hg t, ← hgF, Functor.map_comp]
  rfl

variable (hinj : ∀ k n, Function.Injective (SSet.toTop.map (PtSSet.toSSet.map ((c.ι.app k).f n))))

include hc hinj in
/-- Every level homotopy class of a filtered colimit with injective realized legs comes from a stage. -/
theorem filtered_level_lift (n s : ℕ)
    (x : HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj (c.pt.E n)|) (c.pt.rb n)) :
    ∃ (k : K) (x' : HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj ((D.obj k).E n)|) ((D.obj k).rb n)),
      levelHom (c.ι.app k) n s x' = x := by
  induction x using Quotient.inductionOn with | h p => ?_
  obtain ⟨k, g, hg⟩ := filtered_compact_lift hc n p.1
  have hb : ∀ t ∈ Cube.boundary (Fin (s + 2)), g t = (D.obj k).rb n := fun t ht =>
    hinj k n ((hg t).trans ((p.2 t ht).trans (realMap (c.ι.app k) n).map_pt.symm))
  refine ⟨k, Quotient.mk _ ⟨g, hb⟩, ?_⟩
  exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext hg))

include hc hinj in
/-- **Every stable class of a filtered colimit with injective realized legs comes from a stage.** -/
theorem filtered_stable_lift (q : ℤ) (x : ToType (c.pt.stableHomotopyGroup q)) :
    ∃ (k : K) (y : ToType ((D.obj k).stableHomotopyGroup q)), stableHomotopyGroupMap (c.ι.app k) q y = x := by
  obtain ⟨m, z, rfl⟩ := colim_exists_rep _ x
  obtain ⟨k, z', hz'⟩ := filtered_level_lift hc hinj (stableN0 q + m) (stableS0 q + m) (Additive.toMul z)
  refine ⟨k, colimit.ι ((D.obj k).stableDiagram q) m (Additive.ofMul z'), ?_⟩
  refine (colimMap_ι_apply (stableDiagramMap (c.ι.app k) q) m (Additive.ofMul z')).trans ?_
  exact congrArg (colimit.ι (c.pt.stableDiagram q) m) (congrArg Additive.ofMul hz')


/-! ### Cofans of abelian groups -/

/-- Transport of a coproduct cofan along isomorphisms of summands and of the vertex. -/
def isColimitCofanOfIso {C : Type*} [Category C] {ι : Type*} {A A' : ι → C} {P P' : C}
    {f : ∀ i, A i ⟶ P} (f' : ∀ i, A' i ⟶ P') (h : IsColimit (Cofan.mk P f)) (a : ∀ i, A' i ≅ A i)
    (c : P' ≅ P) (w : ∀ i, f' i ≫ c.hom = (a i).hom ≫ f i) : IsColimit (Cofan.mk P' f') :=
  Cofan.IsColimit.mk _ (fun s => c.hom ≫ Cofan.IsColimit.desc h fun i => (a i).inv ≫ s.inj i)
    (fun s i => by
      change f' i ≫ c.hom ≫ _ = _
      rw [← Category.assoc, w, Category.assoc]
      change (a i).hom ≫ (Cofan.mk P f).inj i ≫ _ = _
      rw [Cofan.IsColimit.fac, Iso.hom_inv_id_assoc])
    (fun s m hm => by
      rw [← Iso.inv_comp_eq]
      refine Cofan.IsColimit.hom_ext h _ _ fun i => ?_
      change f i ≫ c.inv ≫ m = _
      rw [Cofan.IsColimit.fac]
      have hw : f i = (a i).inv ≫ f' i ≫ c.hom := by rw [w, Iso.inv_hom_id_assoc]
      rw [hw, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      exact congrArg ((a i).inv ≫ ·) (hm i))

/-- A map between the vertices of two coproduct cofans compatible with the legs is an isomorphism. -/
theorem isIso_of_cofans {C : Type*} [Category C] {ι : Type*} {A : ι → C} {P P' : C}
    {f : ∀ i, A i ⟶ P} {f' : ∀ i, A i ⟶ P'} (h : IsColimit (Cofan.mk P f)) (h' : IsColimit (Cofan.mk P' f'))
    (m : P ⟶ P') (hm : ∀ i, f i ≫ m = f' i) : IsIso m := by
  have e : m = (h.coconePointUniqueUpToIso h').hom :=
    Cofan.IsColimit.hom_ext h _ _ fun i => by
      change f i ≫ m = f i ≫ _
      rw [hm]
      exact (h.comp_coconePointUniqueUpToIso_hom h' ⟨i⟩).symm
  rw [e]; infer_instance

/-! ### The weak product of symmetric spectra -/

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open scoped StableAdams.IntervalObjectMappingCone ZeroObject

/-- `π_q U` kills zero maps of symmetric spectra. -/
theorem stableHomotopyGroupMap_forget_zero {A B : SymmetricSpectrum} (q : ℤ) :
    stableHomotopyGroupMap (forgetSeq.map (0 : A ⟶ B)) q = 0 := by
  have := forgetSeqAdj.rightAdjoint_preservesLimits
  have hT : IsTerminal (forgetSeq.obj (0 : SymmetricSpectrum)) :=
    IsTerminal.isTerminalObj forgetSeq _ (isZero_zero _).isTerminal
  have hZ : IsZero (forgetSeq.obj (0 : SymmetricSpectrum)) :=
    Spectrum.isZero_zero.of_iso (hT.uniqueUpToIso Spectrum.isZero_zero.isTerminal)
  rw [show (0 : A ⟶ B) = (0 : A ⟶ 0) ≫ (0 : 0 ⟶ B) from zero_comp.symm, Functor.map_comp]
  exact stableHomotopyGroupMap_eq_zero_of_factor hZ _ _ q

variable (R : ℕ → SymmetricSpectrum)

/-- The finite product `∏_{i < N} R_i`. -/
abbrev wP (N : ℕ) : SymmetricSpectrum := ∏ᶜ fun i : Fin N => R i

/-- The truncation `∏_{i < n} R_i ⟶ ∏_{i < m} R_i` (identity entries for `i < min n m`, zero otherwise). -/
def trunc (n m : ℕ) : wP R n ⟶ wP R m :=
  Pi.lift fun i : Fin m => if h : (i : ℕ) < n then Pi.π (fun i : Fin n => R i) ⟨i, h⟩ else 0

@[reassoc (attr := simp)]
theorem trunc_π (n m : ℕ) (i : Fin m) :
    trunc R n m ≫ Pi.π _ i = if h : (i : ℕ) < n then Pi.π (fun i : Fin n => R i) ⟨i, h⟩ else 0 :=
  Pi.lift_comp_π _ _

theorem trunc_comp {n m : ℕ} (h : n ≤ m) (k : ℕ) : trunc R n m ≫ trunc R m k = trunc R n k := by
  refine Pi.hom_ext _ _ fun i => ?_
  rw [Category.assoc, trunc_π, trunc_π]
  by_cases hm : (i : ℕ) < m
  · rw [dite_eq_left hm, trunc_π]
  · have hn : ¬ (i : ℕ) < n := fun h' => hm (lt_of_lt_of_le h' h)
    rw [dite_eq_right hm, dite_eq_right hn, comp_zero]

theorem trunc_self (n : ℕ) : trunc R n n = 𝟙 _ := by
  refine Pi.hom_ext _ _ fun i => ?_
  rw [trunc_π, dite_eq_left i.2, Category.id_comp]

/-- **The weak product sequence** `n ↦ ∏_{i < n} R_i`. -/
def wPD : ℕ ⥤ SymmetricSpectrum where
  obj := wP R
  map {n m} _ := trunc R n m
  map_id n := trunc_self R n
  map_comp {_ _ c} f _ := (trunc_comp R (leOfHom f) c).symm

/-- **The weak product** `colim_n ∏_{i < n} R_i`. -/
abbrev wW : SymmetricSpectrum := colimit (wPD R)

/-- The cocone of truncations onto a finite product. -/
def wRetCocone (N : ℕ) : Cocone (wPD R) where
  pt := wP R N
  ι :=
    { app m := trunc R m N
      naturality a b f := by
        change trunc R a b ≫ trunc R b N = trunc R a N ≫ 𝟙 _
        rw [Category.comp_id]; exact trunc_comp R (leOfHom f) N }

/-- The retraction of the weak product onto a finite product. -/
def wRet (N : ℕ) : wW R ⟶ wP R N := colimit.desc (wPD R) (wRetCocone R N)

@[reassoc (attr := simp)]
theorem ι_wRet (m N : ℕ) : colimit.ι (wPD R) m ≫ wRet R N = trunc R m N :=
  colimit.ι_desc _ _

/-- The insertion `R_i ⟶ ∏_{j < N} R_j`. -/
def ins (N i : ℕ) : R i ⟶ wP R N :=
  Pi.lift fun j : Fin N => if h : (j : ℕ) = i then eqToHom (congrArg R h.symm) else 0

@[reassoc (attr := simp)]
theorem ins_π (N i : ℕ) (j : Fin N) :
    ins R N i ≫ Pi.π _ j = if h : (j : ℕ) = i then eqToHom (congrArg R h.symm) else 0 :=
  Pi.lift_comp_π _ _

theorem ins_trunc {N i : ℕ} (hi : i < N) (M : ℕ) : ins R N i ≫ trunc R N M = ins R M i := by
  refine Pi.hom_ext _ _ fun j => ?_
  rw [Category.assoc, trunc_π, ins_π]
  by_cases hj : (j : ℕ) < N
  · rw [dite_eq_left hj, ins_π]
  · have hji : ¬ (j : ℕ) = i := fun h => hj (h ▸ hi)
    rw [dite_eq_right hj, dite_eq_right hji, comp_zero]

/-- **The comparison from the wedge to the weak product.** -/
def wG : ∐ R ⟶ wW R := Sigma.desc fun i => ins R (i + 1) i ≫ colimit.ι (wPD R) (i + 1)

theorem ι_wG {i N : ℕ} (h : i < N) : Sigma.ι R i ≫ wG R = ins R N i ≫ colimit.ι (wPD R) N := by
  rw [wG, Sigma.ι_desc, ← colimit.w (wPD R) (homOfLE (show i + 1 ≤ N from h))]
  change ins R (i + 1) i ≫ trunc R (i + 1) N ≫ colimit.ι (wPD R) N = _
  erw [← Category.assoc, ins_trunc R (Nat.lt_succ_self i)]

/-- The retraction of the weak product onto a factor. -/
def wR (k : ℕ) : wW R ⟶ R k := wRet R (k + 1) ≫ Pi.π (fun i : Fin (k + 1) => R i) ⟨k, Nat.lt_succ_self k⟩

theorem ι_wG_wR (i k : ℕ) :
    Sigma.ι R i ≫ wG R ≫ wR R k = if h : i = k then eqToHom (congrArg R h) else 0 := by
  rw [← Category.assoc, ι_wG R (Nat.lt_succ_self i), wR]
  erw [Category.assoc, ι_wRet_assoc, ← Category.assoc, ins_trunc R (Nat.lt_succ_self i), ins_π]
  by_cases h : i = k
  · subst h; simp
  · rw [dite_eq_right (Ne.symm h), dite_eq_right h]

/-- `π_q U` of the dependent identity-or-zero matrix entries. -/
theorem stableHomotopyGroupMap_forget_entry (i k : ℕ) (q : ℤ) (a : ToType ((forgetSeq.obj (R i)).stableHomotopyGroup q)) :
    stableHomotopyGroupMap (forgetSeq.map (if h : i = k then eqToHom (congrArg R h) else 0)) q a =
      (DirectSum.of (fun i => ToType ((forgetSeq.obj (R i)).stableHomotopyGroup q)) i a) k := by
  by_cases h : i = k
  · subst h
    simp only [↓reduceDIte, eqToHom_refl, CategoryTheory.Functor.map_id, stableHomotopyGroupMap_id, DirectSum.of_eq_same]
    rfl
  · simp only [h, ↓reduceDIte, stableHomotopyGroupMap_forget_zero]
    exact (DirectSum.of_eq_of_ne (β := fun i => ToType ((forgetSeq.obj (R i)).stableHomotopyGroup q))
      i k a (Ne.symm h)).symm

/-- The canonical map `⊕_i π_q U R_i → π_q U (weak product)`. -/
def wCanon (q : ℤ) : (DirectSum ℕ fun i => ToType ((forgetSeq.obj (R i)).stableHomotopyGroup q)) →+
    ToType ((forgetSeq.obj (wW R)).stableHomotopyGroup q) :=
  DirectSum.toAddMonoid fun i => (stableHomotopyGroupMap (forgetSeq.map (Sigma.ι R i ≫ wG R)) q).hom

theorem wR_wCanon (q : ℤ) (k : ℕ) (z : DirectSum ℕ fun i => ToType ((forgetSeq.obj (R i)).stableHomotopyGroup q)) :
    stableHomotopyGroupMap (forgetSeq.map (wR R k)) q (wCanon R q z) = z k := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero, DirectSum.zero_apply]
  | of j a =>
    rw [wCanon, DirectSum.toAddMonoid_of, ← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, ← Functor.map_comp,
      Category.assoc, ι_wG_wR]
    exact stableHomotopyGroupMap_forget_entry R j k q a
  | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply]

theorem wCanon_injective (q : ℤ) : Function.Injective (wCanon R q) := by
  intro z z' h
  ext k
  rw [← wR_wCanon R q k z, ← wR_wCanon R q k z', h]

/-- The weak product, after `U`, is the levelwise filtered colimit of the finite products. -/
def wWIsColimit : IsColimit (forgetSeq.mapCocone (colimit.cocone (wPD R))) :=
  forgetSeqIsColimit (colimit.isColimit (wPD R))

theorem wW_realInj (k n : ℕ) : Function.Injective (SSet.toTop.map (PtSSet.toSSet.map
    (((forgetSeq.mapCocone (colimit.cocone (wPD R))).ι.app k).f n))) := by
  intro a b h
  have e : ((forgetSeq.mapCocone (colimit.cocone (wPD R))).ι.app k).f n ≫ (forgetSeq.map (wRet R k)).f n = 𝟙 _ := by
    change (forgetSeq.map (colimit.ι (wPD R) k)).f n ≫ (forgetSeq.map (wRet R k)).f n = 𝟙 _
    rw [← comp_f, ← Functor.map_comp, ι_wRet, trunc_self]
    exact congrArg (fun φ => Hom.f φ n) (forgetSeq.map_id _)
  have := congrArg (SSet.toTop.map (PtSSet.toSSet.map ((forgetSeq.map (wRet R k)).f n))) h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    e] at this
  erw [CategoryTheory.Functor.map_id] at this
  exact this

theorem wCanon_surjective (q : ℤ) : Function.Surjective (wCanon R q) := by
  intro y
  obtain ⟨N, w, rfl⟩ := filtered_stable_lift (wWIsColimit R) (wW_realInj R) q y
  have := forgetSeqAdj.rightAdjoint_preservesLimits
  have hP : IsLimit (Fan.mk (forgetSeq.obj (wP R N)) fun j => forgetSeq.map (Pi.π (fun i : Fin N => R i) j)) :=
    isLimitMapConeFanMkEquiv _ _ _ (isLimitOfPreserves forgetSeq (productIsProduct _))
  have hb := bijective_stableHomotopyGroupMap_pi _ hP q
  let wj : ∀ j : Fin N, ToType ((forgetSeq.obj (R j)).stableHomotopyGroup q) := fun j =>
    stableHomotopyGroupMap (forgetSeq.map (Pi.π (fun i : Fin N => R i) j)) q w
  have hw : ∑ j : Fin N, stableHomotopyGroupMap (forgetSeq.map (ins R N j)) q (wj j) = w := by
    refine hb.1 (funext fun k => ?_)
    change stableHomotopyGroupMap (forgetSeq.map (Pi.π (fun i : Fin N => R i) k)) q _ = wj k
    rw [map_sum]
    rw [Finset.sum_eq_single k]
    · rw [← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, ← Functor.map_comp, ins_π, dite_eq_left rfl, eqToHom_refl,
        CategoryTheory.Functor.map_id, stableHomotopyGroupMap_id]
      rfl
    · intro j _ hjk
      have hne : ¬ ((k : ℕ) = j) := fun h => hjk (Fin.ext h).symm
      rw [← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, ← Functor.map_comp, ins_π, dite_eq_right hne,
        stableHomotopyGroupMap_forget_zero]
      rfl
    · intro h; exact absurd (Finset.mem_univ k) h
  refine ⟨∑ j : Fin N, DirectSum.of (fun i => ToType ((forgetSeq.obj (R i)).stableHomotopyGroup q)) j (wj j), ?_⟩
  rw [map_sum, ← hw]
  erw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wCanon, DirectSum.toAddMonoid_of, ι_wG R j.2]
  erw [Functor.map_comp, stableHomotopyGroupMap_comp]
  rfl

/-- **`π_q^{seq} U` takes countable coproducts of symmetric spectra to direct sums**, along the actual
injections (no fibrancy or cofibrancy hypothesis). -/
def piSeqSigmaIsColimit (q : ℤ) :
    IsColimit (Cofan.mk ((piSeq q).obj (∐ R)) fun i => (piSeq q).map (Sigma.ι R i)) := by
  have hG : IsColimit (Cofan.mk (forgetSeq.obj (∐ R)) fun i => forgetSeq.map (Sigma.ι R i)) :=
    isColimitMapCoconeCofanMkEquiv _ _ _ (forgetSeqIsColimit (coproductIsCoproduct R))
  let e := (coproductIsCoproduct fun i => forgetSeq.obj (R i)).coconePointUniqueUpToIso hG
  have he : ∀ i, forgetSeq.map (Sigma.ι R i) ≫ e.inv = Sigma.ι (fun i => forgetSeq.obj (R i)) i := fun i =>
    (coproductIsCoproduct fun i => forgetSeq.obj (R i)).comp_coconePointUniqueUpToIso_inv hG ⟨i⟩
  refine isColimitCofanOfIso _ (countableWedgeIsColimit (fun i => forgetSeq.obj (R i)) q)
    (fun i => Iso.refl _) ((stableFunctor q).mapIso e.symm) fun i => ?_
  change (stableFunctor q).map (forgetSeq.map (Sigma.ι R i)) ≫ (stableFunctor q).map e.inv = 𝟙 _ ≫ _
  rw [← Functor.map_comp, he, Category.id_comp]

/-- The weak product receives the wedge by a `π_q^{seq} U`-isomorphism. -/
theorem isIso_piSeq_wG (q : ℤ) : IsIso ((piSeq q).map (wG R)) := by
  have h1 : IsColimit (Cofan.mk ((piSeq q).obj (wW R)) fun i => (piSeq q).map (Sigma.ι R i ≫ wG R)) :=
    isColimitCofanOfBijective (fun i => (piSeq q).obj (R i)) _ _ ⟨wCanon_injective R q, wCanon_surjective R q⟩
  exact isIso_of_cofans (piSeqSigmaIsColimit R q) h1 _ fun i => (Functor.map_comp _ _ _).symm

/-- Products of `J`-fibrant spectra are `J`-fibrant. -/
theorem rlp_terminal_pi {ι : Type} (A : ι → SymmetricSpectrum) (hA : ∀ i, J.rlp (terminal.from (A i))) :
    J.rlp (terminal.from (∏ᶜ A)) := by
  intro X Y i hi
  have := fun j => hA j i hi
  refine ⟨fun {f g} _ => ?_⟩
  have sq : ∀ j, CommSq (f ≫ Pi.π A j) i (terminal.from (A j)) (terminal.from Y) := fun j =>
    ⟨terminal.hom_ext _ _⟩
  exact ⟨⟨{ l := Pi.lift fun j => (sq j).lift
            fac_left := Pi.hom_ext _ _ fun j => by simp
            fac_right := terminal.hom_ext _ _ }⟩⟩

/-- **The weak product of `J`-fibrant spectra is `J`-fibrant.** -/
theorem wW_rlp (hR : ∀ i, J.rlp (terminal.from (R i))) : J.rlp (terminal.from (wW R)) :=
  rlp_terminal_colimit_of_fp J (fun hf => (genJ_isFinitelyPresentable hf).1) (wPD R)
    fun _ => rlp_terminal_pi _ fun j => hR j

/-- **Countable wedges of `J`-fibrant symmetric spectra are semistable**: the replacement unit
`∐ R ⟶ omegaRep (∐ R)` induces isomorphisms on all ordered sequential groups `π_q^{seq} U`. -/
theorem isIso_piSeq_omegaRepη_sigma (hR : ∀ i, J.rlp (terminal.from (R i))) (q : ℤ) :
    IsIso ((piSeq q).map (omegaRepη.app (∐ R))) := by
  have hg : WOmega (wG R) := WOmega_of_piSeq _ fun q => isIso_piSeq_wG R q
  obtain ⟨hK, hΩ⟩ := (rlp_genJ_terminal_iff_omega _).1 (wW_rlp R hR)
  have h1 := isIso_piSeq_omegaRepη hK hΩ q
  have h2 : IsIso ((piSeq q).map (omegaRep.map (wG R))) := (WOmega_iff_piSeq_omegaRep _).1 hg q
  have h3 := isIso_piSeq_wG R q
  have e : (piSeq q).map (omegaRepη.app (∐ R)) =
      ((piSeq q).map (wG R) ≫ (piSeq q).map (omegaRepη.app (wW R))) ≫ inv ((piSeq q).map (omegaRep.map (wG R))) := by
    rw [trueGroups_naturality, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e]; infer_instance

/-- **The true stable homotopy groups** `π_q U (omegaRep X)` of a symmetric spectrum. -/
def trueGroups (q : ℤ) : SymmetricSpectrum ⥤ AddCommGrpCat.{0} := omegaRep ⋙ piSeq q

/-- **True stable homotopy groups of countable coproducts**: for every family `X : ℕ → SymmetricSpectrum`
(no cofibrancy or fibrancy hypothesis) and every `q : ℤ`, the actual injections exhibit
`π_q U (omegaRep (∐ X))` as the direct sum of the `π_q U (omegaRep X_i)`. Equivalently (unit isomorphisms), it is
the direct sum of the ordered sequential groups of the `J`-fibrant replacements. -/
def trueGroupsSigmaIsColimit (X : ℕ → SymmetricSpectrum) (q : ℤ) :
    IsColimit (Cofan.mk ((trueGroups q).obj (∐ X)) fun i => (trueGroups q).map (Sigma.ι X i)) := by
  let R : ℕ → SymmetricSpectrum := fun i => jRep.obj (X i)
  have hR : ∀ i, J.rlp (terminal.from (R i)) := fun i => jRep_rlp (X i)
  have hRi : ∀ i, IsIso ((piSeq q).map (omegaRepη.app (R i))) := fun i =>
    isIso_piSeq_omegaRepη ((rlp_genJ_terminal_iff_omega _).1 (hR i)).1 ((rlp_genJ_terminal_iff_omega _).1 (hR i)).2 q
  have hW := isIso_piSeq_omegaRepη_sigma R hR q
  have step1 : IsColimit (Cofan.mk ((trueGroups q).obj (∐ R)) fun i => (trueGroups q).map (Sigma.ι R i)) :=
    isColimitCofanOfIso _ (piSeqSigmaIsColimit R q) (fun i => (asIso ((piSeq q).map (omegaRepη.app (R i)))).symm)
      (asIso ((piSeq q).map (omegaRepη.app (∐ R)))).symm fun i => by
        change (piSeq q).map (omegaRep.map (Sigma.ι R i)) ≫ inv ((piSeq q).map (omegaRepη.app (∐ R))) =
          inv ((piSeq q).map (omegaRepη.app (R i))) ≫ (piSeq q).map (Sigma.ι R i)
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, trueGroups_naturality]
        rfl
  let h : ∐ X ⟶ ∐ R := Limits.Sigma.map fun i => jRepη.app (X i)
  have hh : WOmega h := llp_rlp_genJ_le_WOmega _ (MorphismProperty.colimMap _ fun j => jRepη_llp (X j.as))
  have hhi : IsIso ((trueGroups q).map h) := (WOmega_iff_piSeq_omegaRep h).1 hh q
  have hXi : ∀ i, IsIso ((trueGroups q).map (jRepη.app (X i))) := fun i =>
    (WOmega_iff_piSeq_omegaRep _).1 (llp_rlp_genJ_le_WOmega _ (jRepη_llp (X i))) q
  exact isColimitCofanOfIso _ step1 (fun i => asIso ((trueGroups q).map (jRepη.app (X i))))
    (asIso ((trueGroups q).map h)) fun i => by
      change (trueGroups q).map (Sigma.ι X i) ≫ (trueGroups q).map h =
        (trueGroups q).map (jRepη.app (X i)) ≫ (trueGroups q).map (Sigma.ι R i)
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      simp [h]

end StableAdams.SectionedFibrationClassification.CWedge
