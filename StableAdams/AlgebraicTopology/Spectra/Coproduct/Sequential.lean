module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FilteredColimit
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.FilteredColimit
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable homotopy groups of countable wedges of sequential spectra

For an arbitrary family `E : ℕ → Spectrum` (strict sequential simplicial spectra, no connectivity or finiteness
assumption) and every `q : ℤ`:

* `isColimitCofanOfBijective`: a cofan of commutative groups is a coproduct when the canonical map from the direct sum
  is bijective;
* `subW`, `subJ`, `subT`, `stages`, **`stagesIsColimit`**: the countable wedge `∐ E` is the filtered union (over
  `ULift (Finset ℕ)`) of its finite subwedges, along the actual coproduct inclusions; `stageSSetIsColimit`: levelwise
  in simplicial sets;
* **`finite_factor`**, **`compact_lift`**: maps from finite simplicial sets, and compact maps into the realization,
  factor through a finite subwedge (`KanCx.exists_factor`, `CompactFactor.compact_factor`);
* `subR`, `subJ_subR`, `realJ_injective`: the subwedge inclusions are split, so realized basepoints are transported;
  **`level_lift`**, **`stable_lift`**: every level and every stable class of `∐ E` comes from a finite subwedge;
* `retr`, `canon`, **`canon_injective`**: the canonical map `⊕ π_q E_i → π_q (∐ E)` is injective (retractions,
  `stableHomotopyGroupMap_zero`); `mem_range_canon_of_subW`: classes from a finite subwedge lie in its image (the finite
  wedge theorem `bijective_stableHomotopyGroupMap_sigma`);
* **`countableWedgeIsColimit`**: the actual injections exhibit `π_q(∐ E)` as the coproduct of the `π_q(E i)`.
-/

open CategoryTheory Limits Simplicial Topology
open scoped Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CWedge

/-- **A cofan of commutative groups is a coproduct when the canonical map from the direct sum is bijective.** -/
def isColimitCofanOfBijective {ι : Type} [DecidableEq ι] (A : ι → AddCommGrpCat.{u}) (C : AddCommGrpCat.{u})
    (f : ∀ i, A i ⟶ C)
    (h : Function.Bijective (DirectSum.toAddMonoid (fun i => (f i).hom) : (DirectSum ι fun i => A i) →+ C)) :
    IsColimit (Cofan.mk C f) := by
  let e := AddEquiv.ofBijective _ h
  have he : ∀ i (a : A i), e.symm (f i a) = DirectSum.of (fun i => (A i : Type u)) i a := by
    intro i a
    apply e.injective
    rw [AddEquiv.apply_symm_apply]
    exact (DirectSum.toAddMonoid_of (fun i => (f i).hom) i a).symm
  refine Cofan.IsColimit.mk _ (fun s => AddCommGrpCat.ofHom
      ((DirectSum.toAddMonoid fun i => (s.inj i).hom).comp e.symm.toAddMonoidHom)) (fun s i => ?_)
    (fun s m hm => ?_)
  · ext a
    change DirectSum.toAddMonoid (fun i => (s.inj i).hom) (e.symm (f i a)) = s.inj i a
    rw [he]
    exact DirectSum.toAddMonoid_of (fun i => (s.inj i).hom) i a
  · ext x
    obtain ⟨z, rfl⟩ := e.surjective x
    change m.hom (e z) = DirectSum.toAddMonoid (fun i => (s.inj i).hom) (e.symm (e z))
    rw [AddEquiv.symm_apply_apply]
    have : m.hom.comp e.toAddMonoidHom = DirectSum.toAddMonoid fun i => (s.inj i).hom := by
      refine DirectSum.addHom_ext fun i a => ?_
      change m.hom (DirectSum.toAddMonoid (fun i => (f i).hom) (DirectSum.of _ i a)) = _
      rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
      exact ConcreteCategory.congr_hom (hm i) a
    exact DFunLike.congr_fun this z



open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts

variable (E : ℕ → Spectrum.{u})

/-- The finite subwedge over `F`. -/
abbrev subW (F : Finset ℕ) : Spectrum.{u} := ∐ fun i : F => E i

/-- Its actual inclusion into the countable wedge. -/
def subJ (F : Finset ℕ) : subW E F ⟶ ∐ E := Sigma.desc fun i => Sigma.ι E i.1

@[reassoc (attr := simp)]
theorem ι_subJ (F : Finset ℕ) (i : F) : Sigma.ι (fun i : F => E i) i ≫ subJ E F = Sigma.ι E i.1 :=
  Sigma.ι_desc _ _

/-- The inclusion of finite subwedges. -/
def subT {F F' : Finset ℕ} (h : F ⊆ F') : subW E F ⟶ subW E F' :=
  Sigma.desc fun i => Sigma.ι (fun i : F' => E i) ⟨i.1, h i.2⟩

@[reassoc (attr := simp)]
theorem ι_subT {F F' : Finset ℕ} (h : F ⊆ F') (i : F) :
    Sigma.ι (fun i : F => E i) i ≫ subT E h = Sigma.ι (fun i : F' => E i) ⟨i.1, h i.2⟩ :=
  Sigma.ι_desc _ _

@[reassoc (attr := simp)]
theorem subT_subJ {F F' : Finset ℕ} (h : F ⊆ F') : subT E h ≫ subJ E F' = subJ E F :=
  Sigma.hom_ext _ _ fun i => by simp

/-- The filtered index category of finite subsets. -/
abbrev FinIdx : Type u := ULift.{u} (Finset ℕ)

theorem finIdx_le {F F' : FinIdx.{u}} (h : F ⟶ F') : F.down ⊆ F'.down := by
  have h' : F ≤ F' := leOfHom h
  exact h'

/-- **The finite subwedge diagram.** -/
def stages : FinIdx.{u} ⥤ Spectrum.{u} where
  obj F := subW E F.down
  map h := subT E (finIdx_le h)
  map_id F := Sigma.hom_ext _ _ fun i => by simp
  map_comp f g := Sigma.hom_ext _ _ fun i => by simp

/-- The cocone of actual subwedge inclusions. -/
def stagesCocone : Cocone (stages E) where
  pt := ∐ E
  ι := { app F := subJ E F.down, naturality _ _ h := by simp [stages] }

/-- **The countable wedge is the filtered union of its finite subwedges.** -/
def stagesIsColimit : IsColimit (stagesCocone E) where
  desc s := Sigma.desc fun i => Sigma.ι (fun j : ({i} : Finset ℕ) => E j) ⟨i, Finset.mem_singleton_self i⟩ ≫
    s.ι.app (ULift.up {i})
  fac s F := by
    refine Sigma.hom_ext _ _ fun j => ?_
    change Sigma.ι _ j ≫ subJ E F.down ≫ _ = _
    rw [ι_subJ_assoc, Sigma.ι_desc]
    have hj : ({j.1} : Finset ℕ) ⊆ F.down := Finset.singleton_subset_iff.2 j.2
    have hw : subT E hj ≫ s.ι.app F = s.ι.app (ULift.up {j.1}) := by
      have := s.ι.naturality (homOfLE (show (ULift.up {j.1} : FinIdx.{u}) ≤ F from hj))
      exact this.trans (Category.comp_id _)
    erw [← hw, ι_subT_assoc]
  uniq s m hm := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_desc, ← hm (ULift.up {i})]
    change _ = _ ≫ subJ E {i} ≫ m
    erw [ι_subJ_assoc]


/-- The level-`n` underlying simplicial sets of the subwedges, as a filtered diagram. -/
abbrev stageSSet (n : ℕ) : FinIdx.{u} ⥤ SSet.{u} := stages E ⋙ level n ⋙ PtSSet.toSSet

/-- At each level the countable wedge is the filtered colimit of its finite subwedges. -/
def stageSSetIsColimit (n : ℕ) : IsColimit ((level n ⋙ PtSSet.toSSet).mapCocone (stagesCocone E)) :=
  isColimitOfPreserves (level n ⋙ PtSSet.toSSet) (stagesIsColimit E)

/-- **A map from a finite simplicial set into a level of the countable wedge factors through a finite subwedge.** -/
theorem finite_factor (n : ℕ) (A : SSet.{u}) [A.Finite] (f : A ⟶ PtSSet.toSSet.obj ((∐ E).E n)) :
    ∃ (F : Finset ℕ) (g : A ⟶ PtSSet.toSSet.obj ((subW E F).E n)),
      g ≫ PtSSet.toSSet.map ((subJ E F).f n) = f := by
  let e := (stageSSetIsColimit E n).coconePointUniqueUpToIso (colimit.isColimit (stageSSet E n))
  obtain ⟨j, g, hg⟩ := KanCx.exists_factor (stageSSet E n) A (f ≫ e.hom)
  refine ⟨j.down, g, ?_⟩
  have h := (stageSSetIsColimit E n).comp_coconePointUniqueUpToIso_inv (colimit.isColimit (stageSSet E n)) j
  have h2 : g ≫ colimit.ι (stageSSet E n) j ≫ e.inv = f :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) hg).trans
      ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) e.hom_inv_id).trans (Category.comp_id _))))
  exact (congrArg (g ≫ ·) h.symm).trans h2

/-- **Compact maps into a level of the countable wedge lift to a finite subwedge.** -/
theorem compact_lift (n : ℕ) {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (f : C(T, |PtSSet.toSSet.obj ((∐ E).E n)|)) :
    ∃ (F : Finset ℕ) (g : C(T, |PtSSet.toSSet.obj ((subW E F).E n)|)),
      ∀ t, SSet.toTop.map (PtSSet.toSSet.map ((subJ E F).f n)) (g t) = f t := by
  obtain ⟨A, hA, gA, hg⟩ := CompactFactor.compact_factor f
  obtain ⟨F, g, hgF⟩ := finite_factor E n (A : SSet.{u}) A.ι
  refine ⟨F, (SSet.toTop.map g).hom.comp gA, fun t => ?_⟩
  rw [← hg t, ← hgF, Functor.map_comp]
  rfl

/-- The retraction of the countable wedge onto a summand. -/
def retr (i : ℕ) : ∐ E ⟶ E i := Sigma.desc fun j => if h : j = i then eqToHom (congrArg E h) else 0

theorem ι_retr (i j : ℕ) : Sigma.ι E j ≫ retr E i = if h : j = i then eqToHom (congrArg E h) else 0 :=
  Sigma.ι_desc _ _

/-- The canonical map `⊕_i π_q E_i → π_q (∐ E)`. -/
def canon (q : ℤ) : (DirectSum ℕ fun i => ToType ((E i).stableHomotopyGroup q)) →+
    ToType ((∐ E).stableHomotopyGroup q) :=
  DirectSum.toAddMonoid fun i => (stableHomotopyGroupMap (Sigma.ι E i) q).hom

theorem retr_canon_of (q : ℤ) (i j : ℕ) (a : ToType ((E j).stableHomotopyGroup q)) :
    stableHomotopyGroupMap (retr E i) q (canon E q (DirectSum.of _ j a)) = (DirectSum.of (fun i => ToType ((E i).stableHomotopyGroup q)) j a) i := by
  rw [canon, DirectSum.toAddMonoid_of, ← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, ι_retr]
  by_cases h : j = i
  · subst h
    simp only [↓reduceDIte, eqToHom_refl, stableHomotopyGroupMap_id, DirectSum.of_eq_same]
    rfl
  · simp only [h, ↓reduceDIte, stableHomotopyGroupMap_zero]
    exact (DirectSum.of_eq_of_ne (β := fun i => ToType ((E i).stableHomotopyGroup q)) j i a (Ne.symm h)).symm

theorem retr_canon (q : ℤ) (i : ℕ) (z : DirectSum ℕ fun i => ToType ((E i).stableHomotopyGroup q)) :
    stableHomotopyGroupMap (retr E i) q (canon E q z) = z i := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero, DirectSum.zero_apply]
  | of j a => exact retr_canon_of E q i j a
  | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply]

/-- **The canonical map is injective** (split by the retractions). -/
theorem canon_injective (q : ℤ) : Function.Injective (canon E q) := by
  intro z z' h
  ext i
  rw [← retr_canon E q i z, ← retr_canon E q i z', h]


/-- Elements in the image of a finite subwedge are in the image of the canonical map. -/
theorem mem_range_canon_of_subW (q : ℤ) (F : Finset ℕ) (y : ToType ((subW E F).stableHomotopyGroup q)) :
    stableHomotopyGroupMap (subJ E F) q y ∈ Set.range (canon E q) := by
  obtain ⟨a, rfl⟩ := (bijective_stableHomotopyGroupMap_sigma (Sigma.ι (fun i : F => E i)) (coproductIsCoproduct _) q).2 y
  refine ⟨∑ j : F, DirectSum.of (fun i => ToType ((E i).stableHomotopyGroup q)) j.1 (a j), ?_⟩
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [canon, DirectSum.toAddMonoid_of, ← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, ι_subJ]

/-- **Reduction to finite support**: if every class of `π_q(∐ E)` comes from a finite subwedge, the actual inclusions
exhibit `π_q(∐ E)` as the coproduct of the `π_q(E_i)`. -/
def isColimit_of_finiteSupport (q : ℤ)
    (hS : ∀ x : ToType ((∐ E).stableHomotopyGroup q), ∃ (F : Finset ℕ)
      (y : ToType ((subW E F).stableHomotopyGroup q)), stableHomotopyGroupMap (subJ E F) q y = x) :
    IsColimit (Cofan.mk ((stableFunctor q).obj (∐ E)) fun i => (stableFunctor q).map (Sigma.ι E i)) :=
  isColimitCofanOfBijective (fun i => (stableFunctor q).obj (E i)) _ _
    ⟨canon_injective E q, fun x => by
      obtain ⟨F, y, rfl⟩ := hS x
      exact mem_range_canon_of_subW E q F y⟩


/-- The retraction of the countable wedge onto a finite subwedge. -/
def subR (F : Finset ℕ) : ∐ E ⟶ subW E F :=
  Sigma.desc fun i => if h : i ∈ F then Sigma.ι (fun i : F => E i) ⟨i, h⟩ else 0

@[reassoc (attr := simp)]
theorem subJ_subR (F : Finset ℕ) : subJ E F ≫ subR E F = 𝟙 _ :=
  Sigma.hom_ext _ _ fun j => by
    rw [ι_subJ_assoc, subR, Sigma.ι_desc, Category.comp_id]
    simp only [j.2, ↓reduceDIte]

/-- The realized inclusion of a finite subwedge is injective (it has a retraction). -/
theorem realJ_injective (F : Finset ℕ) (n : ℕ) :
    Function.Injective (SSet.toTop.map (PtSSet.toSSet.map ((subJ E F).f n))) := by
  intro a b h
  have e : (subJ E F).f n ≫ (subR E F).f n = 𝟙 _ := by
    rw [← comp_f, subJ_subR, id_f]
  have := congrArg (SSet.toTop.map (PtSSet.toSSet.map ((subR E F).f n))) h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, e,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at this
  exact this

/-- **Every level homotopy class of the countable wedge comes from a finite subwedge** (compact support of a
representative, with its basepoint transported along the injective realized inclusion). -/
theorem level_lift (n s : ℕ)
    (c : HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj ((∐ E).E n)|) ((∐ E).rb n)) :
    ∃ (F : Finset ℕ) (c' : HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj ((subW E F).E n)|) ((subW E F).rb n)),
      levelHom (subJ E F) n s c' = c := by
  induction c using Quotient.inductionOn with | h p => ?_
  obtain ⟨F, g, hg⟩ := compact_lift E n p.1
  have hb : ∀ t ∈ Cube.boundary (Fin (s + 2)), g t = (subW E F).rb n := fun t ht =>
    realJ_injective E F n ((hg t).trans ((p.2 t ht).trans (realMap (subJ E F) n).map_pt.symm))
  refine ⟨F, Quotient.mk _ ⟨g, hb⟩, ?_⟩
  exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext hg))

/-- **Every stable homotopy class of the countable wedge comes from a finite subwedge.** -/
theorem stable_lift (q : ℤ) (x : ToType ((∐ E).stableHomotopyGroup q)) :
    ∃ (F : Finset ℕ) (y : ToType ((subW E F).stableHomotopyGroup q)), stableHomotopyGroupMap (subJ E F) q y = x := by
  obtain ⟨k, c, rfl⟩ := colim_exists_rep _ x
  obtain ⟨F, c', hc'⟩ := level_lift E (stableN0 q + k) (stableS0 q + k) (Additive.toMul c)
  refine ⟨F, colimit.ι ((subW E F).stableDiagram q) k (Additive.ofMul c'), ?_⟩
  refine (colimMap_ι_apply (stableDiagramMap (subJ E F) q) k (Additive.ofMul c')).trans ?_
  exact congrArg (colimit.ι ((∐ E).stableDiagram q) k) (congrArg Additive.ofMul hc')

/-- **Countable wedges of spectra**: for every family `E : ℕ → Spectrum` and every `q : ℤ`, the actual coproduct
injections exhibit `π_q(∐ E)` as the coproduct of the `π_q(E i)`. -/
def countableWedgeIsColimit (q : ℤ) :
    IsColimit (Cofan.mk ((stableFunctor q).obj (∐ E)) fun i => (stableFunctor q).map (Sigma.ι E i)) :=
  isColimit_of_finiteSupport E q (stable_lift E q)

end StableAdams.SectionedFibrationClassification.CWedge
