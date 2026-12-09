module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.SubsetFormula
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.PosetCellFiltration
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local latching objects of the subset diagram

For a pointed subset `T ⊆ n₊` of rank `k = |T|-1`, the colimit of the subset diagram over the
proper pointed subsets `S ⊊ T` is the latching object `L_k A`, compatibly with the canonical map
to `A(T) = A(k₊)` and naturally in `A` (`belowIso`, `belowIso_latch`, `belowIso_nat`). Hence the
local relative latching map of the subset diagram at `T` is, up to isomorphism, `λ_k(f)`
(`relLatchP_mem_iff`). The colimit over all subsets is `sk_{<b}` at `n₊` (`univIso`).

The proof is the record's subset argument relabelled through `T`'s increasing labelling: the
functor `Ψ_T` from proper subsets of `T` to the comma category `(j₊ → k₊)`, `j < k`, has a left
adjoint (the image in `T`), hence is final.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

noncomputable section

open SubIdx

variable {n b : ℕ}

namespace SubIdx

lemma lt_iff_ssubset (S T : SubIdx n b) : S < T ↔ S.1 ⊂ T.1 := by
  rw [lt_iff_le_and_ne, Finset.ssubset_iff_subset_ne, le_iff]
  exact and_congr_right fun _ => ⟨fun h e => h (Subtype.ext e), fun h e => h (congrArg _ e)⟩

lemma rank_lt_of_lt {S T : SubIdx n b} (h : S < T) : S.rank < T.rank := by
  have := Finset.card_lt_card ((lt_iff_ssubset S T).mp h)
  rw [card_eq, card_eq] at this
  omega

/-- A pointed map with values in `T`, factored through `T`'s labelling, as a pointed map. -/
def factorPt (T : SubIdx n b) {k : ℕ} (g : FinPt.of k ⟶ FinPt.of n) (hg : ∀ x, g.toFun x ∈ T.1) :
    FinPt.of k ⟶ FinPt.of T.rank :=
  ⟨T.factor g.toFun hg, by
    apply T.label.injective
    rw [label_factor, g.map_zero, label_zero]⟩

@[simp] lemma label_factorPt (T : SubIdx n b) {k : ℕ} (g : FinPt.of k ⟶ FinPt.of n)
    (hg : ∀ x, g.toFun x ∈ T.1) (x : Fin (k + 1)) :
    T.label ((T.factorPt g hg).toFun x) = g.toFun x :=
  label_factor T g.toFun hg x

end SubIdx

variable (T : SubIdx n b)

/-- The proper pointed subsets of `T`. -/
abbrev BelowT := Sub (below T)

lemma le_of_below {S : SubIdx n b} (h : S ∈ below T) : S.1 ⊆ T.1 := (le_of_lt h)

/-- `S ⊊ T` in `T`'s labels: the pointed map `(|S|-1)₊ → k₊`. -/
def inT (S : BelowT T) : FinPt.of S.1.rank ⟶ FinPt.of T.rank :=
  T.factorPt S.1.inclS (fun x => le_of_below T S.2 (S.1.label_mem x))

lemma inT_injective (S : BelowT T) : Function.Injective (inT T S).toFun := by
  intro x y h
  have := congrArg T.label h
  rw [inT, label_factorPt, label_factorPt] at this
  exact S.1.label.injective this

/-- The comma object `Ψ_T(S)`. -/
def psiObj (S : BelowT T) : CostructuredArrow (incl T.rank) (FinPt.of T.rank) :=
  CostructuredArrow.mk (Y := tobj T.rank S.1.rank (rank_lt_of_lt S.2)) (inT T S)

lemma hom_ext_psiObj (S : BelowT T) {X : CostructuredArrow (incl T.rank) (FinPt.of T.rank)}
    (φ ψ : X ⟶ psiObj T S) : φ = ψ := by
  apply CostructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  refine FinPt.hom_ext fun x => ?_
  apply inT_injective T S
  have h1 := congrArg (fun g => FinPt.Hom.toFun g x) (CostructuredArrow.w φ)
  have h2 := congrArg (fun g => FinPt.Hom.toFun g x) (CostructuredArrow.w ψ)
  exact h1.trans h2.symm

/-- The comparison map of `Ψ_T` for `S ≤ S'`. -/
def psiMap {S S' : BelowT T} (h : S.1 ≤ S'.1) : psiObj T S ⟶ psiObj T S' :=
  CostructuredArrow.homMk (ObjectProperty.homMk (S'.1.factorPt S.1.inclS
    (fun x => (le_iff _ _).mp h (S.1.label_mem x)))) (by
      refine FinPt.hom_ext fun x => ?_
      apply T.label.injective
      change T.label ((inT T S').toFun ((S'.1.factorPt S.1.inclS _).toFun x)) =
        T.label ((inT T S).toFun x)
      exact (label_factorPt T _ _ _).trans ((label_factorPt S'.1 _ _ x).trans
        (label_factorPt T _ _ x).symm))

/-- `Ψ_T`: proper subsets of `T` as objects of the comma category for the latching object
`L_k`. -/
def psi : BelowT T ⥤ CostructuredArrow (incl T.rank) (FinPt.of T.rank) where
  obj := psiObj T
  map g := psiMap T (leOfHom g)
  map_id _ := hom_ext_psiObj _ _ _ _
  map_comp _ _ := hom_ext_psiObj _ _ _ _

/-- The image in `T` of an incoming map `j₊ → k₊`. -/
def imageT (X : CostructuredArrow (incl T.rank) (FinPt.of T.rank)) : BelowT T :=
  ⟨⟨Finset.univ.image (fun x => T.label (X.hom.toFun x)),
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [X.hom.map_zero, label_zero]⟩,
    (Finset.card_image_le.trans (by
      have h1 : ((incl T.rank).obj X.left).n < T.rank := X.left.property
      have h2 := T.2.2
      have h3 := T.card_eq
      simp only [Finset.card_univ, Fintype.card_fin]
      omega))⟩, by
    show _ < T
    rw [lt_iff_ssubset]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      exact T.label_mem _
    · intro e
      have h1 := Finset.card_image_le (s := Finset.univ)
        (f := fun x => T.label (X.hom.toFun x))
      have h2 : (Finset.univ.image (fun x => T.label (X.hom.toFun x))).card = T.1.card :=
        congrArg Finset.card e
      have h3 : ((incl T.rank).obj X.left).n < T.rank := X.left.property
      have h4 := T.card_eq
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega⟩

lemma imageT_le_of_hom {X : CostructuredArrow (incl T.rank) (FinPt.of T.rank)} {S : BelowT T}
    (φ : X ⟶ psiObj T S) : (imageT T X).1 ≤ S.1 := by
  rw [le_iff]
  intro y hy
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
  have h1 := congrArg (fun g => FinPt.Hom.toFun g x) (CostructuredArrow.w φ)
  change (inT T S).toFun (φ.left.hom.toFun x) = X.hom.toFun x at h1
  rw [← h1]
  convert S.1.label_mem (φ.left.hom.toFun x) using 1
  exact label_factorPt T _ _ _

lemma imageT_mono {X Y : CostructuredArrow (incl T.rank) (FinPt.of T.rank)} (φ : X ⟶ Y) :
    (imageT T X).1 ≤ (imageT T Y).1 := by
  rw [le_iff]
  intro y hy
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨φ.left.hom.toFun x, Finset.mem_univ _, ?_⟩
  have h1 := congrArg (fun g => FinPt.Hom.toFun g x) (CostructuredArrow.w φ)
  change Y.hom.toFun (φ.left.hom.toFun x) = X.hom.toFun x at h1
  rw [h1]

/-- The image functor. -/
def imageTFunctor : CostructuredArrow (incl T.rank) (FinPt.of T.rank) ⥤ BelowT T where
  obj := imageT T
  map φ := homOfLE (imageT_mono T φ)

/-- The factorization of an incoming map through a subset containing its image. -/
def factorThrough {X : CostructuredArrow (incl T.rank) (FinPt.of T.rank)} {S : BelowT T}
    (h : (imageT T X).1 ≤ S.1) : X ⟶ psiObj T S :=
  CostructuredArrow.homMk (ObjectProperty.homMk (S.1.factorPt (X.hom ≫ T.inclS)
    (fun x => (le_iff _ _).mp h (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)))) (by
      refine FinPt.hom_ext fun x => ?_
      apply T.label.injective
      change T.label ((inT T S).toFun ((S.1.factorPt (X.hom ≫ T.inclS) _).toFun x)) =
        T.label (X.hom.toFun x)
      exact (label_factorPt T _ _ _).trans (label_factorPt S.1 _ _ x))

/-- The image is left adjoint to `Ψ_T`. -/
def imageTAdj : imageTFunctor T ⊣ psi T :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X S =>
        { toFun := fun h => factorThrough T (leOfHom h)
          invFun := fun φ => homOfLE (imageT_le_of_hom T φ)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => hom_ext_psiObj _ _ _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => hom_ext_psiObj _ _ _ _ }

instance : (psi T).Final := Functor.final_of_adjunction (imageTAdj T)

/-! ### The local latching object is `L_k A` -/

variable (A : FinPt ⥤ PtSSet.{u})

/-- The subset diagram of a full diagram. -/
abbrev DA (n b : ℕ) (A : FinPt ⥤ PtSSet.{u}) : SubIdx n b ⥤ PtSSet.{u} :=
  subsetDiagram n b ((resLT b).obj A)

/-- The subset diagram of a transformation. -/
def DAmap (n b : ℕ) {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) : DA n b A ⟶ DA n b B :=
  Functor.whiskerLeft (toCostrFunctor n b)
    (Functor.whiskerLeft (CostructuredArrow.proj (incl b) (FinPt.of n)) ((resLT b).map f))

@[simp] lemma DAmap_app (n b : ℕ) {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) (S : SubIdx n b) :
    (DAmap n b f).app S = f.app (FinPt.of S.rank) := rfl

/-- The comparison of the restricted subset diagram with `Ψ_T` composed with the latching
diagram (componentwise identity). -/
def belowDiagIso :
    restr (below T) (DA n b A) ≅
      psi T ⋙ (CostructuredArrow.proj (incl T.rank) (FinPt.of T.rank) ⋙ (resLT T.rank).obj A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {S S'} g => by
    change A.map _ ≫ 𝟙 _ = 𝟙 _ ≫ A.map _
    rw [Category.comp_id, Category.id_comp]
    congr 1)

/-- The latching cocone at `T`, on `L_k A`. -/
def belowCocone : Cocone (restr (below T) (DA n b A)) :=
  (Cocone.precompose (belowDiagIso T A).hom).obj
    (((Functor.LeftExtension.mk _ ((incl T.rank).leftKanExtensionUnit
      ((resLT T.rank).obj A))).coconeAt (FinPt.of T.rank)).whisker (psi T))

lemma belowCocone_pt : (belowCocone T A).pt = latchObj T.rank A := rfl

lemma belowCocone_ι_app (S : BelowT T) :
    (belowCocone T A).ι.app S = latchι T.rank A (psiObj T S) := by
  have : (belowCocone T A).ι.app S = ((Functor.LeftExtension.mk _
      ((incl T.rank).leftKanExtensionUnit ((resLT T.rank).obj A))).coconeAt
        (FinPt.of T.rank)).ι.app (psiObj T S) := Category.id_comp _
  rw [this, latchι, Functor.lanAdjunction_unit]
  rfl

/-- The local latching cocone is a colimit. -/
def isColimitBelowCocone : IsColimit (belowCocone T A) :=
  (IsColimit.precomposeHomEquiv (belowDiagIso T A) _).symm
    ((Functor.Final.isColimitWhiskerEquiv (psi T) _).symm
      ((incl T.rank).isPointwiseLeftKanExtensionLeftKanExtensionUnit _ (FinPt.of T.rank)))

/-- `colim_{S ⊊ T} A(S) ≅ L_k A`. -/
def belowIso : colD (below T) (DA n b A) ≅ latchObj T.rank A :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimitBelowCocone T A)

@[reassoc]
lemma ιD_belowIso (S : SubIdx n b) (hS : S ∈ below T) :
    ιD (below T) (DA n b A) S hS ≫ (belowIso T A).hom = latchι T.rank A (psiObj T ⟨S, hS⟩) :=
  (IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _).trans (belowCocone_ι_app T A ⟨S, hS⟩)

/-- Compatibility with the canonical maps to `A(T) = A(k₊)`. -/
lemma belowIso_latch :
    (belowIso T A).hom ≫ (latchMap T.rank A).hom = latchP (DA n b A) T := by
  apply colD_hom_ext
  intro S hS
  rw [ιD_belowIso_assoc]
  erw [latchι_latchMap, ιD_latchP]
  rfl

lemma latchι_nat (k : ℕ) {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B)
    (i : CostructuredArrow (incl k) (FinPt.of k)) :
    latchι k A i ≫ (latchFunctor k A f).hom = f.app i.left.obj ≫ latchι k B i := by
  unfold latchι
  change _ ≫ (latchDiag k A).map i.hom ≫ ((skLT k).map ((resLT k).map f)).app (FinPt.of k) = _
  rw [((skLT k).map ((resLT k).map f)).naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (congrArg (fun ψ => NatTrans.app ψ i.left)
    ((skAdj.{u} k).unit.naturality ((resLT k).map f))).symm

/-- Naturality of `belowIso`. -/
lemma belowIso_nat {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) :
    colF (below T) (DAmap n b f) ≫ (belowIso T B).hom =
      (belowIso T A).hom ≫ (latchFunctor T.rank A f).hom := by
  apply colD_hom_ext
  intro S hS
  rw [ιD_colF_assoc, ιD_belowIso, ιD_belowIso_assoc]
  erw [latchι_nat]
  rfl

/-- Membership of a pushout-descended map is invariant under isomorphisms of spans. -/
lemma mem_desc_iff_of_iso (T' : MorphismProperty PtSSet.{u}) [T'.RespectsIso]
    {Z₁ X₁ Y₁ Z₂ X₂ Y₂ W : PtSSet.{u}}
    (f₁ : Z₁ ⟶ X₁) (g₁ : Z₁ ⟶ Y₁) (f₂ : Z₂ ⟶ X₂) (g₂ : Z₂ ⟶ Y₂)
    (eZ : Z₁ ≅ Z₂) (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (hf : f₁ ≫ eX.hom = eZ.hom ≫ f₂) (hg : g₁ ≫ eY.hom = eZ.hom ≫ g₂)
    (a₂ : X₂ ⟶ W) (b₂ : Y₂ ⟶ W) (w₂ : f₂ ≫ a₂ = g₂ ≫ b₂)
    (a₁ : X₁ ⟶ W) (b₁ : Y₁ ⟶ W) (w₁ : f₁ ≫ a₁ = g₁ ≫ b₁)
    (ha : a₁ = eX.hom ≫ a₂) (hb : b₁ = eY.hom ≫ b₂) :
    T' (pushout.desc a₁ b₁ w₁) ↔ T' (pushout.desc a₂ b₂ w₂) := by
  have hf' : f₂ ≫ eX.inv = eZ.inv ≫ f₁ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hf, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hg' : g₂ ≫ eY.inv = eZ.inv ≫ g₁ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hg, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let e : pushout f₁ g₁ ≅ pushout f₂ g₂ :=
    { hom := pushout.map _ _ _ _ eX.hom eY.hom eZ.hom hf hg
      inv := pushout.map _ _ _ _ eX.inv eY.inv eZ.inv hf' hg'
      hom_inv_id := by
        apply pushout.hom_ext
        · rw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, Iso.hom_inv_id_assoc,
            Category.comp_id]
        · rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, Iso.hom_inv_id_assoc,
            Category.comp_id]
      inv_hom_id := by
        apply pushout.hom_ext
        · rw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, Iso.inv_hom_id_assoc,
            Category.comp_id]
        · rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, Iso.inv_hom_id_assoc,
            Category.comp_id] }
  refine (T'.arrow_mk_iso_iff (Arrow.isoMk e (Iso.refl W) ?_))
  dsimp only [Arrow.mk_hom, Arrow.mk_left, Arrow.mk_right, Iso.refl_hom]
  rw [Category.comp_id]
  apply pushout.hom_ext
  · rw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, pushout.inl_desc, ha]
  · rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, pushout.inr_desc, hb]

/-- **The local relative latching map at `T` is `λ_k(f)`**: membership in any iso-closed class
agrees. -/
lemma relLatchP_mem_iff (T' : MorphismProperty PtSSet.{u}) [T'.RespectsIso]
    {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) :
    T' (relLatchP T (DAmap n b f)) ↔ T' (relLatch T.rank f) :=
  mem_desc_iff_of_iso T' _ _ _ _ (belowIso T A) (Iso.refl _) (belowIso T B)
    ((Category.comp_id _).trans (belowIso_latch T A).symm) (belowIso_nat T f)
    _ _ _ _ _ _ (Category.id_comp _).symm (belowIso_latch T B).symm

/-! ### The total colimit is `sk_{<b}` at `n₊` -/

variable (n b) in
/-- The full subposet. -/
def toUniv : SubIdx n b ⥤ Sub (Set.univ : Set (SubIdx n b)) where
  obj p := ⟨p, Set.mem_univ _⟩
  map g := homOfLE (leOfHom g)

variable (n b) in
/-- The inclusion of the full subposet is a right adjoint, hence final. -/
def univAdj : toUniv n b ⊣ subι (Set.univ : Set (SubIdx n b)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun h => homOfLE (leOfHom h)
          invFun := fun h => homOfLE (leOfHom h)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

instance : (subι (Set.univ : Set (SubIdx n b))).Final := Functor.final_of_adjunction (univAdj n b)

variable (n b) in
/-- `colim` over all subsets is `(sk_{<b} A)(n₊)`. -/
def univIso : colD (Set.univ : Set (SubIdx n b)) (DA n b A) ≅
    ((skLT b).obj ((resLT b).obj A)).obj (FinPt.of n) :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    ((Functor.Final.isColimitWhiskerEquiv (subι Set.univ) _).symm
      (isColimitSubsetCocone n b ((resLT b).obj A)))

@[reassoc]
lemma ιD_univIso (S : SubIdx n b) (hS : S ∈ (Set.univ : Set (SubIdx n b))) :
    ιD Set.univ (DA n b A) S hS ≫ (univIso n b A).hom = subsetLeg n b ((resLT b).obj A) S :=
  (IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _).trans
    (subsetCocone_ι_app n b ((resLT b).obj A) S)

variable (n b) in
/-- The total colimit map is `sk_{<b} f` at `n₊`, as arrows. -/
def univArrowIso {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) :
    Arrow.mk (colF (Set.univ : Set (SubIdx n b)) (DAmap n b f)) ≅
      Arrow.mk (((skLT b).map ((resLT b).map f)).app (FinPt.of n)) :=
  Arrow.isoMk (univIso n b A) (univIso n b B) (by
    apply colD_hom_ext
    intro S hS
    simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
    rw [ιD_colF_assoc, ιD_univIso, ιD_univIso_assoc]
    erw [subsetLeg_naturality]
    rfl)

end

end StableAdams.SectionedFibrationClassification.BFGamma
