module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.QuotientFormula
public import Aesop.BuiltinRules
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The equivariant one-degree extension

Record `bf-gamma-equivariant-one-degree-extension`: a diagram `D` on ranks `< n` extends to
rank `n` precisely by choosing a pointed `Σₙ`-object `Z` and equivariant maps
`L_n D → Z → M_n D` whose composite is the canonical map; natural transformations between
extensions are exactly a lower transformation plus an equivariant map at `n` making the latching
and matching squares commute. Every map of `𝓕_{≤ n}` is included (in particular every
noninvertible endomorphism of `n₊`).

Formally: the category `ExtData n` of such data, and the restriction functor
`extRes n : (𝓕_{≤ n} ⥤ PtSSet) ⥤ ExtData n` (lower restriction, value at `n₊` with its
automorphism action, latching and matching maps given by the actual structure maps) is an
equivalence of categories (`extRes_isEquivalence`).

Proof (the record's): the inverse glues `D`, `Z`, `a`, `b`; a map from lower rank into `n` uses
the latching components, a map from `n` to lower rank the matching components, a permutation the
action, and a noninvertible `g : n₊ → n₊` the composite through its kernel quotient
`n₊ → n₊/ker g → n₊` (`endoMap`). Any factorization of `g` through a lower rank gives the same map
(`factor_indep`), which proves functoriality; a natural transformation is checked on the same
cases. To keep objects strict the gluing is done on the induced category `ExtIdx n` with object
type `(𝓕_{< n}) ⊕ Unit`, which is equivalent to `𝓕_{≤ n}` (`extIdxFun`).
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

noncomputable section

namespace OneDeg

variable {n : ℕ}

/-! ### Self-maps of `n₊` -/

/-- The automorphism of `n₊` given by a bijective pointed self-map. -/
def autOf (g : FinPt.of n ⟶ FinPt.of n) (hg : Function.Bijective g.toFun) : Sym n where
  asIso :=
    { hom := g
      inv := ⟨(Equiv.ofBijective _ hg).symm, (Equiv.symm_apply_eq _).mpr g.map_zero.symm⟩
      hom_inv_id := FinPt.hom_ext fun x => (Equiv.ofBijective _ hg).symm_apply_apply x
      inv_hom_id := FinPt.hom_ext fun x => (Equiv.ofBijective _ hg).apply_symm_apply x }

@[simp] lemma autOf_hom (g : FinPt.of n ⟶ FinPt.of n) (hg : Function.Bijective g.toFun) :
    (autOf g hg).asIso.hom = g := rfl

lemma autOf_self (σ : Sym n) (h : Function.Bijective σ.asIso.hom.toFun) : autOf σ.asIso.hom h = σ :=
  Aut.ext (Iso.ext rfl)

lemma bijective_sym (σ : Sym n) : Function.Bijective σ.asIso.hom.toFun := by
  refine Function.bijective_iff_has_inverse.mpr ⟨σ.asIso.inv.toFun, fun x => ?_, fun x => ?_⟩
  · exact congrArg (fun φ => FinPt.Hom.toFun φ x) σ.asIso.hom_inv_id
  · exact congrArg (fun φ => FinPt.Hom.toFun φ x) σ.asIso.inv_hom_id

/-- A self-map of `n₊` factoring through a lower rank is not bijective. -/
lemma not_bijective_of_factor {Y : FinPt} (hY : Y.n < n) (p : FinPt.of n ⟶ Y)
    (i : Y ⟶ FinPt.of n) : ¬ Function.Bijective (p ≫ i).toFun := by
  intro h
  have hp : Function.Injective p.toFun := fun x y hxy => h.1 (by
    change i.toFun (p.toFun x) = i.toFun (p.toFun y)
    rw [hxy])
  have := Fintype.card_le_of_injective _ hp
  simp only [Fintype.card_fin] at this
  omega

/-- The kernel quotient of a non-bijective self-map, as a proper quotient of `n₊`. -/
def kerIdx (g : FinPt.of n ⟶ FinPt.of n) (hg : ¬ Function.Bijective g.toFun) : QuotIdx n n :=
  ⟨Setoid.ker g.toFun, (card_reps_le_iff_ne_bot n _).mpr fun h => hg
    (Finite.injective_iff_bijective.mp (Setoid.ker_eq_bot_iff.mp h))⟩

/-- Descend a map constant on classes to the labelled quotient, with arbitrary target. -/
def descTo {b : ℕ} (ρ : QuotIdx n b) {Y : FinPt} (h : FinPt.of n ⟶ Y) :
    FinPt.of ρ.rank ⟶ Y :=
  ⟨fun j => h.toFun (ρ.qlabel j), by rw [QuotIdx.qlabel_zero, h.map_zero]⟩

lemma quot_descTo {b : ℕ} (ρ : QuotIdx n b) {Y : FinPt} (h : FinPt.of n ⟶ Y)
    (hc : ∀ x y, ρ.1 x y → h.toFun x = h.toFun y) : ρ.quot ≫ descTo ρ h = h :=
  FinPt.hom_ext fun x => by
    change h.toFun (ρ.qlabel (ρ.classIdx x)) = h.toFun x
    rw [QuotIdx.qlabel_classIdx]
    exact hc _ _ (ρ.1.symm' (minRep_rel ρ.1 x))

lemma kerIdx_fac (g : FinPt.of n ⟶ FinPt.of n) (hg : ¬ Function.Bijective g.toFun) :
    (kerIdx g hg).quot ≫ descTo (kerIdx g hg) g = g :=
  quot_descTo _ _ fun _ _ h => Setoid.ker_def.mp h

/-! ### Latching and matching of a truncated diagram -/

variable (D : FinPtLT n ⥤ PtSSet.{u})

/-- `L_n D` with its `Σₙ` action. -/
abbrev tLatch : Action PtSSet.{u} (Sym n) := actOf ((skLT n).obj D) n

/-- `M_n D` with its `Σₙ` action. -/
abbrev tMatch : Action PtSSet.{u} (Sym n) := actOf ((cskLT n).obj D) n

/-- The latching leg at an incoming `i : k₊ → n₊`. -/
def tLatchι (i : CostructuredArrow (incl n) (FinPt.of n)) : D.obj i.left ⟶ (tLatch D).V :=
  ((skAdj.{u} n).unit.app D).app i.left ≫ ((skLT n).obj D).map i.hom

/-- The matching leg at an outgoing `p : n₊ → l₊`. -/
def tMatchπ (p : StructuredArrow (FinPt.of n) (incl n)) : (tMatch D).V ⟶ D.obj p.right :=
  ((cskLT n).obj D).map p.hom ≫ ((cskAdj.{u} n).counit.app D).app p.right

/-- The pointwise colimit presenting `L_n D`. -/
def hcL : IsColimit ((Functor.LeftExtension.mk ((incl n).leftKanExtension D)
    ((incl n).leftKanExtensionUnit D)).coconeAt (FinPt.of n)) :=
  (incl n).isPointwiseLeftKanExtensionLeftKanExtensionUnit D (FinPt.of n)

/-- The pointwise limit presenting `M_n D`. -/
def hcM : IsLimit ((Functor.RightExtension.mk _ ((incl n).ranCounit.app D)).coneAt
    (FinPt.of n)) :=
  (incl n).isPointwiseRightKanExtensionRanCounit D (FinPt.of n)

variable {D}

lemma tLatchι_w {i i' : CostructuredArrow (incl n) (FinPt.of n)} (g : i ⟶ i') :
    D.map g.left ≫ tLatchι D i' = tLatchι D i :=
  ((Functor.LeftExtension.mk ((incl n).leftKanExtension D)
    ((incl n).leftKanExtensionUnit D)).coconeAt (FinPt.of n)).w g

lemma tMatchπ_w {p p' : StructuredArrow (FinPt.of n) (incl n)} (g : p ⟶ p') :
    tMatchπ D p ≫ D.map g.right = tMatchπ D p' :=
  ((Functor.RightExtension.mk _ ((incl n).ranCounit.app D)).coneAt (FinPt.of n)).w g

lemma tLatch_hom_ext {W : PtSSet.{u}} {g h : (tLatch D).V ⟶ W}
    (w : ∀ i, tLatchι D i ≫ g = tLatchι D i ≫ h) : g = h := (hcL D).hom_ext w

lemma tMatch_hom_ext {W : PtSSet.{u}} {g h : W ⟶ (tMatch D).V}
    (w : ∀ p, g ≫ tMatchπ D p = h ≫ tMatchπ D p) : g = h := (hcM D).hom_ext w

/-- Maps out of `L_n D` from compatible legs. -/
def tLatchDesc {W : PtSSet.{u}}
    (leg : ∀ i : CostructuredArrow (incl n) (FinPt.of n), D.obj i.left ⟶ W)
    (hw : ∀ ⦃i i' : CostructuredArrow (incl n) (FinPt.of n)⦄ (g : i ⟶ i'),
      D.map g.left ≫ leg i' = leg i) : (tLatch D).V ⟶ W :=
  (hcL D).desc (Cocone.mk W ⟨leg, fun _ _ g => (hw g).trans (Category.comp_id _).symm⟩)

@[reassoc (attr := simp)]
lemma tLatchι_desc {W : PtSSet.{u}}
    (leg : ∀ i : CostructuredArrow (incl n) (FinPt.of n), D.obj i.left ⟶ W)
    (hw : ∀ ⦃i i' : CostructuredArrow (incl n) (FinPt.of n)⦄ (g : i ⟶ i'),
      D.map g.left ≫ leg i' = leg i) (i) :
    tLatchι D i ≫ tLatchDesc leg hw = leg i := (hcL D).fac _ i

/-- Maps into `M_n D` from compatible legs. -/
def tMatchLift {W : PtSSet.{u}}
    (leg : ∀ p : StructuredArrow (FinPt.of n) (incl n), W ⟶ D.obj p.right)
    (hw : ∀ ⦃p p' : StructuredArrow (FinPt.of n) (incl n)⦄ (g : p ⟶ p'),
      leg p ≫ D.map g.right = leg p') : W ⟶ (tMatch D).V :=
  (hcM D).lift (Cone.mk W ⟨leg, fun _ _ g => (Category.id_comp _).trans (hw g).symm⟩)

@[reassoc (attr := simp)]
lemma tMatchLift_π {W : PtSSet.{u}}
    (leg : ∀ p : StructuredArrow (FinPt.of n) (incl n), W ⟶ D.obj p.right)
    (hw : ∀ ⦃p p' : StructuredArrow (FinPt.of n) (incl n)⦄ (g : p ⟶ p'),
      leg p ≫ D.map g.right = leg p') (p) :
    tMatchLift leg hw ≫ tMatchπ D p = leg p := (hcM D).fac _ p

lemma tLatchι_action (i : CostructuredArrow (incl n) (FinPt.of n)) (σ : Sym n) :
    tLatchι D i ≫ ((tLatch D).ρ σ).asHom = tLatchι D ((CostructuredArrow.map σ.asIso.hom).obj i) := by
  change (_ ≫ ((skLT n).obj D).map i.hom) ≫ ((skLT n).obj D).map σ.asIso.hom =
    _ ≫ ((skLT n).obj D).map (i.hom ≫ σ.asIso.hom)
  rw [Category.assoc, ← Functor.map_comp]
  rfl

lemma action_tMatchπ (p : StructuredArrow (FinPt.of n) (incl n)) (σ : Sym n) :
    ((tMatch D).ρ σ).asHom ≫ tMatchπ D p = tMatchπ D ((StructuredArrow.map σ.asIso.hom).obj p) := by
  change ((cskLT n).obj D).map σ.asIso.hom ≫ (((cskLT n).obj D).map p.hom ≫ _) =
    ((cskLT n).obj D).map (σ.asIso.hom ≫ p.hom) ≫ _
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

/-! #### Functoriality -/

/-- `L_n φ`. -/
def tLatchMap {D D' : FinPtLT n ⥤ PtSSet.{u}} (φ : D ⟶ D') : tLatch D ⟶ tLatch D' :=
  actMap ((skLT n).map φ) n

/-- `M_n φ`. -/
def tMatchMap {D D' : FinPtLT n ⥤ PtSSet.{u}} (φ : D ⟶ D') : tMatch D ⟶ tMatch D' :=
  actMap ((cskLT n).map φ) n

lemma tLatchMap_id : tLatchMap (𝟙 D) = 𝟙 _ := Action.Hom.ext (by
  change ((skLT n).map (𝟙 D)).app _ = _
  rw [CategoryTheory.Functor.map_id]; rfl)

lemma tMatchMap_id : tMatchMap (𝟙 D) = 𝟙 _ := Action.Hom.ext (by
  change ((cskLT n).map (𝟙 D)).app _ = _
  rw [CategoryTheory.Functor.map_id]; rfl)

@[reassoc]
lemma tLatchMap_comp {D D' D'' : FinPtLT n ⥤ PtSSet.{u}} (φ : D ⟶ D') (ψ : D' ⟶ D'') :
    tLatchMap (φ ≫ ψ) = tLatchMap φ ≫ tLatchMap ψ := Action.Hom.ext (by
  change ((skLT n).map (φ ≫ ψ)).app _ = ((skLT n).map φ).app _ ≫ ((skLT n).map ψ).app _
  rw [CategoryTheory.Functor.map_comp]; rfl)

@[reassoc]
lemma tMatchMap_comp {D D' D'' : FinPtLT n ⥤ PtSSet.{u}} (φ : D ⟶ D') (ψ : D' ⟶ D'') :
    tMatchMap (φ ≫ ψ) = tMatchMap φ ≫ tMatchMap ψ := Action.Hom.ext (by
  change ((cskLT n).map (φ ≫ ψ)).app _ = ((cskLT n).map φ).app _ ≫ ((cskLT n).map ψ).app _
  rw [CategoryTheory.Functor.map_comp]; rfl)

@[reassoc]
lemma tLatchι_map {D D' : FinPtLT n ⥤ PtSSet.{u}} (φ : D ⟶ D')
    (i : CostructuredArrow (incl n) (FinPt.of n)) :
    tLatchι D i ≫ (tLatchMap φ).hom = φ.app i.left ≫ tLatchι D' i := by
  have h1 := congrArg (fun ψ => NatTrans.app ψ i.left) ((skAdj.{u} n).unit.naturality φ)
  change (_ ≫ ((skLT n).obj D).map i.hom) ≫ ((skLT n).map φ).app (FinPt.of n) =
    φ.app i.left ≫ (_ ≫ ((skLT n).obj D').map i.hom)
  rw [Category.assoc, ((skLT n).map φ).naturality i.hom, ← Category.assoc, ← Category.assoc]
  congr 1
  exact h1.symm

@[reassoc]
lemma tMatchπ_map {D D' : FinPtLT n ⥤ PtSSet.{u}} (φ : D ⟶ D')
    (p : StructuredArrow (FinPt.of n) (incl n)) :
    (tMatchMap φ).hom ≫ tMatchπ D' p = tMatchπ D p ≫ φ.app p.right := by
  have h1 := congrArg (fun ψ => NatTrans.app ψ p.right) ((cskAdj.{u} n).counit.naturality φ)
  change ((cskLT n).map φ).app (FinPt.of n) ≫ (((cskLT n).obj D').map p.hom ≫ _) =
    (((cskLT n).obj D).map p.hom ≫ _) ≫ φ.app p.right
  rw [← Category.assoc, ← ((cskLT n).map φ).naturality p.hom, Category.assoc, Category.assoc]
  congr 1

/-! #### The canonical map `L_n D → M_n D` -/

variable (D) in
/-- The canonical equivariant map `L_n D → M_n D`, with component `D(p ∘ i)`. -/
def tCan : tLatch D ⟶ tMatch D where
  hom := tLatchDesc (fun i => tMatchLift
      (fun p => D.map (ObjectProperty.homMk (i.hom ≫ p.hom))) (fun p p' g => by
        rw [← D.map_comp]
        congr 1
        apply ObjectProperty.hom_ext
        change (i.hom ≫ p.hom) ≫ g.right.hom = i.hom ≫ p'.hom
        rw [Category.assoc]
        exact congrArg (i.hom ≫ ·) (StructuredArrow.w g)))
    (fun i i' g => tMatch_hom_ext fun p => by
      rw [Category.assoc, tMatchLift_π, tMatchLift_π, ← D.map_comp]
      congr 1
      apply ObjectProperty.hom_ext
      change g.left.hom ≫ (i'.hom ≫ p.hom) = i.hom ≫ p.hom
      rw [← Category.assoc]
      exact congrArg (· ≫ p.hom) (CostructuredArrow.w g))
  comm σ := tLatch_hom_ext fun i => tMatch_hom_ext fun p => by
    simp only [Category.assoc]
    rw [← Category.assoc (tLatchι D i), tLatchι_action, action_tMatchπ, tLatchι_desc_assoc,
      tLatchι_desc_assoc, tMatchLift_π, tMatchLift_π]
    congr 1

@[reassoc]
lemma tCan_component (i : CostructuredArrow (incl n) (FinPt.of n))
    (p : StructuredArrow (FinPt.of n) (incl n)) :
    tLatchι D i ≫ (tCan D).hom ≫ tMatchπ D p = D.map (ObjectProperty.homMk (i.hom ≫ p.hom)) := by
  rw [tCan, tLatchι_desc_assoc, tMatchLift_π]

/-- For a restricted diagram the canonical map is Phase 1's `latchToMatch`. -/
lemma tCan_resLT (A : FinPt ⥤ PtSSet.{u}) : tCan ((resLT n).obj A) = latchToMatch n A :=
  Action.Hom.ext (tLatch_hom_ext fun i => tMatch_hom_ext fun p => by
    rw [Category.assoc, tCan_component]
    exact (latchToMatch_component n A i p).symm)

/-! #### Independence of the lower factorization -/

lemma tLatchι_mk_congr {Y : FinPtLT n} {i i' : Y.obj ⟶ FinPt.of n} (h : i = i') :
    tLatchι D (CostructuredArrow.mk (Y := Y) i) = tLatchι D (CostructuredArrow.mk (Y := Y) i') := by
  subst h; rfl

lemma tMatchπ_mk_congr {Y : FinPtLT n} {p p' : FinPt.of n ⟶ Y.obj} (h : p = p') :
    tMatchπ D (StructuredArrow.mk (Y := Y) p) = tMatchπ D (StructuredArrow.mk (Y := Y) p') := by
  subst h; rfl

lemma lat_nat {Y Y' : FinPtLT n} (g : Y ⟶ Y') (i : Y'.obj ⟶ FinPt.of n) :
    D.map g ≫ tLatchι D (CostructuredArrow.mk (Y := Y') i) =
      tLatchι D (CostructuredArrow.mk (Y := Y) (g.hom ≫ i)) :=
  tLatchι_w (CostructuredArrow.homMk (f := CostructuredArrow.mk (Y := Y) (g.hom ≫ i))
    (f' := CostructuredArrow.mk (Y := Y') i) g rfl)

lemma mat_nat {Y Y' : FinPtLT n} (p : FinPt.of n ⟶ Y.obj) (g : Y ⟶ Y') :
    tMatchπ D (StructuredArrow.mk (Y := Y) p) ≫ D.map g =
      tMatchπ D (StructuredArrow.mk (Y := Y') (p ≫ g.hom)) :=
  tMatchπ_w (StructuredArrow.homMk (f := StructuredArrow.mk (Y := Y) p)
    (f' := StructuredArrow.mk (Y := Y') (p ≫ g.hom)) g rfl)

/-- **Independence of the factorization.** For a non-bijective `g : n₊ → n₊` and any
factorization `g = p ≫ i` through a lower rank, the composite `M_n D → D(Y) → L_n D` equals the
one through the kernel quotient of `g`. -/
@[reassoc]
lemma factor_indep {g : FinPt.of n ⟶ FinPt.of n} (hg : ¬ Function.Bijective g.toFun)
    {Y : FinPtLT n} (p : FinPt.of n ⟶ Y.obj) (i : Y.obj ⟶ FinPt.of n) (hpi : p ≫ i = g) :
    tMatchπ D (StructuredArrow.mk (Y := Y) p) ≫ tLatchι D (CostructuredArrow.mk (Y := Y) i) =
      tMatchπ D (kerIdx g hg).toStr ≫ tLatchι D (CostructuredArrow.mk
        (Y := (kerIdx g hg).obj') (descTo (kerIdx g hg) g)) := by
  have hle : kerQuot n n (StructuredArrow.mk (Y := Y) p) ≤ kerIdx g hg :=
    (QuotIdx.le_iff _ _).mpr fun x y hxy => by
      change g.toFun x = g.toFun y
      have hxy' : p.toFun x = p.toFun y := hxy
      rw [← hpi]
      change i.toFun (p.toFun x) = i.toFun (p.toFun y)
      rw [hxy']
  have hp : ∀ x y, (kerQuot n n (StructuredArrow.mk (Y := Y) p)).1 x y →
      p.toFun x = p.toFun y := fun _ _ h => h
  have e1 := tMatchπ_w (D := D) (StructuredArrow.homMk (f := (kerQuot n n (StructuredArrow.mk (Y := Y) p)).toStr)
    (f' := StructuredArrow.mk (Y := Y) p)
    ((kerQuot n n (StructuredArrow.mk (Y := Y) p)).descend Y p hp)
    ((kerQuot n n (StructuredArrow.mk (Y := Y) p)).descend_w Y p hp))
  have e2 := tMatchπ_w (D := D) (QuotIdx.toStrMap hle)
  have e5 : ((kerQuot n n (StructuredArrow.mk (Y := Y) p)).descend Y p hp).hom ≫ i =
      (QuotIdx.toStrMap hle).right.hom ≫ descTo (kerIdx g hg) g := FinPt.hom_ext fun j => by
    change i.toFun (p.toFun ((kerQuot n n (StructuredArrow.mk (Y := Y) p)).qlabel j)) =
      g.toFun ((kerIdx g hg).qlabel ((kerIdx g hg).classIdx
        ((kerQuot n n (StructuredArrow.mk (Y := Y) p)).qlabel j)))
    rw [QuotIdx.qlabel_classIdx]
    have h1 := minRep_rel (kerIdx g hg).1 ((kerQuot n n (StructuredArrow.mk (Y := Y) p)).qlabel j)
    refine Eq.trans ?_ h1
    rw [← hpi]
    rfl
  exact ((congrArg (· ≫ tLatchι D (CostructuredArrow.mk (Y := Y) i)) e1.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((lat_nat (D := D) _ i).trans
      ((tLatchι_mk_congr (D := D) e5).trans (lat_nat (D := D) _ _).symm))))).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e2))

end OneDeg

open OneDeg

variable (n : ℕ)

/-- Extension data at rank `n`: a diagram `D` on ranks `< n`, a pointed `Σₙ`-object `Z` and
equivariant maps `L_n D → Z → M_n D` composing to the canonical map. -/
structure ExtData where
  /-- the lower diagram -/
  D : FinPtLT n ⥤ PtSSet.{u}
  /-- the new value with its `Σₙ` action -/
  Z : Action PtSSet.{u} (Sym n)
  /-- the latching map -/
  a : tLatch D ⟶ Z
  /-- the matching map -/
  b : Z ⟶ tMatch D
  w : a ≫ b = tCan D

namespace ExtData

variable {n}

/-- Morphisms: a lower transformation and an equivariant map at `n` making the latching and
matching squares commute. -/
@[ext]
structure Hom (X Y : ExtData.{u} n) where
  /-- lower transformation -/
  φ : X.D ⟶ Y.D
  /-- equivariant map at `n` -/
  z : X.Z ⟶ Y.Z
  wa : X.a ≫ z = tLatchMap φ ≫ Y.a
  wb : z ≫ Y.b = X.b ≫ tMatchMap φ

instance : Category (ExtData.{u} n) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, by rw [tLatchMap_id, Category.comp_id, Category.id_comp],
    by rw [tMatchMap_id, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.φ ≫ g.φ, f.z ≫ g.z,
    by rw [← Category.assoc, f.wa, Category.assoc, g.wa, tLatchMap_comp_assoc],
    by rw [Category.assoc, g.wb, ← Category.assoc, f.wb, tMatchMap_comp, Category.assoc]⟩

@[ext]
lemma hom_ext {X Y : ExtData.{u} n} {f g : X ⟶ Y} (h1 : f.φ = g.φ) (h2 : f.z = g.z) : f = g :=
  Hom.ext h1 h2

@[simp] lemma id_φ (X : ExtData.{u} n) : (𝟙 X : X ⟶ X).φ = 𝟙 _ := rfl
@[simp] lemma id_z (X : ExtData.{u} n) : (𝟙 X : X ⟶ X).z = 𝟙 _ := rfl
@[simp] lemma comp_φ {X Y W : ExtData.{u} n} (f : X ⟶ Y) (g : Y ⟶ W) :
    (f ≫ g).φ = f.φ ≫ g.φ := rfl
@[simp] lemma comp_z {X Y W : ExtData.{u} n} (f : X ⟶ Y) (g : Y ⟶ W) :
    (f ≫ g).z = f.z ≫ g.z := rfl

/-- An isomorphism of extension data from isomorphisms of both parts. -/
def isoMk {X Y : ExtData.{u} n} (eφ : X.D ≅ Y.D) (ez : X.Z ≅ Y.Z)
    (wa : X.a ≫ ez.hom = tLatchMap eφ.hom ≫ Y.a) (wb : ez.hom ≫ Y.b = X.b ≫ tMatchMap eφ.hom) :
    X ≅ Y where
  hom := ⟨eφ.hom, ez.hom, wa, wb⟩
  inv := ⟨eφ.inv, ez.inv, by
      calc Y.a ≫ ez.inv = tLatchMap eφ.inv ≫ tLatchMap eφ.hom ≫ Y.a ≫ ez.inv := by
            rw [← tLatchMap_comp_assoc, eφ.inv_hom_id, tLatchMap_id, Category.id_comp]
        _ = tLatchMap eφ.inv ≫ X.a ≫ ez.hom ≫ ez.inv := by rw [reassoc_of% wa]
        _ = tLatchMap eφ.inv ≫ X.a := by rw [Iso.hom_inv_id, Category.comp_id],
    by
      calc ez.inv ≫ X.b = ez.inv ≫ X.b ≫ tMatchMap eφ.hom ≫ tMatchMap eφ.inv := by
            rw [← tMatchMap_comp, eφ.hom_inv_id, tMatchMap_id, Category.comp_id]
        _ = ez.inv ≫ ez.hom ≫ Y.b ≫ tMatchMap eφ.inv := by rw [reassoc_of% wb]
        _ = Y.b ≫ tMatchMap eφ.inv := by rw [Iso.inv_hom_id_assoc]⟩
  hom_inv_id := hom_ext eφ.hom_inv_id ez.hom_inv_id
  inv_hom_id := hom_ext eφ.inv_hom_id ez.inv_hom_id

end ExtData

namespace ExtData

variable {n : ℕ} (d : ExtData.{u} n)

@[reassoc]
lemma can_leg {Y Y' : FinPtLT n} (i : Y.obj ⟶ FinPt.of n) (p : FinPt.of n ⟶ Y'.obj) :
    tLatchι d.D (CostructuredArrow.mk (Y := Y) i) ≫ d.a.hom ≫ d.b.hom ≫
      tMatchπ d.D (StructuredArrow.mk (Y := Y') p) = d.D.map (ObjectProperty.homMk (i ≫ p)) := by
  have h := congrArg Action.Hom.hom d.w
  rw [Action.comp_hom] at h
  rw [reassoc_of% h, tCan_component]
  rfl

@[reassoc]
lemma a_equiv {Y : FinPtLT n} (i : Y.obj ⟶ FinPt.of n) (σ : Sym n) :
    tLatchι d.D (CostructuredArrow.mk (Y := Y) i) ≫ d.a.hom ≫ (d.Z.ρ σ).asHom =
      tLatchι d.D (CostructuredArrow.mk (Y := Y) (i ≫ σ.asIso.hom)) ≫ d.a.hom := by
  rw [← d.a.comm σ, ← Category.assoc, tLatchι_action]
  rfl

@[reassoc]
lemma b_equiv {Y : FinPtLT n} (p : FinPt.of n ⟶ Y.obj) (σ : Sym n) :
    (d.Z.ρ σ).asHom ≫ d.b.hom ≫ tMatchπ d.D (StructuredArrow.mk (Y := Y) p) =
      d.b.hom ≫ tMatchπ d.D (StructuredArrow.mk (Y := Y) (σ.asIso.hom ≫ p)) := by
  rw [← Category.assoc, d.b.comm σ, Category.assoc, action_tMatchπ]
  rfl

/-- The map of a self-map of `n₊`: the action for a permutation, the composite through the
kernel quotient otherwise. -/
def endoMap (g : FinPt.of n ⟶ FinPt.of n) : d.Z.V ⟶ d.Z.V :=
  if hg : Function.Bijective g.toFun then (d.Z.ρ (autOf g hg)).asHom
  else d.b.hom ≫ tMatchπ d.D (kerIdx g hg).toStr ≫
    tLatchι d.D (CostructuredArrow.mk (Y := (kerIdx g hg).obj') (descTo (kerIdx g hg) g)) ≫ d.a.hom

lemma endoMap_bij (g : FinPt.of n ⟶ FinPt.of n) (hg : Function.Bijective g.toFun) :
    d.endoMap g = (d.Z.ρ (autOf g hg)).asHom := dite_eq_left hg

/-- Any lower factorization computes `endoMap`. -/
lemma endoMap_factor {g : FinPt.of n ⟶ FinPt.of n} {Y : FinPtLT n} (p : FinPt.of n ⟶ Y.obj)
    (i : Y.obj ⟶ FinPt.of n) (hpi : p ≫ i = g) :
    d.endoMap g = d.b.hom ≫ tMatchπ d.D (StructuredArrow.mk (Y := Y) p) ≫
      tLatchι d.D (CostructuredArrow.mk (Y := Y) i) ≫ d.a.hom := by
  have hg : ¬ Function.Bijective g.toFun := hpi ▸ not_bijective_of_factor Y.property p i
  rw [endoMap, dite_eq_right hg]
  exact congrArg (d.b.hom ≫ ·) (factor_indep_assoc (D := d.D) hg p i hpi d.a.hom).symm

lemma endoMap_kerIdx (g : FinPt.of n ⟶ FinPt.of n) (hg : ¬ Function.Bijective g.toFun) :
    d.endoMap g = d.b.hom ≫ tMatchπ d.D (StructuredArrow.mk (Y := (kerIdx g hg).obj')
      (kerIdx g hg).quot) ≫ tLatchι d.D (CostructuredArrow.mk (Y := (kerIdx g hg).obj')
        (descTo (kerIdx g hg) g)) ≫ d.a.hom :=
  dite_eq_right hg

end ExtData

/-! ### The strict index category `ExtIdx n ≌ 𝓕_{≤ n}` -/

/-- Objects `(𝓕_{< n}) ⊕ {n₊}`. -/
@[reducible] def extObj : FinPtLT n ⊕ Unit → FinPt
  | Sum.inl Y => Y.obj
  | Sum.inr _ => FinPt.of n

/-- The induced category on `(𝓕_{< n}) ⊕ {n₊}`. -/
abbrev ExtIdx := InducedCategory FinPt (extObj n)

/-- The top object `n₊`. -/
abbrev ExtIdx.top : ExtIdx n := Sum.inr ()

variable {n} in
/-- A lower object. -/
abbrev ExtIdx.low (Y : FinPtLT n) : ExtIdx n := Sum.inl Y

variable {n}

/-- A morphism of `ExtIdx n` from a pointed map (with explicit endpoints). -/
abbrev ehom (s t : ExtIdx n) := InducedCategory.homMk (D := FinPt) (F := extObj n) (X := s) (Y := t)

/-- The lower inclusion. -/
abbrev inlFun : FinPtLT n ⥤ ExtIdx n where
  obj Y := ExtIdx.low Y
  map g := InducedCategory.homMk g.hom

lemma extObj_lt (s : ExtIdx n) : (extObj n s).n < n + 1 := by
  rcases s with Y | _
  · exact Nat.lt_succ_of_lt Y.property
  · exact Nat.lt_succ_self n

variable (n) in
/-- The comparison `ExtIdx n ⥤ 𝓕_{≤ n}`. -/
def extIdxFun : ExtIdx n ⥤ FinPtLT (n + 1) where
  obj s := ⟨extObj n s, extObj_lt s⟩
  map f := ObjectProperty.homMk f.hom

instance : (extIdxFun n).Full where
  map_surjective g := ⟨InducedCategory.homMk g.hom, rfl⟩

instance : (extIdxFun n).Faithful where
  map_injective h := InducedCategory.hom_ext (congrArg (fun g => g.hom) h)

instance : (extIdxFun n).EssSurj where
  mem_essImage X := by
    obtain ⟨⟨k⟩, hk⟩ := X
    by_cases h : k < n
    · exact ⟨Sum.inl ⟨⟨k⟩, h⟩, ⟨Iso.refl _⟩⟩
    · obtain rfl : k = n := by
        change k < n + 1 at hk
        omega
      exact ⟨ExtIdx.top _, ⟨Iso.refl _⟩⟩

instance : (extIdxFun n).IsEquivalence where

/-! ### Restriction of a diagram on `ExtIdx n` to extension data -/

section Res

/-- `G(n₊)` with the action of the automorphisms. -/
abbrev topAct (G : ExtIdx n ⥤ PtSSet.{u}) : Action PtSSet.{u} (Sym n) where
  V := G.obj (ExtIdx.top n)
  ρ := { toFun := fun σ => .of (G.map (ehom (ExtIdx.top n) (ExtIdx.top n) σ.asIso.hom))
         map_one' := End.ext (G.map_id _)
         map_mul' := fun σ τ => End.ext (G.map_comp (ehom (ExtIdx.top n) (ExtIdx.top n) τ.asIso.hom)
            (ehom (ExtIdx.top n) (ExtIdx.top n) σ.asIso.hom)) }

@[simp] lemma topAct_ρ (G : ExtIdx n ⥤ PtSSet.{u}) (σ : Sym n) :
    ((topAct G).ρ σ).asHom = G.map (ehom (ExtIdx.top n) (ExtIdx.top n) σ.asIso.hom) := rfl

/-- The incoming structure map at `i`. -/
def resALeg (G : ExtIdx n ⥤ PtSSet.{u}) (i : CostructuredArrow (incl n) (FinPt.of n)) :
    (inlFun ⋙ G).obj i.left ⟶ (topAct G).V :=
  G.map (ehom (ExtIdx.low i.left) (ExtIdx.top n) i.hom)

/-- The outgoing structure map at `p`. -/
def resBLeg (G : ExtIdx n ⥤ PtSSet.{u}) (p : StructuredArrow (FinPt.of n) (incl n)) :
    (topAct G).V ⟶ (inlFun ⋙ G).obj p.right :=
  G.map (ehom (ExtIdx.top n) (ExtIdx.low p.right) p.hom)

lemma resA_nat (G : ExtIdx n ⥤ PtSSet.{u}) {i i' : CostructuredArrow (incl n) (FinPt.of n)}
    (g : i ⟶ i') : (inlFun ⋙ G).map g.left ≫ resALeg G i' = resALeg G i :=
  (G.map_comp _ _).symm.trans (congrArg G.map (InducedCategory.hom_ext (CostructuredArrow.w g)))

lemma resB_nat (G : ExtIdx n ⥤ PtSSet.{u}) {p p' : StructuredArrow (FinPt.of n) (incl n)}
    (g : p ⟶ p') : resBLeg G p ≫ (inlFun ⋙ G).map g.right = resBLeg G p' :=
  (G.map_comp _ _).symm.trans (congrArg G.map (InducedCategory.hom_ext (StructuredArrow.w g)))

lemma resALeg_σ (G : ExtIdx n ⥤ PtSSet.{u}) (i : CostructuredArrow (incl n) (FinPt.of n))
    (σ : Sym n) :
    resALeg G ((CostructuredArrow.map σ.asIso.hom).obj i) = resALeg G i ≫ ((topAct G).ρ σ).asHom :=
  G.map_comp (ehom (ExtIdx.low i.left) (ExtIdx.top n) i.hom) (ehom (ExtIdx.top n) (ExtIdx.top n) σ.asIso.hom)

lemma resBLeg_σ (G : ExtIdx n ⥤ PtSSet.{u}) (p : StructuredArrow (FinPt.of n) (incl n))
    (σ : Sym n) :
    ((topAct G).ρ σ).asHom ≫ resBLeg G p = resBLeg G ((StructuredArrow.map σ.asIso.hom).obj p) :=
  (G.map_comp (ehom (ExtIdx.top n) (ExtIdx.top n) σ.asIso.hom) (ehom (ExtIdx.top n) (ExtIdx.low p.right) p.hom)).symm

/-- `L_n G → G(n₊)`. -/
def resAHom (G : ExtIdx n ⥤ PtSSet.{u}) : (tLatch (inlFun ⋙ G)).V ⟶ (topAct G).V :=
  tLatchDesc (resALeg G) (fun _ _ g => resA_nat G g)

/-- `G(n₊) → M_n G`. -/
def resBHom (G : ExtIdx n ⥤ PtSSet.{u}) : (topAct G).V ⟶ (tMatch (inlFun ⋙ G)).V :=
  tMatchLift (resBLeg G) (fun _ _ g => resB_nat G g)

@[reassoc]
lemma resA_leg (G : ExtIdx n ⥤ PtSSet.{u}) (i : CostructuredArrow (incl n) (FinPt.of n)) :
    tLatchι (inlFun ⋙ G) i ≫ resAHom G = resALeg G i :=
  tLatchι_desc _ _ i

@[reassoc]
lemma resB_leg (G : ExtIdx n ⥤ PtSSet.{u}) (p : StructuredArrow (FinPt.of n) (incl n)) :
    resBHom G ≫ tMatchπ (inlFun ⋙ G) p = resBLeg G p :=
  tMatchLift_π _ _ p

/-- The latching map of `G`: incoming structure maps. -/
def resA (G : ExtIdx n ⥤ PtSSet.{u}) : tLatch (inlFun ⋙ G) ⟶ topAct G where
  hom := resAHom G
  comm σ := tLatch_hom_ext fun i => by
    calc tLatchι (inlFun ⋙ G) i ≫ ((tLatch (inlFun ⋙ G)).ρ σ).asHom ≫ resAHom G
        = (tLatchι (inlFun ⋙ G) i ≫ ((tLatch (inlFun ⋙ G)).ρ σ).asHom) ≫ resAHom G :=
          (Category.assoc _ _ _).symm
      _ = tLatchι (inlFun ⋙ G) ((CostructuredArrow.map σ.asIso.hom).obj i) ≫ resAHom G :=
          congrArg (· ≫ resAHom G) (tLatchι_action i σ)
      _ = resALeg G i ≫ ((topAct G).ρ σ).asHom := (resA_leg G _).trans (resALeg_σ G i σ)
      _ = (tLatchι (inlFun ⋙ G) i ≫ resAHom G) ≫ ((topAct G).ρ σ).asHom :=
          congrArg (· ≫ ((topAct G).ρ σ).asHom) (resA_leg G i).symm
      _ = tLatchι (inlFun ⋙ G) i ≫ resAHom G ≫ ((topAct G).ρ σ).asHom := Category.assoc _ _ _

/-- The matching map of `G`: outgoing structure maps. -/
def resB (G : ExtIdx n ⥤ PtSSet.{u}) : topAct G ⟶ tMatch (inlFun ⋙ G) where
  hom := resBHom G
  comm σ := tMatch_hom_ext fun p => by
    calc (((topAct G).ρ σ).asHom ≫ resBHom G) ≫ tMatchπ (inlFun ⋙ G) p
        = ((topAct G).ρ σ).asHom ≫ resBHom G ≫ tMatchπ (inlFun ⋙ G) p := Category.assoc _ _ _
      _ = ((topAct G).ρ σ).asHom ≫ resBLeg G p := congrArg (((topAct G).ρ σ).asHom ≫ ·) (resB_leg G p)
      _ = resBHom G ≫ tMatchπ (inlFun ⋙ G) ((StructuredArrow.map σ.asIso.hom).obj p) :=
          (resBLeg_σ G p σ).trans (resB_leg G _).symm
      _ = resBHom G ≫ ((tMatch (inlFun ⋙ G)).ρ σ).asHom ≫ tMatchπ (inlFun ⋙ G) p :=
          congrArg (resBHom G ≫ ·) (action_tMatchπ p σ).symm
      _ = (resBHom G ≫ ((tMatch (inlFun ⋙ G)).ρ σ).asHom) ≫ tMatchπ (inlFun ⋙ G) p :=
          (Category.assoc _ _ _).symm

/-- The extension data of a diagram on `ExtIdx n`. -/
def resData (G : ExtIdx n ⥤ PtSSet.{u}) : ExtData.{u} n where
  D := inlFun ⋙ G
  Z := topAct G
  a := resA G
  b := resB G
  w := Action.Hom.ext (tLatch_hom_ext fun i => tMatch_hom_ext fun p => by
    calc (tLatchι (inlFun ⋙ G) i ≫ resAHom G ≫ resBHom G) ≫ tMatchπ (inlFun ⋙ G) p
        = (tLatchι (inlFun ⋙ G) i ≫ resAHom G) ≫ resBHom G ≫ tMatchπ (inlFun ⋙ G) p := by
          simp only [Category.assoc]
      _ = resALeg G i ≫ resBLeg G p := by rw [resA_leg, resB_leg]
      _ = (inlFun ⋙ G).map (ObjectProperty.homMk (i.hom ≫ p.hom)) := (G.map_comp _ _).symm
      _ = (tLatchι (inlFun ⋙ G) i ≫ (tCan (inlFun ⋙ G)).hom) ≫ tMatchπ (inlFun ⋙ G) p := by
          rw [Category.assoc, tCan_component])

end Res

variable (n) in
/-- Restriction to extension data, on `ExtIdx n`. -/
def resDataF : (ExtIdx n ⥤ PtSSet.{u}) ⥤ ExtData.{u} n where
  obj := resData
  map {G G'} ψ := ⟨Functor.whiskerLeft inlFun ψ,
    { hom := ψ.app (ExtIdx.top n), comm := fun _ => ψ.naturality _ },
    Action.Hom.ext (tLatch_hom_ext fun i => by
      calc tLatchι (inlFun ⋙ G) i ≫ resAHom G ≫ ψ.app (ExtIdx.top n)
          = resALeg G i ≫ ψ.app (ExtIdx.top n) := by rw [resA_leg_assoc]
        _ = ψ.app _ ≫ resALeg G' i := ψ.naturality _
        _ = tLatchι (inlFun ⋙ G) i ≫ (tLatchMap (Functor.whiskerLeft inlFun ψ)).hom ≫
              resAHom G' := by rw [tLatchι_map_assoc, resA_leg]; rfl),
    Action.Hom.ext (tMatch_hom_ext fun p => by
      calc (ψ.app (ExtIdx.top n) ≫ resBHom G') ≫ tMatchπ (inlFun ⋙ G') p
          = ψ.app (ExtIdx.top n) ≫ resBLeg G' p := by rw [Category.assoc, resB_leg]
        _ = resBLeg G p ≫ ψ.app _ := (ψ.naturality _).symm
        _ = (resBHom G ≫ (tMatchMap (Functor.whiskerLeft inlFun ψ)).hom) ≫
              tMatchπ (inlFun ⋙ G') p := by rw [Category.assoc, tMatchπ_map, resB_leg_assoc]; rfl)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Full faithfulness: natural transformations from lower data and a map at `n` -/

section Full

variable {G G' : ExtIdx n ⥤ PtSSet.{u}} (m : resData G ⟶ resData G')

lemma pre_lr {Y : FinPtLT n} (f : ExtIdx.low Y ⟶ ExtIdx.top n) :
    G.map f ≫ m.z.hom = m.φ.app Y ≫ G'.map f := by
  have h : tLatchι (inlFun ⋙ G) (CostructuredArrow.mk (Y := Y) f.hom) ≫ resAHom G ≫ m.z.hom =
      tLatchι (inlFun ⋙ G) (CostructuredArrow.mk (Y := Y) f.hom) ≫ (tLatchMap m.φ).hom ≫
        resAHom G' :=
    congrArg (fun k => tLatchι (inlFun ⋙ G) (CostructuredArrow.mk (Y := Y) f.hom) ≫
      Action.Hom.hom k) m.wa
  exact (congrArg (· ≫ m.z.hom) (resA_leg G _).symm).trans ((Category.assoc _ _ _).trans
    (h.trans ((tLatchι_map_assoc m.φ _ _).trans (congrArg (m.φ.app Y ≫ ·) (resA_leg G' _)))))

lemma pre_rl {Y : FinPtLT n} (f : ExtIdx.top n ⟶ ExtIdx.low Y) :
    m.z.hom ≫ G'.map f = G.map f ≫ m.φ.app Y := by
  have h : (m.z.hom ≫ resBHom G') ≫ tMatchπ (inlFun ⋙ G') (StructuredArrow.mk (Y := Y) f.hom) =
      (resBHom G ≫ (tMatchMap m.φ).hom) ≫ tMatchπ (inlFun ⋙ G') (StructuredArrow.mk (Y := Y) f.hom) :=
    congrArg (fun k => Action.Hom.hom k ≫ tMatchπ (inlFun ⋙ G')
      (StructuredArrow.mk (Y := Y) f.hom)) m.wb
  exact (congrArg (m.z.hom ≫ ·) (resB_leg G' _).symm).trans ((Category.assoc _ _ _).symm.trans
    (h.trans ((Category.assoc _ _ _).trans ((congrArg (resBHom G ≫ ·) (tMatchπ_map m.φ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.φ.app Y) (resB_leg G _)))))))

lemma pre_rr (f : ExtIdx.top n ⟶ ExtIdx.top n) :
    G.map f ≫ m.z.hom = m.z.hom ≫ G'.map f := by
  by_cases hb : Function.Bijective f.hom.toFun
  · exact m.z.comm (autOf f.hom hb)
  · have hf : f = ehom (ExtIdx.top n) (ExtIdx.low (kerIdx f.hom hb).obj') (kerIdx f.hom hb).quot ≫
        ehom (ExtIdx.low (kerIdx f.hom hb).obj') (ExtIdx.top n)
          (descTo (kerIdx f.hom hb) f.hom) :=
      InducedCategory.hom_ext (kerIdx_fac f.hom hb).symm
    rw [hf, G.map_comp, G'.map_comp]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pre_lr m _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pre_rl m _).symm).trans
        (Category.assoc _ _ _))))

/-- The natural transformation determined by lower data and a map at `n`. -/
def preimageNat : G ⟶ G' where
  app s := match s with
    | Sum.inl Y => m.φ.app Y
    | Sum.inr _ => m.z.hom
  naturality s t f := by
    rcases s with Y | ⟨⟩ <;> rcases t with Y' | ⟨⟩
    · exact m.φ.naturality (ObjectProperty.homMk f.hom)
    · exact pre_lr m f
    · exact (pre_rl m f).symm
    · exact pre_rr m f

end Full

instance : (resDataF.{u} n).Faithful where
  map_injective {G G'} ψ ψ' h := by
    refine NatTrans.ext (funext fun s => ?_)
    rcases s with Y | ⟨⟩
    · exact congrArg (fun k : resData G ⟶ resData G' => k.φ.app Y) h
    · exact congrArg (fun k : resData G ⟶ resData G' => k.z.hom) h

instance : (resDataF.{u} n).Full where
  map_surjective m := ⟨preimageNat m, ExtData.hom_ext (NatTrans.ext (funext fun _ => rfl))
    (Action.Hom.ext rfl)⟩

/-! ### Gluing extension data into a diagram -/

section Glue

variable (d : ExtData.{u} n)

/-- Objects of the glued diagram. -/
def glueObj : ExtIdx n → PtSSet.{u}
  | Sum.inl Y => d.D.obj Y
  | Sum.inr _ => d.Z.V

/-- Maps of the glued diagram: lower maps, latching components, matching components and
`endoMap`. -/
def glueMap : {s t : ExtIdx n} → (s ⟶ t) → (glueObj d s ⟶ glueObj d t)
  | Sum.inl _, Sum.inl _, f => d.D.map (ObjectProperty.homMk f.hom)
  | Sum.inl Y, Sum.inr _, f => tLatchι d.D (CostructuredArrow.mk (Y := Y) f.hom) ≫ d.a.hom
  | Sum.inr _, Sum.inl Y, f => d.b.hom ≫ tMatchπ d.D (StructuredArrow.mk (Y := Y) f.hom)
  | Sum.inr _, Sum.inr _, f => d.endoMap f.hom

lemma autOf_id (h : Function.Bijective (𝟙 (FinPt.of n) : FinPt.of n ⟶ FinPt.of n).toFun) :
    autOf (𝟙 (FinPt.of n)) h = 1 := Aut.ext (Iso.ext rfl)

lemma bij_comp {f g : FinPt.of n ⟶ FinPt.of n} (hf : Function.Bijective f.toFun)
    (hg : Function.Bijective g.toFun) : Function.Bijective (f ≫ g).toFun := hg.comp hf

lemma bijective_id' : Function.Bijective (𝟙 (FinPt.of n) : FinPt.of n ⟶ FinPt.of n).toFun :=
  Function.bijective_id

/-- The glued diagram on `ExtIdx n`. -/
def glue : ExtIdx n ⥤ PtSSet.{u} where
  obj := glueObj d
  map := glueMap d
  map_id s := by
    rcases s with Y | ⟨⟩
    · exact d.D.map_id Y
    · change d.endoMap (𝟙 _) = 𝟙 _
      rw [d.endoMap_bij _ bijective_id', autOf_id, map_one]
      rfl
  map_comp {s t w} f g := by
    rcases s with Y1 | ⟨⟩ <;> rcases t with Y2 | ⟨⟩ <;> rcases w with Y3 | ⟨⟩
    · -- lower, lower, lower
      exact d.D.map_comp (ObjectProperty.homMk f.hom) (ObjectProperty.homMk g.hom)
    · -- lower, lower, top
      change tLatchι d.D (CostructuredArrow.mk (Y := Y1) (f.hom ≫ g.hom)) ≫ d.a.hom =
        d.D.map (ObjectProperty.homMk f.hom) ≫ tLatchι d.D (CostructuredArrow.mk (Y := Y2) g.hom) ≫
          d.a.hom
      rw [← Category.assoc, lat_nat]
      rfl
    · -- lower, top, lower
      change d.D.map (ObjectProperty.homMk (f.hom ≫ g.hom)) =
        (tLatchι d.D (CostructuredArrow.mk (Y := Y1) f.hom) ≫ d.a.hom) ≫ d.b.hom ≫
          tMatchπ d.D (StructuredArrow.mk (Y := Y3) g.hom)
      rw [Category.assoc, d.can_leg]
    · -- lower, top, top
      change tLatchι d.D (CostructuredArrow.mk (Y := Y1) (f.hom ≫ g.hom)) ≫ d.a.hom =
        (tLatchι d.D (CostructuredArrow.mk (Y := Y1) f.hom) ≫ d.a.hom) ≫ d.endoMap g.hom
      by_cases hg : Function.Bijective g.hom.toFun
      · rw [d.endoMap_bij _ hg, Category.assoc, d.a_equiv]
        rfl
      · rw [d.endoMap_kerIdx _ hg]
        simp only [Category.assoc]
        rw [d.can_leg_assoc, ← Category.assoc, lat_nat]
        exact congrArg (· ≫ d.a.hom) (tLatchι_mk_congr (D := d.D)
          (congrArg (f.hom ≫ ·) (kerIdx_fac g.hom hg).symm))
    · -- top, lower, lower
      change d.b.hom ≫ tMatchπ d.D (StructuredArrow.mk (Y := Y3) (f.hom ≫ g.hom)) =
        (d.b.hom ≫ tMatchπ d.D (StructuredArrow.mk (Y := Y2) f.hom)) ≫
          d.D.map (ObjectProperty.homMk g.hom)
      rw [Category.assoc, mat_nat]
      rfl
    · -- top, lower, top
      change d.endoMap (f.hom ≫ g.hom) =
        (d.b.hom ≫ tMatchπ d.D (StructuredArrow.mk (Y := Y2) f.hom)) ≫
          tLatchι d.D (CostructuredArrow.mk (Y := Y2) g.hom) ≫ d.a.hom
      rw [d.endoMap_factor f.hom g.hom rfl]
      simp only [Category.assoc]
    · -- top, top, lower
      change d.b.hom ≫ tMatchπ d.D (StructuredArrow.mk (Y := Y3) (f.hom ≫ g.hom)) =
        d.endoMap f.hom ≫ d.b.hom ≫ tMatchπ d.D (StructuredArrow.mk (Y := Y3) g.hom)
      by_cases hf : Function.Bijective f.hom.toFun
      · rw [d.endoMap_bij _ hf, d.b_equiv]
        rfl
      · rw [d.endoMap_kerIdx _ hf]
        simp only [Category.assoc]
        rw [d.can_leg, mat_nat]
        exact congrArg (d.b.hom ≫ ·) (tMatchπ_mk_congr (D := d.D)
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom) (kerIdx_fac f.hom hf)))).symm
    · -- top, top, top
      change d.endoMap (f.hom ≫ g.hom) = d.endoMap f.hom ≫ d.endoMap g.hom
      by_cases hf : Function.Bijective f.hom.toFun <;>
        by_cases hg : Function.Bijective g.hom.toFun
      · rw [d.endoMap_bij _ hf, d.endoMap_bij _ hg, d.endoMap_bij _ (bij_comp hf hg),
          show autOf (f.hom ≫ g.hom) (bij_comp hf hg) = autOf g.hom hg * autOf f.hom hf from
            Aut.ext (Iso.ext rfl), map_mul]
        rfl
      · rw [d.endoMap_bij _ hf, d.endoMap_kerIdx _ hg,
          d.endoMap_factor (Y := (kerIdx g.hom hg).obj') (f.hom ≫ (kerIdx g.hom hg).quot)
            (descTo (kerIdx g.hom hg) g.hom) (by rw [Category.assoc, kerIdx_fac])]
        rw [d.b_equiv_assoc]
        rfl
      · rw [d.endoMap_bij _ hg, d.endoMap_kerIdx _ hf,
          d.endoMap_factor (Y := (kerIdx f.hom hf).obj') (kerIdx f.hom hf).quot
            (descTo (kerIdx f.hom hf) f.hom ≫ g.hom) (by rw [← Category.assoc, kerIdx_fac])]
        simp only [Category.assoc]
        rw [d.a_equiv]
        rfl
      · rw [d.endoMap_kerIdx _ hf, d.endoMap_kerIdx _ hg,
          d.endoMap_factor (Y := (kerIdx f.hom hf).obj') (kerIdx f.hom hf).quot
            (descTo (kerIdx f.hom hf) f.hom ≫ (kerIdx g.hom hg).quot ≫
              descTo (kerIdx g.hom hg) g.hom)
            (by rw [kerIdx_fac, ← Category.assoc, kerIdx_fac])]
        simp only [Category.assoc]
        rw [d.can_leg_assoc, ← Category.assoc (d.D.map _), lat_nat]
        rfl

/-- The lower part of the glued diagram is `D`. -/
def glueDIso : (resData (glue d)).D ≅ d.D :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The glued diagram restricts back to the given data. -/
def glueIso : resData (glue d) ≅ d :=
  ExtData.isoMk (glueDIso d)
    (Action.mkIso (Iso.refl _) (fun σ => by
      change d.endoMap σ.asIso.hom ≫ 𝟙 _ = 𝟙 _ ≫ (d.Z.ρ σ).asHom
      rw [d.endoMap_bij _ (bijective_sym σ), autOf_self, Category.comp_id, Category.id_comp]))
    (Action.Hom.ext (tLatch_hom_ext fun i => by
      change tLatchι (inlFun ⋙ glue d) i ≫ resAHom (glue d) ≫ 𝟙 _ =
        tLatchι (inlFun ⋙ glue d) i ≫ (tLatchMap _).hom ≫ d.a.hom
      exact (congrArg (tLatchι (inlFun ⋙ glue d) i ≫ ·) (Category.comp_id _)).trans
        ((resA_leg (glue d) i).trans ((Category.id_comp _).symm.trans
          (tLatchι_map_assoc (glueDIso d).hom i d.a.hom).symm))))
    (Action.Hom.ext (tMatch_hom_ext fun p => by
      change (𝟙 _ ≫ d.b.hom) ≫ tMatchπ d.D p = (resBHom (glue d) ≫ (tMatchMap _).hom) ≫
        tMatchπ d.D p
      exact (congrArg (· ≫ tMatchπ d.D p) (Category.id_comp d.b.hom)).trans
        ((resB_leg (glue d) p).symm.trans ((Category.comp_id _).symm.trans
          ((Category.assoc _ _ _).trans ((congrArg (resBHom (glue d) ≫ ·)
            (tMatchπ_map (glueDIso d).hom p).symm).trans (Category.assoc _ _ _).symm))))))

end Glue

instance : (resDataF.{u} n).EssSurj := ⟨fun d => ⟨glue d, ⟨glueIso d⟩⟩⟩

instance : (resDataF.{u} n).IsEquivalence where

/-! ### The extension equivalence on `𝓕_{≤ n}` -/

variable (n) in
/-- **Restriction to extension data** on the actual truncation `𝓕_{≤ n} = FinPtLT (n+1)`:
lower restriction, value at `n₊` with its automorphism action, latching and matching maps given
by the structure maps. -/
def extRes : (FinPtLT (n + 1) ⥤ PtSSet.{u}) ⥤ ExtData.{u} n :=
  (Functor.whiskeringLeft _ _ _).obj (extIdxFun n) ⋙ resDataF n

instance extRes_isEquivalence : (extRes.{u} n).IsEquivalence := by
  have : ((Functor.whiskeringLeft (ExtIdx n) (FinPtLT (n + 1)) PtSSet.{u}).obj
      (extIdxFun n)).IsEquivalence :=
    ((extIdxFun n).asEquivalence.congrLeft (E := PtSSet.{u})).isEquivalence_inverse
  unfold extRes
  infer_instance

/-! #### The restriction functor, explicitly -/

section Explicit

variable (E : FinPtLT (n + 1) ⥤ PtSSet.{u})

lemma extIdxFun_top : (extIdxFun n).obj (ExtIdx.top n) = tobj (n + 1) n (Nat.lt_succ_self n) :=
  rfl

lemma extRes_D : ((extRes.{u} n).obj E).D = inlFun ⋙ extIdxFun n ⋙ E := rfl

lemma extRes_D_obj (Y : FinPtLT n) :
    ((extRes.{u} n).obj E).D.obj Y = E.obj ⟨Y.obj, Nat.lt_succ_of_lt Y.property⟩ := rfl

lemma extRes_Z_V : ((extRes.{u} n).obj E).Z.V = E.obj (tobj (n + 1) n (Nat.lt_succ_self n)) :=
  rfl

/-- The action is by the automorphisms of `n₊` in `𝓕_{≤ n}`. -/
lemma extRes_ρ (σ : Sym n) :
    (((extRes.{u} n).obj E).Z.ρ σ).asHom =
      E.map ((extIdxFun n).map (ehom (ExtIdx.top n) (ExtIdx.top n) σ.asIso.hom)) := rfl

/-- The latching map is given by the incoming structure maps. -/
lemma extRes_a_leg (i : CostructuredArrow (incl n) (FinPt.of n)) :
    tLatchι ((extRes.{u} n).obj E).D i ≫ ((extRes.{u} n).obj E).a.hom =
      E.map ((extIdxFun n).map (ehom (ExtIdx.low i.left) (ExtIdx.top n) i.hom)) :=
  resA_leg _ i

/-- The matching map is given by the outgoing structure maps. -/
lemma extRes_b_leg (p : StructuredArrow (FinPt.of n) (incl n)) :
    ((extRes.{u} n).obj E).b.hom ≫ tMatchπ ((extRes.{u} n).obj E).D p =
      E.map ((extIdxFun n).map (ehom (ExtIdx.top n) (ExtIdx.low p.right) p.hom)) :=
  resB_leg _ p

lemma extRes_map_z {E E' : FinPtLT (n + 1) ⥤ PtSSet.{u}} (ψ : E ⟶ E') :
    ((extRes.{u} n).map ψ).z.hom = ψ.app (tobj (n + 1) n (Nat.lt_succ_self n)) := rfl

lemma extRes_map_φ {E E' : FinPtLT (n + 1) ⥤ PtSSet.{u}} (ψ : E ⟶ E') (Y : FinPtLT n) :
    ((extRes.{u} n).map ψ).φ.app Y = ψ.app ⟨Y.obj, Nat.lt_succ_of_lt Y.property⟩ := rfl

end Explicit

end

end StableAdams.SectionedFibrationClassification.BFGamma
