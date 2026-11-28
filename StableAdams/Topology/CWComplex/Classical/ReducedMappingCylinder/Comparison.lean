module

public import StableAdams.Topology.Homotopy.Cofibration.Pushout
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.MapHom
public import StableAdams.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Naturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reduced mapping cylinder and its span comparison: the homotopical part

For a based map `f : A → C` (with `A ⊆ B`, basepoint `a₀ ∈ A`, `c₀ = f a₀`) this file defines the
actual quotients

* `Cyl a₀ f = M_f = (C ⊔ A × I)/((a, 1) ∼ f a, (a₀, t) ∼ c₀)` (`Cyl`), with the ordinary product
  topology on `A × I` and the quotient topology;
* `Dt a₀ f = D̃ = B ∪_{A × {0}} M_f` (`NDR.Pushout` of `a ↦ [a, 0]`);
* `Dp f = D = B ∪_A C` (`NDR.Pushout` of `f`);

and the actual collapse `c : (D̃, M_f) → (D, C)`, `[a, t] ↦ f a`, identity on `B` and `C`
(`collapseD`, `collapsePair`). Proved here, for any closed HEP inclusion `A ⊆ B` (in particular
for every CW subcomplex of a Hausdorff CW complex, `isClosedHEP_subcomplex`):

* `M_f → C` is a homotopy equivalence (inverse the inclusion; height contraction
  `[a, t] ↦ [a, 1 - (1 - t)(1 - s)]`) (`cylHEquiv`);
* `c : D̃ → D` is a homotopy equivalence (`collapseHEquiv`), with inverse built from the HEP
  retraction `B × I → B × {0} ∪ A × I` (the double-cylinder argument); the subspace map
  `M_f → C` (read in `D̃`, `D`) is a homotopy equivalence (`subspaceHEquiv`);
* hence `c` induces bijections (group isomorphisms) on all relative groups in degree `≥ 3`
  (`collapse_relative_bijective`), via the five lemma on the actual pair sequences;
* `c` commutes with the actual pair inclusion `(B, A) → (D̃, M_f)`: `c ∘ ι = ι_D` literally
  (`collapsePair_comp_inclPair`).

The CW structure of `M_f` (its cells, the dimension bound) and the suspension interchange are
not proved here.
-/

open scoped unitInterval Topology
open Set Topology StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.NDR

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison.RedCyl

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

/-! ### The interval height contraction -/

/-- `raise t s = 1 - (1 - t)(1 - s)`. -/
def raise (t s : I) : I :=
  ⟨t + s - t * s, by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2], by
    nlinarith [t.2.1, t.2.2, s.2.1, s.2.2, mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 s.2.2)]⟩

theorem continuous_raise : Continuous fun p : I × I => raise p.1 p.2 :=
  Continuous.subtype_mk (by fun_prop) _

theorem raise_zero_right (t : I) : raise t 0 = t := Subtype.ext (by simp [raise])
theorem raise_one_right (t : I) : raise t 1 = 1 := Subtype.ext (by simp [raise])
theorem raise_one_left (s : I) : raise 1 s = 1 := Subtype.ext (by simp [raise])
theorem raise_zero_left (s : I) : raise 0 s = s := Subtype.ext (by simp [raise])

/-! ### The reduced mapping cylinder -/

section Cylinder

variable {A : Type u} {C : Type u} [TopologicalSpace A] [TopologicalSpace C]

/-- The relations `(a, 1) ∼ f a` and `(a₀, t) ∼ f a₀ = c₀` on `C ⊕ A × I`. -/
inductive CylRel (a₀ : A) (f : C(A, C)) : C ⊕ (A × I) → C ⊕ (A × I) → Prop
  | top (a : A) : CylRel a₀ f (.inr (a, 1)) (.inl (f a))
  | base (t : I) : CylRel a₀ f (.inr (a₀, t)) (.inl (f a₀))

/-- **The reduced mapping cylinder** `M_f = (C ⊔ A × I)/((a,1) ∼ f a, {a₀} × I ∼ c₀)`. -/
def Cyl (a₀ : A) (f : C(A, C)) : Type u := Quot (CylRel a₀ f)

instance (a₀ : A) (f : C(A, C)) : TopologicalSpace (Cyl a₀ f) :=
  inferInstanceAs (TopologicalSpace (Quot (CylRel a₀ f)))

namespace Cyl

variable {a₀ : A} {f : C(A, C)}

/-- The quotient map. -/
def mk : C ⊕ (A × I) → Cyl a₀ f := Quot.mk _

theorem isQuotientMap_mk : IsQuotientMap (mk (a₀ := a₀) (f := f)) := isQuotientMap_quot_mk

variable (a₀ f) in
/-- `C → M_f`. -/
def inC : C(C, Cyl a₀ f) := ⟨fun c => mk (.inl c), isQuotientMap_mk.continuous.comp continuous_inl⟩

variable (a₀ f) in
/-- `A × I → M_f`, `(a, t) ↦ [a, t]`. -/
def inCyl : C(A × I, Cyl a₀ f) :=
  ⟨fun p => mk (.inr p), isQuotientMap_mk.continuous.comp continuous_inr⟩

theorem inCyl_one (a : A) : inCyl a₀ f (a, 1) = inC a₀ f (f a) := Quot.sound (.top a)

theorem inCyl_base (t : I) : inCyl a₀ f (a₀, t) = inC a₀ f (f a₀) := Quot.sound (.base t)

theorem ind {P : Cyl a₀ f → Prop} (hC : ∀ c, P (inC a₀ f c)) (hA : ∀ p, P (inCyl a₀ f p)) :
    ∀ m, P m := by
  intro m
  induction m using Quot.ind with
  | mk s => cases s with
    | inl c => exact hC c
    | inr p => exact hA p

/-- Functions on `M_f` from compatible functions on `C` and `A × I`. -/
def desc {Z : Sort*} (G : C → Z) (F : A × I → Z) (h1 : ∀ a, F (a, 1) = G (f a))
    (h2 : ∀ t, F (a₀, t) = G (f a₀)) : Cyl a₀ f → Z :=
  Quot.lift (Sum.elim G F) (by rintro _ _ (⟨a⟩ | ⟨t⟩); exacts [h1 a, h2 t])

theorem continuous_of {Z : Type*} [TopologicalSpace Z] {F : Cyl a₀ f → Z}
    (hC : Continuous fun c => F (inC a₀ f c)) (hA : Continuous fun p => F (inCyl a₀ f p)) :
    Continuous F :=
  isQuotientMap_mk.continuous_iff.2 (continuous_sum_dom.2 ⟨hC, hA⟩)

theorem continuous_prod_of {Z : Type*} [TopologicalSpace Z] {F : Cyl a₀ f × I → Z}
    (hC : Continuous fun p : C × I => F (inC a₀ f p.1, p.2))
    (hA : Continuous fun p : (A × I) × I => F (inCyl a₀ f p.1, p.2)) : Continuous F :=
  continuous_of_prodMap_id isQuotientMap_mk F (continuous_sum_prod hC hA)

variable (a₀ f) in
/-- The collapse `M_f → C`, `[a, t] ↦ f a`. -/
def collapse : C(Cyl a₀ f, C) :=
  ⟨desc id (fun p => f p.1) (fun _ => rfl) (fun _ => rfl),
    continuous_of continuous_id (f.continuous.comp continuous_fst)⟩

@[simp] theorem collapse_inC (c : C) : collapse a₀ f (inC a₀ f c) = c := rfl
@[simp] theorem collapse_inCyl (p : A × I) : collapse a₀ f (inCyl a₀ f p) = f p.1 := rfl

variable (a₀ f) in
/-- The height contraction `([a, t], s) ↦ [a, 1 - (1 - t)(1 - s)]`, fixed on `C`. -/
def cylH : C(Cyl a₀ f × I, Cyl a₀ f) :=
  ⟨fun q => desc (inC a₀ f) (fun p => inCyl a₀ f (p.1, raise p.2 q.2))
      (fun a => by rw [raise_one_left]; exact inCyl_one a)
      (fun t => inCyl_base _) q.1,
    continuous_prod_of ((inC a₀ f).continuous.comp continuous_fst)
      ((inCyl a₀ f).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_raise.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))⟩

theorem cylH_zero (m : Cyl a₀ f) : cylH a₀ f (m, 0) = m := by
  induction m using ind with
  | hC c => rfl
  | hA p => exact congrArg (inCyl a₀ f) (Prod.ext rfl (raise_zero_right p.2))

theorem cylH_one (m : Cyl a₀ f) : cylH a₀ f (m, 1) = inC a₀ f (collapse a₀ f m) := by
  induction m using ind with
  | hC c => rfl
  | hA p =>
    change inCyl a₀ f (p.1, raise p.2 1) = _
    rw [raise_one_right]; exact inCyl_one p.1

theorem cylH_inc0 (a : A) (s : I) : cylH a₀ f (inCyl a₀ f (a, 0), s) = inCyl a₀ f (a, s) := by
  change inCyl a₀ f (a, raise 0 s) = _
  rw [raise_zero_left]

theorem cylH_base (s : I) : cylH a₀ f (inC a₀ f (f a₀), s) = inC a₀ f (f a₀) := rfl

variable (a₀ f) in
/-- **`M_f → C` is a homotopy equivalence** (inverse: the inclusion of `C`). -/
def cylHEquiv : ContinuousMap.HomotopyEquiv (Cyl a₀ f) C where
  toFun := collapse a₀ f
  invFun := inC a₀ f
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ⟨⟨fun q => cylH a₀ f (q.2, q.1),
      (cylH a₀ f).continuous.comp continuous_swap⟩, fun m => cylH_zero m, fun m => cylH_one m⟩⟩
  right_inv := by
    have : (collapse a₀ f).comp (inC a₀ f) = ContinuousMap.id C := by ext; rfl
    rw [this]

end Cyl

end Cylinder

/-! ### The two pushouts and the collapse -/

section Pushouts

variable {B : Type u} [TopologicalSpace B] {A : Set B} {C : Type u} [TopologicalSpace C]

open Cyl

variable (a₀ : A) (f : C(A, C))

/-- `A → M_f`, `a ↦ [a, 0]` (the incoming copy of `A`). -/
def inc0 : C(A, Cyl a₀ f) := (inCyl a₀ f).comp ⟨fun a => (a, 0), by fun_prop⟩

/-- **`D̃ = B ∪_{A × {0}} M_f`**. -/
abbrev Dt := Pushout (inc0 a₀ f)

/-- **`D = B ∪_A C`**. -/
abbrev Dp := Pushout f

/-- **The actual collapse** `c : D̃ → D`: identity on `B`, `[a, t] ↦ f a`, identity on `C`. -/
def collapseD : C(Dt a₀ f, Dp f) :=
  ⟨Pushout.desc (Pushout.inB f) (fun m => Pushout.inX f (collapse a₀ f m))
      (fun a => Pushout.inB_eq_inX a),
    Pushout.continuous_of (Pushout.inB f).continuous
      ((Pushout.inX f).continuous.comp (collapse a₀ f).continuous)⟩

@[simp] theorem collapseD_inB (b : B) :
    collapseD a₀ f (Pushout.inB (inc0 a₀ f) b) = Pushout.inB f b := rfl

@[simp] theorem collapseD_inX (m : Cyl a₀ f) :
    collapseD a₀ f (Pushout.inX (inc0 a₀ f) m) = Pushout.inX f (collapse a₀ f m) := rfl

/-! #### The inverse from the HEP retraction -/

open Classical in
/-- `B × {0} ∪ A × I → D̃`, `(b, 0) ↦ b`, `(a, t) ↦ [a, t]` (extended by `b` off `A`). -/
def phi (p : B × I) : Dt a₀ f :=
  if h : p.1 ∈ A then Pushout.inX (inc0 a₀ f) (inCyl a₀ f (⟨p.1, h⟩, p.2))
  else Pushout.inB (inc0 a₀ f) p.1

theorem phi_of_mem {b : B} (h : b ∈ A) (t : I) :
    phi a₀ f (b, t) = Pushout.inX (inc0 a₀ f) (inCyl a₀ f (⟨b, h⟩, t)) := by simp only [phi, h, ↓reduceDIte]

theorem phi_zero (b : B) : phi a₀ f (b, 0) = Pushout.inB (inc0 a₀ f) b := by
  by_cases h : b ∈ A
  · rw [phi_of_mem a₀ f h]; exact (Pushout.inB_eq_inX ⟨b, h⟩).symm
  · simp only [phi, h, ↓reduceDIte]

theorem continuousOn_phi (hA : IsClosed A) : ContinuousOn (phi a₀ f) (cylBase A) := by
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq continuous_snd continuous_const)
    (hA.prod isClosed_univ)
  · refine ((Pushout.inB (inc0 a₀ f)).continuous.comp continuous_fst).continuousOn.congr ?_
    rintro ⟨b, t⟩ (ht : t = 0)
    subst ht
    exact phi_zero a₀ f b
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (A ×ˢ (univ : Set I)).domRestrict (phi a₀ f) = fun q =>
        Pushout.inX (inc0 a₀ f) (inCyl a₀ f (⟨q.1.1, q.2.1⟩, q.1.2)) := by
      funext q; exact phi_of_mem a₀ f q.2.1 _
    rw [this]
    refine (Pushout.inX (inc0 a₀ f)).continuous.comp ((inCyl a₀ f).continuous.comp ?_)
    exact (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
      (continuous_snd.comp continuous_subtype_val)

variable (D : NDRPair A)

/-- `G (b, s) = φ (R (b, s))` for the NDR cylinder retraction `R`. -/
def bigG : C(B × I, Dt a₀ f) :=
  ⟨fun p => phi a₀ f (D.retraction p),
    (continuousOn_phi a₀ f D.isClosed).comp_continuous D.retraction.continuous
      D.retraction_mem⟩

theorem bigG_zero (b : B) : bigG a₀ f D (b, 0) = Pushout.inB (inc0 a₀ f) b := by
  change phi a₀ f (D.retraction (b, 0)) = _
  rw [D.retraction_fix _ (Or.inl rfl), phi_zero]

theorem bigG_mem {b : B} (h : b ∈ A) (s : I) :
    bigG a₀ f D (b, s) = Pushout.inX (inc0 a₀ f) (inCyl a₀ f (⟨b, h⟩, s)) := by
  change phi a₀ f (D.retraction (b, s)) = _
  rw [D.retraction_fix _ (Or.inr ⟨h, trivial⟩), phi_of_mem a₀ f h]

/-- The homotopy inverse `g : D → D̃`: `b ↦ G (b, 1)`, `c ↦ [c]`. -/
def invD : C(Dp f, Dt a₀ f) :=
  ⟨Pushout.desc (fun b => bigG a₀ f D (b, 1)) (fun c => Pushout.inX (inc0 a₀ f) (inC a₀ f c))
      (fun a => by rw [bigG_mem a₀ f D a.2, inCyl_one]),
    Pushout.continuous_of ((bigG a₀ f D).continuous.comp (continuous_id.prodMk continuous_const))
      ((Pushout.inX (inc0 a₀ f)).continuous.comp (inC a₀ f).continuous)⟩

/-- Homotopy `id ≃ c ∘ g` on `D`. -/
def homK : C(Dp f × I, Dp f) :=
  ⟨fun q => Pushout.desc (fun b => collapseD a₀ f (bigG a₀ f D (b, q.2))) (Pushout.inX f)
      (fun a => by rw [bigG_mem a₀ f D a.2]; rfl) q.1,
    Pushout.continuous_prod_of ((collapseD a₀ f).continuous.comp (bigG a₀ f D).continuous)
      ((Pushout.inX f).continuous.comp continuous_fst)⟩

/-- Homotopy `id ≃ g ∘ c` on `D̃`. -/
def homL : C(Dt a₀ f × I, Dt a₀ f) :=
  ⟨fun q => Pushout.desc (fun b => bigG a₀ f D (b, q.2))
      (fun m => Pushout.inX (inc0 a₀ f) (cylH a₀ f (m, q.2)))
      (fun a => by
        rw [bigG_mem a₀ f D a.2]
        exact congrArg (Pushout.inX (inc0 a₀ f)) (cylH_inc0 a q.2).symm) q.1,
    Pushout.continuous_prod_of (bigG a₀ f D).continuous
      ((Pushout.inX (inc0 a₀ f)).continuous.comp (cylH a₀ f).continuous)⟩

/-- **The collapse `c : D̃ → D` is a homotopy equivalence** (inverse `invD`). -/
def collapseHEquiv : ContinuousMap.HomotopyEquiv (Dt a₀ f) (Dp f) where
  toFun := collapseD a₀ f
  invFun := invD a₀ f D
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ⟨⟨fun q => homL a₀ f D (q.2, q.1),
      (homL a₀ f D).continuous.comp continuous_swap⟩, fun p => ?_, fun p => ?_⟩⟩
    · change homL a₀ f D (p, 0) = p
      induction p using Pushout.ind with
      | hB b => exact bigG_zero a₀ f D b
      | hX m => exact congrArg (Pushout.inX (inc0 a₀ f)) (cylH_zero m)
    · change homL a₀ f D (p, 1) = invD a₀ f D (collapseD a₀ f p)
      induction p using Pushout.ind with
      | hB b => rfl
      | hX m => exact congrArg (Pushout.inX (inc0 a₀ f)) (cylH_one m)
  right_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ⟨⟨fun q => homK a₀ f D (q.2, q.1),
      (homK a₀ f D).continuous.comp continuous_swap⟩, fun p => ?_, fun p => ?_⟩⟩
    · change homK a₀ f D (p, 0) = p
      induction p using Pushout.ind with
      | hB b => exact congrArg (collapseD a₀ f) (bigG_zero a₀ f D b)
      | hX c => rfl
    · change homK a₀ f D (p, 1) = collapseD a₀ f (invD a₀ f D p)
      induction p using Pushout.ind with
      | hB b => rfl
      | hX c => rfl

/-! #### The pairs `(D̃, M_f)` and `(D, C)` -/

/-- `M_f ⊆ D̃`. -/
abbrev subDt : Set (Dt a₀ f) := range (Pushout.inX (inc0 a₀ f))

/-- `C ⊆ D`. -/
abbrev subDp : Set (Dp f) := range (Pushout.inX f)

/-- The basepoint `[c₀] ∈ M_f ⊆ D̃`. -/
def ptDt : subDt a₀ f := ⟨Pushout.inX (inc0 a₀ f) (inC a₀ f (f a₀)), _, rfl⟩

/-- The basepoint `c₀ ∈ C ⊆ D`. -/
def ptDp : subDp f (A := A) := ⟨Pushout.inX f (f a₀), _, rfl⟩

/-- **The collapse as a based map of pairs** `(D̃, M_f) → (D, C)`. -/
def collapsePair : BasedPairMap (subDt a₀ f) (subDp f) (ptDt a₀ f) (ptDp a₀ f) where
  toContinuousMap := collapseD a₀ f
  mapsTo' := by rintro _ ⟨m, rfl⟩; exact ⟨collapse a₀ f m, rfl⟩
  map_basepoint' := rfl

/-- **The actual pair inclusion** `(B, A) → (D̃, M_f)`. -/
def inclPair : BasedPairMap A (subDt a₀ f) a₀ (ptDt a₀ f) where
  toContinuousMap := Pushout.inB (inc0 a₀ f)
  mapsTo' := fun b hb => ⟨inc0 a₀ f ⟨b, hb⟩, (Pushout.inB_eq_inX ⟨b, hb⟩).symm⟩
  map_basepoint' := (Pushout.inB_eq_inX a₀).trans (congrArg _ (inCyl_base 0))

/-- The pair inclusion `(B, A) → (D, C)`. -/
def inclPairD : BasedPairMap A (subDp f) a₀ (ptDp a₀ f) where
  toContinuousMap := Pushout.inB f
  mapsTo' := fun b hb => ⟨f ⟨b, hb⟩, (Pushout.inB_eq_inX ⟨b, hb⟩).symm⟩
  map_basepoint' := Pushout.inB_eq_inX a₀

/-- **The collapse commutes with the pair inclusions**, literally. -/
theorem collapsePair_comp_inclPair :
    (collapsePair a₀ f).comp (inclPair a₀ f) = inclPairD a₀ f :=
  BasedPairMap.ext (by ext; rfl)

/-- The subspace map of the collapse is the cylinder collapse `M_f → C`, read through the
embeddings `M_f ≅ M_f ⊆ D̃`, `C ≅ C ⊆ D` (closed embeddings for closed `A`). -/
def subspaceHEquiv (hA : IsClosed A) :
    ContinuousMap.HomotopyEquiv (subDt a₀ f) (subDp f (A := A)) :=
  ((Pushout.isClosedEmbedding_inX (f := inc0 a₀ f) hA).isEmbedding.toHomeomorph.symm.toHomotopyEquiv.trans
    (cylHEquiv a₀ f)).trans
    (Pushout.isClosedEmbedding_inX (f := f) hA).isEmbedding.toHomeomorph.toHomotopyEquiv

theorem subspaceHEquiv_toFun (hA : IsClosed A) :
    (subspaceHEquiv a₀ f hA).toFun = (collapsePair a₀ f).subspaceMap := by
  ext x
  obtain ⟨_, m, rfl⟩ := x
  change Pushout.inX f (collapse a₀ f
      ((Pushout.isClosedEmbedding_inX (f := inc0 a₀ f) hA).isEmbedding.toHomeomorph.symm
        ⟨Pushout.inX (inc0 a₀ f) m, _⟩)) = collapseD a₀ f (Pushout.inX (inc0 a₀ f) m)
  rw [Topology.IsEmbedding.toHomeomorph_symm_apply]
  rfl

end Pushouts

/-! ### Homotopy equivalences are bijective on the absolute groups -/

section Bij

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem map_eq_sffc {N : Type} {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y) :
    (HomotopyGroup.map (N := N) g hg) = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) g hg := by
  funext c
  induction c using Quotient.inductionOn with | h p => rfl

theorem bijective_map_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (φ : C(X, Y))
    (hφ : e.toFun = φ) {x : X} {y : Y} (h : φ x = y) (n : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin n) φ h) := by
  subst hφ
  subst h
  rw [map_eq_sffc]
  exact (StableAdams.ArithmeticFractureSquare.Serre.isCubicalWeakEquivalence_of_homotopyEquiv e).2.2 n x

end Bij

/-! ### Relative isomorphisms -/

section Main

variable {B : Type u} [TopologicalSpace B] {A : Set B} {C : Type u} [TopologicalSpace C]
  (a₀ : A) (f : C(A, C))

/-- **The collapse induces bijections on all relative groups in degree `n + 3 ≥ 3`**, for every
closed HEP inclusion `A ⊆ B`. -/
theorem collapse_relative_bijective (hA : IsClosedHEP.{u} A) (n : ℕ) :
    Function.Bijective (RelHomotopyGroup.mapHom (n + 1) (collapsePair a₀ f)) :=
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram.mapHom_bijective_of_abs n (collapsePair a₀ f)
    (fun k => bijective_map_of_homotopyEquiv
      (collapseHEquiv a₀ f (ndr_of_closed_hep hA).some) _ rfl _ k)
    (fun k => bijective_map_of_homotopyEquiv (subspaceHEquiv a₀ f hA.1) _
      (subspaceHEquiv_toFun a₀ f hA.1) _ k)

end Main

/-! ### The CW instance of the hypothesis -/

section CW

variable {X : Type u} [TopologicalSpace X] [T2Space X] {S : Set X} [Topology.CWComplex S]

/-- A CW subcomplex `E` of a Hausdorff CW complex `S` gives a closed HEP inclusion
`{s : S | s ∈ E} ⊆ S`, so `collapse_relative_bijective` applies to `B = S`, `A = E`. -/
theorem subcomplex_isClosedHEP (E : Topology.CWComplex.Subcomplex S) :
    IsClosedHEP.{u} {s : S | (s : X) ∈ (E : Set X)} :=
  StableAdams.ArithmeticFractureSquare.CWHEP.isClosedHEP_subcomplex E

end CW

end StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison.RedCyl
