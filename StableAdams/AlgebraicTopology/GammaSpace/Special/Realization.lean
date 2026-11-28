module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CompactTestHomeomorph
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.SimplexProduct
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized finite powers and realized specialness

* The coordinate map `|K × M| → |K| × |M|` (into the ordinary product) is a compact-test
  homeomorphism, hence a weak homotopy equivalence.
* For every `n`, the coordinate map `|Xⁿ| → |X|ⁿ` of a degreewise power is a compact-test
  homeomorphism and a weak homotopy equivalence.
* **Realized specialness**: a Γ-space `B` is special iff every realized Segal map
  `|B(𝐧)| → |B(𝟏)|ⁿ`, `z ↦ (|B(pᵢ)| z)ᵢ`, into the ordinary product of realizations is a weak
  homotopy equivalence.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace ProdSimplex

open RealizationPiZero

/-- The coordinate map `|K × M| → |K| × |M|` is a compact-test homeomorphism. -/
theorem isCTHomeo_coord (K M : SSet.{u}) : IsCTHomeo (coord K M) := by
  refine ⟨continuous_coord K M, coord_bijective_all K M, fun T _ _ _ h hh => ?_⟩
  have e : Function.surjInv (coord_bijective_all K M).2 = (coordEquiv K M).symm := by
    funext b
    apply (coord_bijective_all K M).1
    rw [Function.surjInv_eq (coord_bijective_all K M).2 b, ← coordEquiv_apply,
      Equiv.apply_symm_apply]
  rw [e]
  let h₁ : C(T, |K|) := ⟨fun s => (h s).1, continuous_fst.comp hh⟩
  let h₂ : C(T, |M|) := ⟨fun s => (h s).2, continuous_snd.comp hh⟩
  exact (continuous_coordEquiv_symm_prodMap K M T h₁ h₂).comp
    (continuous_id.prodMk continuous_id : Continuous fun s : T => (s, s))

end ProdSimplex

/-! ### Degreewise powers -/

namespace PowerRealization

open RealizationPiZero ProdSimplex PiZeroPow

variable (X : SSet.{u})

/-- The coordinate map `|Xⁿ| → |X|ⁿ`. -/
noncomputable def coordPow (n : ℕ) : |SSetPow X n| → (Fin n → |X|) :=
  fun z i => SSet.toTop.map (powProj X n i) z

lemma continuous_coordPow (n : ℕ) : Continuous (coordPow X n) :=
  continuous_pi fun i => (SSet.toTop.map _).hom.continuous

/-- `Xⁿ⁺¹ ≅ X × Xⁿ`. -/
def powSuccIso (n : ℕ) : SSetPow X (n + 1) ≅ X ⊗ SSetPow X n where
  hom := { app K := TypeCat.ofHom fun x => (x 0, Fin.tail x) }
  inv := { app K := TypeCat.ofHom fun p i => Fin.cons (α := fun _ => X.obj K) p.1 p.2 i
           naturality K L θ := by
             ext p
             funext i
             refine Fin.cases ?_ (fun j => ?_) i <;> rfl }
  hom_inv_id := by
    ext K x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  inv_hom_id := by
    ext K p
    · rfl
    · rfl

lemma powSuccIso_hom_fst (n : ℕ) :
    (powSuccIso X n).hom ≫ CartesianMonoidalCategory.fst _ _ = powProj X (n + 1) 0 := rfl

lemma powSuccIso_hom_snd (n : ℕ) (j : Fin n) :
    (powSuccIso X n).hom ≫ CartesianMonoidalCategory.snd _ _ ≫ powProj X n j =
      powProj X (n + 1) j.succ := rfl

/-- `Fin.cons` as a homeomorphism `Y × Yⁿ ≃ₜ Yⁿ⁺¹`. -/
def consHomeo (Y : Type u) [TopologicalSpace Y] (n : ℕ) : Y × (Fin n → Y) ≃ₜ (Fin (n + 1) → Y) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by simp
  right_inv f := by simp
  continuous_toFun := Continuous.finCons (A := fun _ => Y) continuous_fst continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply _)

@[simp] lemma consHomeo_apply_zero (Y : Type u) [TopologicalSpace Y] (n : ℕ)
    (p : Y × (Fin n → Y)) : consHomeo Y n p 0 = p.1 := rfl

@[simp] lemma consHomeo_apply_succ (Y : Type u) [TopologicalSpace Y] (n : ℕ)
    (p : Y × (Fin n → Y)) (j : Fin n) : consHomeo Y n p j.succ = p.2 j := by
  change Fin.cons (α := fun _ => Y) p.1 p.2 j.succ = p.2 j
  exact Fin.cons_succ _ _ _

lemma coordPow_succ (n : ℕ) :
    coordPow X (n + 1) = consHomeo |X| n ∘ Prod.map id (coordPow X n) ∘
      coord X (SSetPow X n) ∘ SSet.toTop.map (powSuccIso X n).hom := by
  funext z i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, consHomeo_apply_zero, Prod.map_fst, id]
    change SSet.toTop.map (powProj X (n + 1) 0) z =
      SSet.toTop.map (CartesianMonoidalCategory.fst _ _) (SSet.toTop.map (powSuccIso X n).hom z)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, powSuccIso_hom_fst]
  · simp only [Function.comp_apply, consHomeo_apply_succ, Prod.map_snd]
    change SSet.toTop.map (powProj X (n + 1) j.succ) z =
      SSet.toTop.map (powProj X n j)
        (SSet.toTop.map (CartesianMonoidalCategory.snd _ _) (SSet.toTop.map (powSuccIso X n).hom z))
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, powSuccIso_hom_snd]

/-- `X⁰` is isomorphic to `Δ[0]`. -/
def powZeroIso : SSetPow X 0 ≅ (Δ[0] : SSet.{u}) where
  hom :=
    { app K := TypeCat.ofHom fun _ =>
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) }
  inv :=
    { app K := TypeCat.ofHom fun _ => Fin.elim0
      naturality K L f := by ext x; funext i; exact Fin.elim0 i }
  hom_inv_id := by ext K x; funext i; exact Fin.elim0 i
  inv_hom_id := by
    ext K x

instance : Subsingleton |(Δ[0] : SSet.{u})| :=
  (stdSimplexHomeo 0).symm.injective.subsingleton

lemma isCTHomeo_coordPow_zero : IsCTHomeo (coordPow X 0) := by
  have hsub : Subsingleton |SSetPow X 0| :=
    (TopCat.homeoOfIso (SSet.toTop.mapIso (powZeroIso X))).injective.subsingleton
  have hne : Nonempty |SSetPow X 0| :=
    ⟨(TopCat.homeoOfIso (SSet.toTop.mapIso (powZeroIso X))).symm (stdSimplexHomeo 0 default)⟩
  have hb : Function.Bijective (coordPow X 0) :=
    ⟨fun a b _ => Subsingleton.elim a b, fun f => ⟨hne.some, funext fun i => Fin.elim0 i⟩⟩
  refine ⟨continuous_coordPow X 0, hb, fun T _ _ _ h _ => ?_⟩
  exact continuous_of_const fun _ _ => Subsingleton.elim _ _

/-- The coordinate map `|Xⁿ| → |X|ⁿ` is a compact-test homeomorphism. -/
theorem isCTHomeo_coordPow (n : ℕ) : IsCTHomeo (coordPow X n) := by
  induction n with
  | zero => exact isCTHomeo_coordPow_zero X
  | succ n ih =>
    rw [coordPow_succ]
    exact (consHomeo |X| n).isCTHomeo.comp ((IsCTHomeo.prodMap (Homeomorph.refl _).isCTHomeo
      ih).comp ((isCTHomeo_coord X (SSetPow X n)).comp
        (TopCat.homeoOfIso (SSet.toTop.mapIso (powSuccIso X n))).isCTHomeo))

/-- The coordinate map `|Xⁿ| → |X|ⁿ` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_coordPow (n : ℕ) :
    IsWeakHomotopyEquivalence ⟨coordPow X n, continuous_coordPow X n⟩ :=
  (isCTHomeo_coordPow X n).isWeakHomotopyEquivalence

end PowerRealization

/-! ### Realized specialness -/

namespace GammaSpace

open PowerRealization PiZeroPow

variable (B : GammaSpace.{u})

/-- The realized Segal map `|B(𝐧)| → |B(𝟏)|ⁿ`, `z ↦ (|B(pᵢ)| z)ᵢ`. -/
noncomputable def realizedSegalMap (n : ℕ) :
    C(|PtSSet.toSSet.obj (B.obj.obj (FinPt.of n))|,
      Fin n → |PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))|) :=
  ⟨fun z i => SSet.toTop.map (PtSSet.toSSet.map (B.obj.map (FinPt.proj n i))) z,
    continuous_pi fun _ => (SSet.toTop.map _).hom.continuous⟩

lemma realizedSegalMap_eq (n : ℕ) :
    B.realizedSegalMap n = (⟨coordPow _ n, continuous_coordPow _ n⟩ : C(_, _)).comp
      (SSet.toTop.map (B.segalMap n)).hom := by
  ext z i
  change SSet.toTop.map (PtSSet.toSSet.map (B.obj.map (FinPt.proj n i))) z =
    SSet.toTop.map (powProj _ n i) (SSet.toTop.map (B.segalMap n) z)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- **Realized specialness**: `B` is special iff every realized Segal map into the ordinary
product of realizations is a weak homotopy equivalence. -/
theorem isSpecial_iff_realized :
    B.IsSpecial ↔ ∀ n, IsWeakHomotopyEquivalence (B.realizedSegalMap n) := by
  constructor
  · intro hB n
    rw [realizedSegalMap_eq]
    exact (isWeakHomotopyEquivalence_coordPow _ n).comp (hB n)
  · intro h n
    have := h n
    rw [realizedSegalMap_eq] at this
    exact (isWeakHomotopyEquivalence_coordPow _ n).of_comp_left this

end GammaSpace

end StableAdams.GammaSpaceHomotopyTheory
