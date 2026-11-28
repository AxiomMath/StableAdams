module

public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence
import Mathlib.Topology.Convenient.OpenClosed

@[expose] public section

/-!
# `k`-products preserve quotient maps
-/

open Topology

universe u v w x y z

namespace StableAdams.ArithmeticFractureSquare.CompactTest

/-! ### Locally compact Hausdorff spaces and closed subspaces are `k`-spaces -/

/-- A locally compact Hausdorff space in the test universe is a `k`-space. -/
theorem isGeneratedBy_of_locallyCompact (T : Type u) [TopologicalSpace T]
    [WeaklyLocallyCompactSpace T] [T2Space T] : IsGeneratedBy tests.{u} T := by
  refine ⟨continuous_def.2 fun U hU => ?_⟩
  rw [WithGeneratedByTopology.isOpen_iff] at hU
  set V : Set T := WithGeneratedByTopology.equiv.symm ⁻¹' U
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hV := hU (i := CompHaus.of K) ⟨Subtype.val, continuous_subtype_val⟩
  have hmem : (Subtype.val ⁻¹' V : Set K) ∈ 𝓝 (⟨x, mem_of_mem_nhds hKx⟩ : K) :=
    hV.mem_nhds hx
  obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype _ _ _).mp hmem
  filter_upwards [hW, hKx] with y hyW hyK
  exact hWV (show (⟨y, hyK⟩ : K) ∈ Subtype.val ⁻¹' W from hyW)

/-- Closed subspaces of compact Hausdorff test spaces are `k`-spaces. -/
instance isGeneratedBy_closeds (K : CompHaus.{u}) (F : TopologicalSpace.Closeds (tests K)) :
    IsGeneratedBy tests.{u} F :=
  have : CompactSpace F := isCompact_iff_compactSpace.mp F.isClosed.isCompact
  isGeneratedBy_of_locallyCompact F

/-- A closed subspace of a `k`-space is a `k`-space. -/
theorem isGeneratedBy_of_isClosed {X : Type v} [TopologicalSpace X] [IsGeneratedBy tests.{u} X]
    {F : Set X} (hF : IsClosed F) : IsGeneratedBy tests.{u} F :=
  hF.isGeneratedBy

/-! ### Restriction of a quotient map over a closed subset -/

/-- A quotient map restricted over a closed subset of its codomain is a quotient map. -/
theorem isQuotientMap_restrictPreimage_isClosed {X : Type v} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsQuotientMap f) {s : Set Y} (hs : IsClosed s) :
    IsQuotientMap (s.restrictPreimage f) := by
  refine isQuotientMap_iff_isClosed.2 ⟨hf.surjective.restrictPreimage _, fun V => ⟨fun hV =>
    hV.preimage (hf.continuous.restrictPreimage), fun hV => ?_⟩⟩
  rw [hs.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed, ← hf.isClosed_preimage,
    ← Set.image_val_preimage_restrictPreimage]
  exact (hs.preimage hf.continuous).isClosedEmbedding_subtypeVal.isClosedMap _ hV

/-! ### Products with locally compact Hausdorff spaces carry the product topology -/

section LocallyCompact

variable {X : Type v} [TopologicalSpace X] [IsGeneratedBy tests.{u} X]

/-- For a `k`-space `X` and locally compact Hausdorff `T`, `X × T` is a `k`-space. -/
theorem isGeneratedBy_prod (T : Type u) [TopologicalSpace T] [LocallyCompactSpace T]
    [T2Space T] : IsGeneratedBy tests.{u} (X × T) := by
  have hT := isGeneratedBy_of_locallyCompact T
  refine ⟨continuous_def.2 fun U hU => ?_⟩
  rw [WithGeneratedByTopology.isOpen_iff] at hU
  set V : Set (X × T) := WithGeneratedByTopology.equiv.symm ⁻¹' U
  have hV : ∀ (K : CompHaus.{u}) (φ : C(tests K, X × T)), Continuous fun k => φ k ∈ V :=
    fun K φ => isOpen_iff_continuous_mem.mp (hU φ)
  let c : X → C(T, Prop) := fun x => ⟨fun t => (x, t) ∈ V, by
    rw [IsGeneratedBy.continuous_iff tests.{u}]
    intro K g
    exact hV K ((ContinuousMap.const _ x).prodMk g)⟩
  have hc : Continuous c := by
    rw [IsGeneratedBy.continuous_iff tests.{u}]
    intro K ψ
    have : IsGeneratedBy tests.{u} (tests K × T) := isGeneratedBy_of_locallyCompact _
    let F : C(tests K × T, Prop) := ⟨fun p => (ψ p.1, p.2) ∈ V, by
      rw [IsGeneratedBy.continuous_iff tests.{u}]
      intro L g
      exact hV L ((ψ.prodMap (ContinuousMap.id T)).comp g)⟩
    have hcF : c ∘ ψ = ContinuousMap.curry F := by
      funext k
      rfl
    rw [hcF]
    exact (ContinuousMap.curry F).continuous
  rw [isOpen_iff_continuous_mem]
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨c, hc⟩

/-- For a `k`-space `X` and locally compact Hausdorff `T`, the identity `X ×ₖ T → X × T` is a
homeomorphism: `X ×ₖ T` carries the ordinary product topology. -/
def kProdHomeomorphProd (T : Type u) [TopologicalSpace T] [LocallyCompactSpace T] [T2Space T] :
    kProd.{u} X T ≃ₜ X × T :=
  haveI := isGeneratedBy_prod (X := X) T
  IsGeneratedBy.homeomorph

theorem kProdHomeomorphProd_apply (T : Type u) [TopologicalSpace T] [LocallyCompactSpace T]
    [T2Space T] (p : kProd.{u} X T) :
    kProdHomeomorphProd T p = WithGeneratedByTopology.equiv p := rfl

end LocallyCompact

/-! ### `k`-products of quotient maps -/

section Quotient

variable {A : Type v} {B : Type w} {T : Type x} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace T]

/-- `q ×ₖ 1_T` is a quotient map for a quotient map `q : A → B` of `k`-spaces and any space `T`
(in particular any `k`-space `T`). -/
theorem isQuotientMap_kProdMap_id [IsGeneratedBy tests.{u} A] [IsGeneratedBy tests.{u} B]
    {q : C(A, B)} (hq : IsQuotientMap q) :
    IsQuotientMap (kProdMap.{u} q (ContinuousMap.id T)) := by
  refine ⟨isCoinducing_iff.mpr fun U => ⟨fun hU => ?_, fun hU => hU.preimage
    (kProdMap.{u} q (ContinuousMap.id T)).continuous⟩, fun p => ?_⟩
  swap
  · obtain ⟨a, ha⟩ := hq.surjective (WithGeneratedByTopology.equiv p).1
    refine ⟨WithGeneratedByTopology.equiv.symm (a, (WithGeneratedByTopology.equiv p).2), ?_⟩
    change WithGeneratedByTopology.equiv.symm (q a, _) = p
    rw [ha]
    rfl
  rw [isOpen_iff_continuous_mem] at hU ⊢
  let f' : C(kProd.{u} T A, Prop) :=
    ⟨fun p => kProdMap.{u} q (ContinuousMap.id T) (kSwap.{u}.symm p) ∈ U,
      hU.comp kSwap.{u}.symm.continuous⟩
  let e := expEquiv (A := T) (T := A) f'
  have hgen : ∀ b : B, ContinuousGeneratedBy tests.{u}
      (fun t : T => (WithGeneratedByTopology.equiv.symm (b, t) : kProd.{u} B T) ∈ U) := by
    intro b
    obtain ⟨a, rfl⟩ := hq.surjective b
    exact (WithGeneratedByTopology.equiv (e a)).2
  let g : B → kHom.{u} T Prop := fun b =>
    WithGeneratedByTopology.equiv.symm ⟨_, hgen b⟩
  have hg : Continuous g := by
    rw [hq.continuous_iff]
    have : g ∘ q = e := by
      funext a
      rfl
    rw [this]
    exact e.continuous
  have := ((expEquiv (A := T) (T := B)).symm ⟨g, hg⟩).continuous.comp kSwap.{u}.continuous
  exact this

/-- `1_A ×ₖ q` is a quotient map for a quotient map `q : A → B` of `k`-spaces and any space `T`. -/
theorem isQuotientMap_kProdMap_id_left [IsGeneratedBy tests.{u} A] [IsGeneratedBy tests.{u} B]
    {q : C(A, B)} (hq : IsQuotientMap q) :
    IsQuotientMap (kProdMap.{u} (ContinuousMap.id T) q) := by
  have h := (kSwap.{u} (A := B) (B := T)).isQuotientMap.comp
    ((isQuotientMap_kProdMap_id (T := T) hq).comp (kSwap.{u} (A := T) (B := A)).isQuotientMap)
  exact h

/-- The `k`-product of two quotient maps of `k`-spaces is a quotient map. -/
theorem isQuotientMap_kProdMap {A₁ : Type v} {B₁ : Type w} {A₂ : Type x} {B₂ : Type y}
    [TopologicalSpace A₁] [TopologicalSpace B₁] [TopologicalSpace A₂] [TopologicalSpace B₂]
    [IsGeneratedBy tests.{u} A₁] [IsGeneratedBy tests.{u} B₁] [IsGeneratedBy tests.{u} A₂]
    [IsGeneratedBy tests.{u} B₂] {q₁ : C(A₁, B₁)} {q₂ : C(A₂, B₂)} (hq₁ : IsQuotientMap q₁)
    (hq₂ : IsQuotientMap q₂) : IsQuotientMap (kProdMap.{u} q₁ q₂) :=
  (isQuotientMap_kProdMap_id (T := B₂) hq₁).comp (isQuotientMap_kProdMap_id_left (T := A₁) hq₂)

end Quotient

/-! ### Finite families -/

section Finite

/-- `k(X × kY) ≃ₜ k(X × Y)` (identity on points). -/
def kProdKifyHomeomorph (X : Type v) (Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] :
    kProd.{u} X (kify.{u} Y) ≃ₜ kProd.{u} X Y where
  toEquiv := WithGeneratedByTopology.equiv.trans
    ((Equiv.prodCongr (Equiv.refl X) WithGeneratedByTopology.equiv).trans
      WithGeneratedByTopology.equiv.symm)
  continuous_toFun := by
    refine continuous_of_kify (Y := X × kify.{u} Y) fun K φ => ?_
    exact continuous_symm_comp (g := fun k => ((φ k).1, WithGeneratedByTopology.equiv (φ k).2))
      ((continuous_fst.comp φ.continuous).prodMk
        (WithGeneratedByTopology.continuous_equiv.comp (continuous_snd.comp φ.continuous)))
  continuous_invFun := by
    refine continuous_of_kify (Y := X × Y) fun K φ => ?_
    exact continuous_symm_comp (g := fun k => ((φ k).1,
      (WithGeneratedByTopology.equiv.symm (φ k).2 : kify.{u} Y)))
      ((continuous_fst.comp φ.continuous).prodMk
        (continuous_symm_comp (continuous_snd.comp φ.continuous)))

/-- `∏_{i : Fin (n+1)} Xᵢ ≃ₜ X₀ × ∏_{i : Fin n} X_{i+1}`. -/
def piFinSuccHomeomorph {n : ℕ} (X : Fin (n + 1) → Type v) [∀ i, TopologicalSpace (X i)] :
    (∀ i, X i) ≃ₜ X 0 × ∀ i : Fin n, X i.succ where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_fst.finCons continuous_snd

/-- `k(∏_{i : Fin (n+1)} Xᵢ) ≃ₜ X₀ ×ₖ k(∏_{i : Fin n} X_{i+1})`: the `k`-ified finite product is
the iterated `k`-product. -/
def kifyPiFinSuccHomeomorph {n : ℕ} (X : Fin (n + 1) → Type v) [∀ i, TopologicalSpace (X i)] :
    kify.{u} (∀ i, X i) ≃ₜ kProd.{u} (X 0) (kify.{u} (∀ i : Fin n, X i.succ)) :=
  (kifyHomeomorph (piFinSuccHomeomorph X)).trans (kProdKifyHomeomorph _ _).symm

theorem isQuotientMap_of_subsingleton {X : Type v} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [Subsingleton Y] {f : X → Y} (hf : Function.Surjective f) :
    IsQuotientMap f := by
  refine ⟨isCoinducing_iff.mpr fun U => ⟨fun _ => ?_, fun hU => ?_⟩, hf⟩
  · rcases U.subsingleton_of_subsingleton.eq_empty_or_singleton with h | ⟨y, h⟩
    · simp [h]
    · rw [h, show ({y} : Set Y) = Set.univ from Set.eq_univ_of_forall fun z =>
        Subsingleton.elim z y]
      exact isOpen_univ
  · rcases U.subsingleton_of_subsingleton.eq_empty_or_singleton with h | ⟨y, h⟩
    · simp [h]
    · rw [h, show ({y} : Set Y) = Set.univ from Set.eq_univ_of_forall fun z =>
        Subsingleton.elim z y]
      simp

/-- Finite `k`-products of quotient maps of `k`-spaces are quotient maps: for quotient maps
`qᵢ : Aᵢ → Bᵢ` (`i : Fin n`) of `k`-spaces, `k(∏ qᵢ) : k(∏ Aᵢ) → k(∏ Bᵢ)` is a quotient map. -/
theorem isQuotientMap_kifyMap_piMap : ∀ {n : ℕ} {A : Fin n → Type v} {B : Fin n → Type w}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, IsGeneratedBy tests.{u} (A i)] [∀ i, IsGeneratedBy tests.{u} (B i)]
    {q : ∀ i, C(A i, B i)}, (∀ i, IsQuotientMap (q i)) →
      IsQuotientMap (kifyMap.{u} (ContinuousMap.piMap q))
  | 0, A, B, _, _, _, _, q, hq => by
    have : Subsingleton (kify.{u} (∀ i, B i)) :=
      ⟨fun a b => WithGeneratedByTopology.equiv.injective (Subsingleton.elim _ _)⟩
    refine isQuotientMap_of_subsingleton fun b => ?_
    refine ⟨WithGeneratedByTopology.equiv.symm fun i => i.elim0, Subsingleton.elim _ _⟩
  | n + 1, A, B, _, _, _, _, q, hq => by
    have ih := isQuotientMap_kifyMap_piMap (A := fun i : Fin n => A i.succ)
      (B := fun i : Fin n => B i.succ) (q := fun i => q i.succ) fun i => hq i.succ
    have h := (kifyPiFinSuccHomeomorph.{u} B).symm.isQuotientMap.comp
      ((isQuotientMap_kProdMap (hq 0) ih).comp (kifyPiFinSuccHomeomorph.{u} A).isQuotientMap)
    convert h using 1
    funext p
    apply WithGeneratedByTopology.equiv.injective
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

end Finite

end StableAdams.ArithmeticFractureSquare.CompactTest
