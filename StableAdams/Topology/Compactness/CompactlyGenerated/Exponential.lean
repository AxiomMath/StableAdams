module

public import Mathlib.Topology.Convenient.HomSpace
public import Mathlib.Topology.Category.CompHaus.Basic
public import Aesop.BuiltinRules
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Compact-test exponentials

Fix a universe `u` and let the test spaces be all compact Hausdorff spaces `C : CompHaus.{u}`.
`kY = WithGeneratedByTopology tests Y`, `A ×ₖ T = k(A × T)`, `[A, Z]ₖ = k Hom_C(A, Z)` where
`Hom_C(A, Z) = ContinuousMapGeneratedBy tests A Z` carries Mathlib's compact-test topology, and
`Map_*(A, Z) = k{f ∈ Hom_C(A, Z) | f a₀ = z₀}`.
-/

open Topology

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.CompactTest

/-- The test family: all compact Hausdorff spaces in universe `u`. -/
abbrev tests : CompHaus.{u} → Type u := fun K => K

instance (K : CompHaus.{u}) : LocallyCompactSpace (tests K) := inferInstanceAs
  (LocallyCompactSpace K)

instance (K L : CompHaus.{u}) : IsGeneratedBy tests.{u} (tests K × tests L) where
  continuous_equiv_symm := by
    rw [continuous_def]
    intro U hU
    rw [WithGeneratedByTopology.isOpen_iff] at hU
    exact hU (i := CompHaus.of (K × L)) ⟨_root_.id, continuous_id⟩

/-- `kY`: `Y` with the compact-test (compactly generated) topology. -/
abbrev kify (Y : Type v) [TopologicalSpace Y] : Type v := WithGeneratedByTopology tests.{u} Y

/-- `A ×ₖ T = k(A × T)`. -/
abbrev kProd (A : Type v) (T : Type w) [TopologicalSpace A] [TopologicalSpace T] :=
  kify.{u} (A × T)

/-- `Hom_C(A, Z)`: compact-test-continuous maps with the compact-test hom topology. -/
abbrev Hom (A : Type v) (Z : Type w) [TopologicalSpace A] [TopologicalSpace Z] :=
  ContinuousMapGeneratedBy tests.{u} A Z

/-- `[A, Z]ₖ = k Hom_C(A, Z)`. -/
abbrev kHom (A : Type v) (Z : Type w) [TopologicalSpace A] [TopologicalSpace Z] :=
  kify.{u} (Hom.{u} A Z)

/-- `Map_*(A, Z) = k{f ∈ Hom_C(A, Z) | f a₀ = z₀}`. -/
abbrev MapStar {A : Type v} {Z : Type w} [TopologicalSpace A] [TopologicalSpace Z]
    (a₀ : A) (z₀ : Z) :=
  kify.{u} {f : Hom.{u} A Z // f a₀ = z₀}

variable {A : Type v} {T : Type w} {Z : Type x} [TopologicalSpace A] [TopologicalSpace T]
  [TopologicalSpace Z]

/-- Continuous maps out of `kY` are the compact-test-continuous maps out of `Y`. -/
def ofKify : C(kify.{u} A, Z) ≃ Hom.{u} A Z where
  toFun f := ⟨f ∘ WithGeneratedByTopology.equiv.symm, by
    intro K g
    exact (WithGeneratedByTopology.continuous_from_iff _).mp f.continuous g⟩
  invFun g := ⟨g ∘ WithGeneratedByTopology.equiv,
    (WithGeneratedByTopology.continuous_from_iff _).mpr fun _ f => g.prop f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For a `k`-space `T`, continuous maps into `kY` are the continuous maps into `Y`, and are the
compact-test-continuous maps. -/
def toKify [IsGeneratedBy tests.{u} T] : C(T, kify.{u} Z) ≃ Hom.{u} T Z where
  toFun f := ⟨WithGeneratedByTopology.equiv ∘ f,
    (WithGeneratedByTopology.continuous_equiv.comp f.continuous).continuousGeneratedBy⟩
  invFun g := ⟨WithGeneratedByTopology.equiv.symm ∘ g, by
    rw [IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}),
      IsGeneratedBy.continuous_iff (X := tests.{u})]
    exact g.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exponential law `C(A ×ₖ T, Z) ≃ C(T, [A, Z]ₖ)` for a `k`-space `T`. -/
def expEquiv [IsGeneratedBy tests.{u} T] : C(kProd.{u} A T, Z) ≃ C(T, kHom.{u} A Z) :=
  ofKify.trans (ContinuousMapGeneratedBy.curryEquiv.trans toKify.symm)

@[simp] theorem expEquiv_apply_apply [IsGeneratedBy tests.{u} T] (f : C(kProd.{u} A T, Z))
    (t : T) (a : A) :
    WithGeneratedByTopology.equiv (expEquiv f t) a = f (WithGeneratedByTopology.equiv.symm (a, t)) :=
  rfl

@[simp] theorem expEquiv_symm_apply [IsGeneratedBy tests.{u} T] (g : C(T, kHom.{u} A Z))
    (a : A) (t : T) :
    expEquiv.symm g (WithGeneratedByTopology.equiv.symm (a, t)) =
      WithGeneratedByTopology.equiv (g t) a :=
  rfl

/-- Universal property of `A ×ₖ T` among `k`-spaces: maps into it are pairs of maps. -/
def kProdLift {W : Type*} [TopologicalSpace W] [IsGeneratedBy tests.{u} W] (f : C(W, A))
    (g : C(W, T)) : C(W, kProd.{u} A T) :=
  toKify.symm ⟨fun w => (f w, g w), (f.continuous.prodMk g.continuous).continuousGeneratedBy⟩

theorem kProdLift_apply {W : Type*} [TopologicalSpace W] [IsGeneratedBy tests.{u} W]
    (f : C(W, A)) (g : C(W, T)) (w : W) :
    WithGeneratedByTopology.equiv (kProdLift f g w) = (f w, g w) := rfl

theorem continuous_kProd_fst : Continuous fun p : kProd.{u} A T => (WithGeneratedByTopology.equiv p).1 :=
  continuous_fst.comp WithGeneratedByTopology.continuous_equiv

theorem continuous_kProd_snd : Continuous fun p : kProd.{u} A T => (WithGeneratedByTopology.equiv p).2 :=
  continuous_snd.comp WithGeneratedByTopology.continuous_equiv

/-! ### Hausdorff domains: compact-test topology = compact-open topology -/

/-- For a `k`-space `A`, compact-test-continuous maps out of `A` are the continuous maps. -/
def homEquivContinuousMap [IsGeneratedBy tests.{u} A] : Hom.{u} A Z ≃ C(A, Z) where
  toFun g := ⟨g, (IsGeneratedBy.continuous_iff (X := tests.{u}) _).mpr g.prop⟩
  invFun f := ⟨f, f.continuous.continuousGeneratedBy⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- If `A` is a Hausdorff `k`-space (in the test universe), the compact-test topology on
`Hom_C(A, Z)` is the compact-open topology on `C(A, Z)`. -/
def homHomeomorphCompactOpen {A : Type u} [TopologicalSpace A] [IsGeneratedBy tests.{u} A]
    [T2Space A] : Hom.{u} A Z ≃ₜ C(A, Z) where
  toEquiv := homEquivContinuousMap
  continuous_toFun := by
    rw [ContinuousMap.compactOpen_eq_iInf_induced, continuous_iInf_rng]
    intro K
    rw [continuous_iInf_rng]
    intro hK
    rw [continuous_induced_rng]
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact ContinuousMapGeneratedBy.continuous_precomp (X := tests.{u}) (i := CompHaus.of K)
      ⟨Subtype.val, continuous_subtype_val⟩
  continuous_invFun := by
    rw [ContinuousMapGeneratedBy.continuous_iff]
    intro K f
    exact ContinuousMap.continuous_precomp f

/-- `k` is functorial for continuous maps. -/
def kifyMap {Y : Type v} {Y' : Type w} [TopologicalSpace Y] [TopologicalSpace Y'] (f : C(Y, Y')) :
    C(kify.{u} Y, kify.{u} Y') :=
  ⟨WithGeneratedByTopology.equiv.symm ∘ f ∘ WithGeneratedByTopology.equiv, by
    rw [WithGeneratedByTopology.continuous_from_iff]
    intro K g
    exact (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) (f ∘ g)).mpr
      (f.continuous.comp g.continuous)⟩

/-- `k` sends homeomorphisms to homeomorphisms. -/
def kifyHomeomorph {Y : Type v} {Y' : Type w} [TopologicalSpace Y] [TopologicalSpace Y']
    (e : Y ≃ₜ Y') : kify.{u} Y ≃ₜ kify.{u} Y' where
  toEquiv := WithGeneratedByTopology.equiv.trans (e.toEquiv.trans WithGeneratedByTopology.equiv.symm)
  continuous_toFun := (kifyMap.{u} ⟨e, e.continuous⟩).continuous
  continuous_invFun := (kifyMap.{u} ⟨e.symm, e.symm.continuous⟩).continuous

/-! ### The pointed exponential law -/

section Pointed

variable [IsGeneratedBy tests.{u} T] (a₀ : A) (z₀ : Z)

/-- Maps `A ×ₖ T → Z` sending `{a₀} × T` to `z₀`. -/
abbrev PointedFamily := {f : C(kProd.{u} A T, Z) // ∀ t, f (WithGeneratedByTopology.equiv.symm (a₀, t)) = z₀}

/-- `{f : C(A ×ₖ T, Z) | f(a₀, -) = z₀} ≃ C(T, Map_*(A, Z))`. -/
def pointedFamilyEquiv : PointedFamily.{u} (T := T) a₀ z₀ ≃ C(T, MapStar.{u} a₀ z₀) where
  toFun f := toKify.symm ⟨fun t => ⟨WithGeneratedByTopology.equiv (expEquiv f.1 t), f.2 t⟩,
    (Continuous.subtype_mk (WithGeneratedByTopology.continuous_equiv.comp
      (expEquiv f.1).continuous) _).continuousGeneratedBy⟩
  invFun g := ⟨expEquiv.symm ((kifyMap.{u} ⟨Subtype.val, continuous_subtype_val⟩).comp g),
    fun t => (WithGeneratedByTopology.equiv (g t)).2⟩
  left_inv f := by ext; rfl
  right_inv g := by ext; rfl

/-- `T₊ = T ⊔ {+}`. -/
abbrev Plus (T : Type w) := T ⊕ PUnit.{1}

/-- The wedge `A × {+} ∪ {a₀} × T₊ ⊆ A ×ₖ T₊`. -/
def wedge : Set (kProd.{u} A (Plus T)) :=
  {p | (WithGeneratedByTopology.equiv p).1 = a₀ ∨ (WithGeneratedByTopology.equiv p).2 = Sum.inr ()}

/-- The smash `A ∧ T₊`: the quotient of `A ×ₖ T₊` collapsing the wedge. -/
abbrev Smash := Quot fun p q : kProd.{u} A (Plus T) => p ∈ wedge a₀ ∧ q ∈ wedge a₀

/-- The basepoint of `A ∧ T₊`. -/
def smashBase : Smash.{u} (T := T) a₀ :=
  Quot.mk _ (WithGeneratedByTopology.equiv.symm (a₀, Sum.inr ()))

theorem sum_elim_eq_getLeft {α β γ : Type*} (g : α → γ) (c : β → γ) (x : α ⊕ β)
    (hx : x.isLeft) : Sum.elim g c x = g (x.getLeft hx) := by
  cases x with
  | inl a => rfl
  | inr b => simp at hx

/-- Extension of a family over the disjoint basepoint. -/
def extendPlus (f : C(kProd.{u} A T, Z)) (p : kProd.{u} A (Plus T)) : Z :=
  Sum.elim (fun t => f (WithGeneratedByTopology.equiv.symm ((WithGeneratedByTopology.equiv p).1, t)))
    (fun _ => z₀) (WithGeneratedByTopology.equiv p).2

omit [IsGeneratedBy tests.{u} T] in
theorem continuous_extendPlus (f : C(kProd.{u} A T, Z)) : Continuous (extendPlus z₀ f) := by
  rw [WithGeneratedByTopology.continuous_from_iff]
  intro K φ
  set U : Set (tests K) := {k | ((φ k).2).isLeft = true}
  have hUc : IsClopen U := by
    have : U = (fun k => (φ k).2) ⁻¹' Set.range Sum.inl := by
      ext k
      simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range]
      cases (φ k).2 <;> simp
    rw [this]
    exact isClopen_range_inl.preimage (continuous_snd.comp φ.continuous)
  rw [← continuousOn_univ, ← Set.union_compl_self U]
  refine (continuousOn_union_iff_of_isClosed hUc.isClosed hUc.compl.isClosed).mpr ⟨?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : CompactSpace U := isCompact_iff_compactSpace.mp hUc.isClosed.isCompact
    let ψ : U → A × T := fun k => ((φ k).1, Sum.getLeft ((φ k).2) k.2)
    have hψ2 : Continuous fun k : U => Sum.getLeft ((φ k).2) k.2 := by
      rw [(IsOpenEmbedding.inl (X := T) (Y := PUnit.{1})).isEmbedding.continuous_iff]
      have : (Sum.inl ∘ fun k : U => Sum.getLeft ((φ k).2) k.2) =
          fun k : U => (φ k).2 := by
        funext k
        exact Sum.inl_getLeft _ k.2
      rw [this]
      exact continuous_snd.comp (φ.continuous.comp continuous_subtype_val)
    have hψ : Continuous ψ :=
      ((continuous_fst.comp φ.continuous).comp continuous_subtype_val).prodMk hψ2
    have hf := (WithGeneratedByTopology.continuous_from_iff _).mp f.continuous
      (i := CompHaus.of U) ⟨ψ, hψ⟩
    convert hf using 1
    funext k
    simp only [Set.domRestrict_apply, Function.comp_apply, extendPlus]
    change Sum.elim _ _ (φ k).2 = _
    obtain ⟨k, hk⟩ := k
    exact sum_elim_eq_getLeft _ _ _ hk
  · refine (continuousOn_const (c := z₀)).congr fun k hk => ?_
    simp only [Function.comp_apply, extendPlus]
    change Sum.elim _ _ (φ k).2 = z₀
    generalize hx : (φ k).2 = x
    cases x with
    | inl t => simp [U, hx] at hk
    | inr _ => rfl

/-- `A ×ₖ T → A ×ₖ T₊`. -/
def inclPlus : C(kProd.{u} A T, kProd.{u} A (Plus T)) :=
  kifyMap.{u} ⟨Prod.map id Sum.inl, continuous_id.prodMap continuous_inl⟩

/-- The quotient map `A ×ₖ T₊ → A ∧ T₊`. -/
def smashMk : C(kProd.{u} A (Plus T), Smash.{u} (T := T) a₀) := ⟨Quot.mk _, continuous_quot_mk⟩

omit [IsGeneratedBy tests.{u} T] in
theorem extendPlus_eq_of_mem_wedge (f : PointedFamily.{u} (T := T) a₀ z₀) {p : kProd.{u} A (Plus T)}
    (hp : p ∈ wedge a₀) : extendPlus z₀ f.1 p = z₀ := by
  unfold extendPlus
  rcases hp with h | h
  · generalize hx : (WithGeneratedByTopology.equiv p).2 = x
    cases x with
    | inl t =>
      simp only [Sum.elim_inl, h]
      exact f.2 t
    | inr _ => rfl
  · rw [h]
    rfl

/-- `C_*(A ∧ T₊, Z) ≃ {f : C(A ×ₖ T, Z) | f(a₀, -) = z₀}`. -/
def smashEquiv : {F : C(Smash.{u} (T := T) a₀, Z) // F (smashBase a₀) = z₀} ≃
    PointedFamily.{u} (T := T) a₀ z₀ where
  toFun F := ⟨F.1.comp ((smashMk a₀).comp inclPlus), fun t => by
    refine Eq.trans ?_ F.2
    exact congrArg F.1 (Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩)⟩
  invFun f := ⟨⟨Quot.lift (extendPlus z₀ f.1) fun p q h =>
      (extendPlus_eq_of_mem_wedge a₀ z₀ f h.1).trans (extendPlus_eq_of_mem_wedge a₀ z₀ f h.2).symm,
    continuous_quot_lift _ (continuous_extendPlus z₀ f.1)⟩, rfl⟩
  left_inv F := by
    apply Subtype.ext
    ext x
    induction x using Quot.ind with | mk p => ?_
    change extendPlus z₀ (F.1.comp ((smashMk a₀).comp inclPlus)) p = F.1 (Quot.mk _ p)
    unfold extendPlus
    generalize hx : (WithGeneratedByTopology.equiv p).2 = x
    cases x with
    | inl t =>
      simp only [Sum.elim_inl, ContinuousMap.comp_apply]
      congr 2
      change Quot.mk _ (WithGeneratedByTopology.equiv.symm
        ((WithGeneratedByTopology.equiv p).1, Sum.inl t)) = Quot.mk _ p
      rw [← hx]
      rfl
    | inr _ =>
      simp only [Sum.elim_inr]
      refine F.2.symm.trans ?_
      exact congrArg F.1 (Quot.sound ⟨Or.inr rfl, Or.inr hx⟩)
  right_inv f := rfl

/-- `compact-test-pointed-exponential` (pointed part):
`C_*(A ∧ T₊, Z) ≃ C(T, Map_*(A, Z))` for a `k`-space `T`. -/
def smashPointedExpEquiv : {F : C(Smash.{u} (T := T) a₀, Z) // F (smashBase a₀) = z₀} ≃
    C(T, MapStar.{u} a₀ z₀) :=
  (smashEquiv a₀ z₀).trans (pointedFamilyEquiv a₀ z₀)

theorem smashPointedExpEquiv_apply (F : {F : C(Smash.{u} (T := T) a₀, Z) // F (smashBase a₀) = z₀})
    (t : T) (a : A) :
    (WithGeneratedByTopology.equiv (smashPointedExpEquiv a₀ z₀ F t)).1 a =
      F.1 (Quot.mk _ (WithGeneratedByTopology.equiv.symm (a, Sum.inl t))) := rfl

end Pointed

end StableAdams.ArithmeticFractureSquare.CompactTest
