module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.SmashRelativeHomology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The quotient fibre: pushout excision and the relative comparison `qfSmash`

* `pushoutSep`, **`pushoutRelEquiv`** (types): in a pushout square `t, l, r, b` with `t` injective, `r` restricts to a
  bijection `(range t)ᶜ ≃ (range b)ᶜ`;
* for the actual quotient fibre `QF = Sing ∏_t V_t ⊔_W Δ[0]` of a block with a positive-rank index:
  `mono_qfInr`, `qfPair = (QF, Δ[0])`, `wToQF : (Sing ∏_t V_t, W) ⟶ (QF, Δ[0])`, and
  **`isIso_homologyMap_wToQF`**: it is a relative homology isomorphism (bijection on relative simplices, Tau Ceti port);
* **`qfRel : (QF, Δ[0]) ⟶ (Sing Y, Sing {∞})`** with ambient part the actual `qfSmash`, `wToQF_qfRel`
  (`wToQF ≫ qfRel = smashRel`), and **`isIso_homologyMap_qfRel`**: with `isIso_homologyMap_smashRel`, `qfSmash` induces isomorphisms on
  relative homology in every degree, with any coefficients in an abelian category with coproducts.
-/

open CategoryTheory Limits Opposite Topology OnePoint Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

universe v u

section TypesPush

variable {X₁ X₂ X₃ X₄ : Type} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

open Classical in
/-- A separating function out of a pushout of types. -/
def pushoutSep (h : IsPushout t l r b) : X₄ ⟶ Option X₂ :=
  h.desc (↾fun x => if x ∈ Set.range t then none else Option.some x) (↾fun _ => none) (by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    change (if t a ∈ Set.range t then none else Option.some (t a)) = none
    simp only [Set.mem_range_self, ↓reduceIte])

open Classical in
theorem pushoutSep_r (h : IsPushout t l r b) (x : X₂) :
    pushoutSep h (r x) = if x ∈ Set.range t then none else Option.some x :=
  ConcreteCategory.congr_hom (h.inl_desc _ _ _) x

theorem pushoutSep_b (h : IsPushout t l r b) (c : X₃) : pushoutSep h (b c) = none :=
  ConcreteCategory.congr_hom (h.inr_desc _ _ _) c

theorem pushoutSep_r_of_not_mem (h : IsPushout t l r b) {x : X₂} (hx : x ∉ Set.range t) :
    pushoutSep h (r x) = Option.some x := by
  classical
  rw [pushoutSep_r]
  simp only [hx, ↓reduceIte]

/-- **`r` restricts to a bijection `(range t)ᶜ ≃ (range b)ᶜ`.** -/
def pushoutRelEquiv (h : IsPushout t l r b) :
    ((Set.range t)ᶜ : Set X₂) ≃ ((Set.range b)ᶜ : Set X₄) :=
  Equiv.ofBijective (fun x => ⟨r x.1, fun ⟨c, hc⟩ => by
      have h1 := pushoutSep_r_of_not_mem h x.2
      rw [← hc, pushoutSep_b] at h1
      cases h1⟩)
    ⟨fun x y hxy => by
      have h1 := pushoutSep_r_of_not_mem h x.2
      have h2 := pushoutSep_r_of_not_mem h y.2
      have e : r x.1 = r y.1 := congrArg Subtype.val hxy
      rw [e, h2] at h1
      exact Subtype.ext (Option.some_injective _ h1).symm,
    fun z => by
      rcases Types.eq_or_eq_of_isPushout h z.1 with ⟨x, hx⟩ | ⟨c, hc⟩
      · refine ⟨⟨x, fun ⟨s, hs⟩ => z.2 ⟨l s, ?_⟩⟩, Subtype.ext hx⟩
        rw [← hx, ← hs]
        exact (ConcreteCategory.congr_hom h.w s).symm
      · exact absurd ⟨c, hc⟩ z.2⟩

theorem pushoutRelEquiv_apply (h : IsPushout t l r b) (x : ((Set.range t)ᶜ : Set X₂)) :
    (pushoutRelEquiv h x).1 = r x.1 := rfl

theorem injective_b_of_isPushout (h : IsPushout t l r b) (ht : Function.Injective t) : Function.Injective b :=
  Types.pushoutCocone_inr_injective_of_isColimit h.isColimit ht

end TypesPush

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- The pushout square of the quotient fibre. -/
theorem isPushout_qf : IsPushout (fibreW I A).ι (toPt0 I A) (pushout.inl (fibreW I A).ι (toPt0 I A))
    (pushout.inr (fibreW I A).ι (toPt0 I A)) := IsPushout.of_hasPushout _ _

/-- The levelwise pushout squares. -/
theorem isPushout_qf_app (m : SimplexCategoryᵒᵖ) :
    IsPushout ((fibreW I A).ι.app m) ((toPt0 I A).app m) ((pushout.inl (fibreW I A).ι (toPt0 I A)).app m)
      ((pushout.inr (fibreW I A).ι (toPt0 I A)).app m) :=
  (isPushout_qf I A).map ((evaluation _ _).obj m)

theorem injective_fibreW_ι_app (m : SimplexCategoryᵒᵖ) : Function.Injective ((fibreW I A).ι.app m) :=
  fun _ _ h => Subtype.ext h

instance mono_qfInr : Mono (pushout.inr (fibreW I A).ι (toPt0 I A)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  exact (mono_iff_injective _).2 (injective_b_of_isPushout (isPushout_qf_app I A m) (injective_fibreW_ι_app I A m))

/-- The pair `(QF, Δ[0])`. -/
abbrev qfPair : SSetPair.{0} := SSetPair.of (pushout.inr (fibreW I A).ι (toPt0 I A))

/-- `(Sing ∏_t V_t, W) ⟶ (QF, Δ[0])`. -/
def wToQF : wPair I A ⟶ qfPair I A :=
  SSetPair.homMk (toPt0 I A) (pushout.inl (fibreW I A).ι (toPt0 I A)) (pushout.condition).symm

/-- The levelwise bijection of relative simplices. -/
def wToQFEquiv (k : ℕ) : (wPair I A).RelativeSimplex k ≃ (qfPair I A).RelativeSimplex k :=
  pushoutRelEquiv (isPushout_qf_app I A (op ⦋k⦌))

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- **Pushout excision**: `(Sing ∏_t V_t, W) ⟶ (QF, Δ[0])` is a relative homology isomorphism. -/
theorem isIso_homologyMap_wToQF (k : ℕ) : IsIso (SSetPair.homologyMap (wToQF I A) R k) :=
  SSetPair.isIso_homologyMap_of_relativeSimplex_equiv (wToQF I A) R (wToQFEquiv I A) (fun _ _ => rfl) k

/-- The vertex inclusion `Δ[0] ⟶ Sing {∞}`. -/
abbrev ptToInfty : Δ[0] ⟶ TopCat.toSSet.obj (TopCat.of ({∞} : Set (SmashY I A))) := SSet.const (vInfty' I A)

/-- **The quotient comparison as a map of pairs** `(QF, Δ[0]) ⟶ (Sing Y, Sing {∞})`. -/
def qfRel [Nonempty (PosIdx I A)] : qfPair I A ⟶ inftySPair I A :=
  SSetPair.homMk (ptToInfty I A) (qfSmash I A) (by
    change ptToInfty I A ≫ TopCat.toSSet.map (TopCat.ofHom (subIncl ({∞} : Set (SmashY I A)))) =
      pushout.inr (fibreW I A).ι (toPt0 I A) ≫ qfSmash I A
    rw [inr_qfSmash, SSet.const_comp]
    rfl)

theorem wToQF_qfRel [Nonempty (PosIdx I A)] : wToQF I A ≫ qfRel I A = smashRel I A := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · rfl
  · change pushout.inl (fibreW I A).ι (toPt0 I A) ≫ qfSmash I A = singSmash I A
    exact inl_qfSmash I A

/-- **`qfSmash` is a relative homology isomorphism** `H(QF, Δ[0]) ≅ H(Sing Y, Sing {∞})`. -/
theorem isIso_homologyMap_qfRel [Nonempty (PosIdx I A)] (k : ℕ) :
    IsIso (SSetPair.homologyMap (qfRel I A) R k) := by
  have h1 := isIso_homologyMap_wToQF I A R k
  have h2 := isIso_homologyMap_smashRel I A R k
  have hw : SSetPair.homologyMap (wToQF I A) R k ≫ SSetPair.homologyMap (qfRel I A) R k =
      SSetPair.homologyMap (smashRel I A) R k := by
    rw [← SSetPair.homologyMap_comp, wToQF_qfRel]
  have : IsIso (SSetPair.homologyMap (wToQF I A) R k ≫ SSetPair.homologyMap (qfRel I A) R k) := by
    rw [hw]
    exact h2
  exact IsIso.of_isIso_comp_left (SSetPair.homologyMap (wToQF I A) R k) (SSetPair.homologyMap (qfRel I A) R k)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
