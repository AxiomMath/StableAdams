module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinRelativeLifting
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.FatGermBijection
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyExtension
public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.IsomorphismTest
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.SimplicialProMorphism
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LocalizationHomotopy
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.CoskeletalTest
import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.Pointed
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The germ bijection from thin relative lifting

From `FatSimplicial.thinRelSimp`, conditional only on the relative fat/thin comparison
`Fat.FatThinRel`:

* `thinSurj`: every map out of `diag PB S` is homotopic, after a refinement, to the pullback of a
  map out of `diag QB S'`;
* `thinInj`: two maps out of `diag QB S` whose pullbacks are homotopic become homotopic after a
  refinement;
* **`bijective_pre_αD_rel`**, **`coskWeq_hypToCechSimp_rel`**: the germ bijection and the
  coskeletal ♮-test for the simplicial-scheme comparison, conditional only on `FatThinRel`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace FatSimplicial

open Fat KanLift

variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}}
  [∀ n, IsLocallyNoetherian (X.obj n)] [IsSepClosed Ω] {N : ℕ}
  (hΩ₀ : ∀ p ≤ N, ∀ z : X.obj (op ⦋p⦌),
    Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))
  (hT : ∀ p ≤ N, TruncCechRefine Ω (X.obj (op ⦋p⦌)) N)
  {E : SSet.{u}} [KanComplex E] [SimplicialObject.IsCoskeletal E N]
  (hR : ∀ S, FatThinRel ((PB Ω X).obj S) E ∧ FatThinRel ((QB Ω X).obj S) E)

omit [∀ n, IsLocallyNoetherian (X.obj n)] [IsSepClosed Ω] [KanComplex E] in
/-- The empty map out of `D ⊗ ⊥`. -/
def emptyR (D L : SSet.{u}) (E : SSet.{u}) : D ⊗ (((⊥ : L.Subcomplex)) : SSet.{u}) ⟶ E where
  app _ := TypeCat.ofHom fun x => x.2.2.elim
  naturality _ _ _ := by ext x; exact x.2.2.elim

/-- The empty map out of `(D ⊗ ⊥) ⊗ Δ[1]`. -/
def emptyR' (D L : SSet.{u}) (E : SSet.{u}) :
    (D ⊗ (((⊥ : L.Subcomplex)) : SSet.{u})) ⊗ Δ[1] ⟶ E where
  app _ := TypeCat.ofHom fun x => x.1.2.2.elim
  naturality _ _ _ := by ext x; exact x.1.2.2.elim

@[reassoc] lemma toZ0_whisker_fst {D D' : SSet.{u}} (f : D ⟶ D') :
    toZ0 D ≫ (f ▷ (Δ[0] : SSet.{u})) ≫ CartesianMonoidalCategory.fst _ _ = f := rfl

@[reassoc] lemma toZ0_whisker {D D' : SSet.{u}} (f : D ⟶ D') :
    toZ0 D ≫ (f ▷ (Δ[0] : SSet.{u})) = f ≫ toZ0 D' := rfl

include hΩ₀ hT hR in
/-- **Surjectivity on thin homotopy classes.** -/
theorem thinSurj (v₀ : E _⦋0⦌) {S : SimplicialRigidHypercover Ω X}
    (g : Fat.diag ((PB Ω X).obj S) ⟶ E) :
    ∃ (S' : SimplicialRigidHypercover Ω X) (h : S' ⟶ S) (c : Fat.diag ((QB Ω X).obj S') ⟶ E),
      toHo.map (diagMap ((αB Ω X).app S') ≫ c) = toHo.map (diagMap ((PB Ω X).map h) ≫ g) := by
  let K : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  obtain ⟨S', h, c₀, H₀, -, hH0, hH1, -⟩ := thinRelSimp hΩ₀ hT v₀ hR K
    (CartesianMonoidalCategory.fst _ _ ≫ g) (emptyR _ _ E) (emptyR' _ _ E)
    (by ext n x; exact x.2.2.elim) (by ext n x; exact x.2.2.elim)
  refine ⟨S', h, toZ0 _ ≫ c₀, ((toHo_map_eq_iff_homotopy _ _).2 ⟨HoLim.mkHomotopy
    ((toZ0 _ ▷ Δ[1]) ≫ H₀) ?_ ?_⟩).symm⟩
  · rw [← Category.assoc, ι₀_comp, Category.assoc, hH0, toZ0_whisker_fst_assoc]
  · rw [← Category.assoc, ι₁_comp, Category.assoc, hH1, toZ0_whisker_assoc]

/-- The edge `Δ[1] ⟶ Δ[0] ⊗ Δ[1]`. -/
abbrev edge : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)

lemma ι₀_edge (D : SSet.{u}) : (ι₀ : D ⟶ D ⊗ Δ[1]) ≫ (D ◁ edge) = toZ0 D ≫ (D ◁ ι₀) := rfl
lemma ι₁_edge (D : SSet.{u}) : (ι₁ : D ⟶ D ⊗ Δ[1]) ≫ (D ◁ edge) = toZ0 D ≫ (D ◁ ι₁) := rfl

include hΩ₀ hT hR in
/-- **Injectivity on thin homotopy classes.** -/
theorem thinInj (v₀ : E _⦋0⦌) {S : SimplicialRigidHypercover Ω X}
    (g₁ g₂ : Fat.diag ((QB Ω X).obj S) ⟶ E)
    (hg : toHo.map (diagMap ((αB Ω X).app S) ≫ g₁) = toHo.map (diagMap ((αB Ω X).app S) ≫ g₂)) :
    ∃ (S' : SimplicialRigidHypercover Ω X) (h : S' ⟶ S),
      toHo.map (diagMap ((QB Ω X).map h) ≫ g₁) = toHo.map (diagMap ((QB Ω X).map h) ≫ g₂) := by
  obtain ⟨H₀⟩ := homotopy_of_toHo_map_eq hg
  let DP := Fat.diag ((PB Ω X).obj S)
  let b : DP ⊗ ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⟶ E := (DP ◁ CartesianMonoidalCategory.snd _ _) ≫ H₀.h
  let HK : (DP ⊗ (Kb.{u} : SSet.{u})) ⊗ Δ[1] ⟶ E :=
    CartesianMonoidalCategory.fst _ _ ≫ (DP ◁ Kb.ι) ≫ b
  have h0 : ι₀ ≫ HK = (DP ◁ Kb.ι) ≫ b := by
    simp only [HK]
    rw [ι₀_fst_assoc]
  have h1 : ι₁ ≫ HK = (diagMap ((αB Ω X).app S) ▷ (Kb.{u} : SSet.{u})) ≫ pairMap g₁ g₂ := by
    simp only [HK]
    rw [ι₁_fst_assoc, pairMap_homotopy]
  obtain ⟨S', h, c, -, hcK, -, -, -⟩ := thinRelSimp hΩ₀ hT v₀ hR Kb b (pairMap g₁ g₂) HK h0 h1
  refine ⟨S', h, (toHo_map_eq_iff_homotopy _ _).2 ⟨HoLim.mkHomotopy (_ ◁ edge ≫ c) ?_ ?_⟩⟩
  · rw [← Category.assoc, ι₀_edge, Category.assoc, ← j₀_ι, MonoidalCategory.whiskerLeft_comp_assoc,
      hcK, whisker_exchange_assoc, j₀_pairMap, toZ0_whisker_fst_assoc]
  · rw [← Category.assoc, ι₁_edge, Category.assoc, ← j₁_ι, MonoidalCategory.whiskerLeft_comp_assoc,
      hcK, whisker_exchange_assoc, j₁_pairMap, toZ0_whisker_fst_assoc]

include hΩ₀ hT hR in
lemma inj_core_rel (S : SimplicialRigidHypercover Ω X)
    (ψ₁ ψ₂ : toHo.obj (Fat.diag ((QB Ω X).obj S)) ⟶ toHo.obj E)
    (e : toHo.map (diagMap ((αB Ω X).app S)) ≫ ψ₁ = toHo.map (diagMap ((αB Ω X).app S)) ≫ ψ₂) :
    Pro.Germ.mk (X := Pro.mapObj toHo (QD Ω X)) S ψ₁ =
      Pro.Germ.mk (X := Pro.mapObj toHo (QD Ω X)) S ψ₂ := by
  obtain ⟨g₁, rfl⟩ := toHo_map_surjective' (E := E) _ ψ₁
  obtain ⟨g₂, rfl⟩ := toHo_map_surjective' (E := E) _ ψ₂
  by_cases hE : Nonempty (E _⦋0⦌)
  · rw [← Functor.map_comp, ← Functor.map_comp] at e
    obtain ⟨S', h, key⟩ := thinInj hΩ₀ hT hR hE.some g₁ g₂ e
    rw [Pro.Germ.mk_restrict (X := Pro.mapObj toHo (QD Ω X)) h (toHo.map g₁),
      Pro.Germ.mk_restrict (X := Pro.mapObj toHo (QD Ω X)) h (toHo.map g₂)]
    rw [Functor.map_comp, Functor.map_comp] at key
    exact congrArg _ key
  · have h0 : IsEmpty ((Fat.diag ((QB Ω X).obj S)) _⦋0⦌) := ⟨fun x => hE ⟨g₁.app _ x⟩⟩
    rw [hom_ext_of_zero h0 g₁ g₂]

include hΩ₀ hT hR in
/-- **The germ bijection for the diagonal comparison**, conditional only on the relative fat/thin
comparison. -/
theorem bijective_pre_αD_rel :
    Function.Bijective (Pro.Hom.pre ((Pro.map toHo).map (αD Ω X)) (c := toHo.obj E)) := by
  constructor
  · intro x₁ x₂ hx
    obtain ⟨S₁, χ₁, rfl⟩ := Pro.Germ.mk_surjective (X := Pro.mapObj toHo (QD Ω X)) x₁
    obtain ⟨S₂, χ₂, rfl⟩ := Pro.Germ.mk_surjective (X := Pro.mapObj toHo (QD Ω X)) x₂
    rw [Pro.Germ.mk_restrict (X := Pro.mapObj toHo (QD Ω X)) (IsCofiltered.minToLeft S₁ S₂) χ₁,
      Pro.Germ.mk_restrict (X := Pro.mapObj toHo (QD Ω X)) (IsCofiltered.minToRight S₁ S₂) χ₂] at hx ⊢
    generalize (Pro.mapObj toHo (QD Ω X)).F.map (IsCofiltered.minToLeft S₁ S₂) ≫ χ₁ = ψ₁ at *
    generalize (Pro.mapObj toHo (QD Ω X)).F.map (IsCofiltered.minToRight S₁ S₂) ≫ χ₂ = ψ₂ at *
    generalize IsCofiltered.min S₁ S₂ = S at *
    rw [pre_mk_αD, pre_mk_αD] at hx
    obtain ⟨S₃, a, b, hab⟩ := Pro.Germ.exists_of_mk_eq (P := Pro.mapObj toHo (PD Ω X)) hx
    obtain rfl : a = b := Subsingleton.elim _ _
    rw [Pro.Germ.mk_restrict (X := Pro.mapObj toHo (QD Ω X)) a ψ₁,
      Pro.Germ.mk_restrict (X := Pro.mapObj toHo (QD Ω X)) a ψ₂]
    refine inj_core_rel hΩ₀ hT hR S₃ _ _ ?_
    have hn := congrArg toHo.map (diag_naturality (Ω := Ω) (X := X) a)
    simp only [Functor.map_comp] at hn
    change toHo.map (diagMap ((αB Ω X).app S₃)) ≫ toHo.map (diagMap ((QB Ω X).map a)) ≫ ψ₁ =
      toHo.map (diagMap ((αB Ω X).app S₃)) ≫ toHo.map (diagMap ((QB Ω X).map a)) ≫ ψ₂
    rw [← Category.assoc, ← Category.assoc, ← hn, Category.assoc, Category.assoc]
    exact hab
  · intro x
    obtain ⟨S, χ, rfl⟩ := Pro.Germ.mk_surjective (X := Pro.mapObj toHo (PD Ω X)) x
    obtain ⟨g, rfl⟩ := toHo_map_surjective' (E := E) _ χ
    by_cases hE : Nonempty (E _⦋0⦌)
    · obtain ⟨S', h, c, hc⟩ := thinSurj hΩ₀ hT hR hE.some g
      refine ⟨Pro.Germ.mk (X := Pro.mapObj toHo (QD Ω X)) S' (toHo.map c), ?_⟩
      rw [pre_mk_αD, Pro.Germ.mk_restrict (X := Pro.mapObj toHo (PD Ω X)) h (toHo.map g),
        ← Functor.map_comp, hc, Functor.map_comp]
      rfl
    · have hP0 : IsEmpty ((Fat.diag ((PB Ω X).obj S)) _⦋0⦌) := ⟨fun x => hE ⟨g.app _ x⟩⟩
      have hQ0 := isEmpty_QB_of_PB S hP0
      refine ⟨Pro.Germ.mk (X := Pro.mapObj toHo (QD Ω X)) S (toHo.map (emptyFrom hQ0 E)), ?_⟩
      rw [pre_mk_αD, ← Functor.map_comp, hom_ext_of_zero hP0 (diagMap _ ≫ _) g]

section Final

/-- **The simplicial-scheme comparison passes the coskeletal ♮-test**, conditional only on the
relative fat/thin comparison `FatThinRel` for the bisimplicial types. -/
theorem coskWeq_hypToCechSimp_rel
    (hΩ₀ : ∀ p : ℕ, ∀ z : X.obj (op ⦋p⦌),
      Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))
    (hT : ∀ n p : ℕ, p ≤ n → TruncCechRefine Ω (X.obj (op ⦋p⦌)) n)
    (hR : ∀ (E : SSet.{u}) [KanComplex E] (S : SimplicialRigidHypercover Ω X),
      FatThinRel ((PB Ω X).obj S) E ∧ FatThinRel ((QB Ω X).obj S) E) :
    Pro.CoskWeq ((Pro.map toHo).map (hypToCechSimp Ω X)) := by
  have hα : Pro.CoskWeq ((Pro.map toHo).map (αD Ω X)) := fun n V hV =>
    bijective_pre_αD_rel (N := n) (fun p _ => hΩ₀ p) (fun p hp => hT n p hp) (hR _)
  have e : hypToMidSimp Ω X = (Pro.isoOfNatIso (hypIsoPD Ω X)).hom ≫ αD Ω X ≫
      (Pro.isoOfNatIso (cechIsoQD Ω X)).inv := by
    rw [← Category.assoc, ← hypToMidSimp_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hypToCechSimp, e, Functor.map_comp]
  refine Pro.CoskWeq.comp ?_ (Pro.CoskWeq.of_isIso _)
  rw [Functor.map_comp, Functor.map_comp]
  exact (Pro.CoskWeq.of_isIso _).comp (hα.comp (Pro.CoskWeq.of_isIso _))

end Final

end FatSimplicial

end StableAdams.EtaleHomotopyType
