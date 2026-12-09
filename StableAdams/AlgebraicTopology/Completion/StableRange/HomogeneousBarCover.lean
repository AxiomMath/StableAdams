module

public import StableAdams.AlgebraicTopology.Completion.StableRange.HomogeneousBar
public import StableAdams.Algebra.Homology.ModuleCat.HomologyClass
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPiece
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.LongExactSequence
import StableAdams.AlgebraicTopology.Completion.StableRange.MinimalKernel
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Killing a first homology class: the cover `G ⟶ BarR R`

The Moore complex of `BarR R` is `R` in degree one and zero elsewhere
(`subsingleton_moore_barR_zero`, `subsingleton_moore_barR_succ_succ`, `eq_smul_w0`). A simplicial
module is determined by its Moore complex up to isomorphism, and maps by chain maps (Dold–Kan:
`dkLift`, `map_dkLift`); degreewise surjectivity is detected on Moore complexes
(`surjective_of_moore`).

For a connected simplicial module `G` over a field with `H₁(N G) ≠ 0`, a functional on `N₁ G`
vanishing on boundaries and nonzero on a cycle gives a degreewise surjection `f : G ⟶ BarR R`
(`exists_barR_cover`) whose kernel `K` is connected, has `H_j(N K) ≅ H_j(N G)` for `j ≥ 2`, and has
smaller first homology (`cover_kernel_finrank_lt`).
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

/-! ### Linearity of homology classes -/

section Cls

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c) (j : ι)

lemma cls_smul_cycle (r : R) (x : K.X j) (hx : (K.d j (c.next j)).hom x = 0)
    (hrx : (K.d j (c.next j)).hom (r • x) = 0) : cls K j (r • x) hrx = r • cls K j x hx := by
  rw [cls_eq_homologyπ, cls_eq_homologyπ]
  refine Eq.trans ?_ (map_smul (K.homologyπ j).hom r _)
  congr 1
  refine Eq.trans ?_ (map_smul ((K.sc j).moduleCatCyclesIso.inv.hom) r _)
  rfl

lemma cls_zero_eq (h : (K.d j (c.next j)).hom 0 = 0) : cls K j 0 h = 0 := by
  rw [cls_eq_homologyπ]
  refine Eq.trans ?_ (map_zero (K.homologyπ j).hom)
  congr 1
  refine Eq.trans ?_ (map_zero ((K.sc j).moduleCatCyclesIso.inv.hom))
  rfl

end Cls

/-! ### Dold–Kan lifts -/

section DK

variable {R : Type u} [CommRing R] {G H : SimplicialObject (ModuleCat.{u} R)}

/-- The simplicial map inducing a given chain map of Moore complexes. -/
def dkLift (g : moore G ⟶ moore H) : G ⟶ H :=
  (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).fullyFaithfulFunctor.preimage g

lemma map_dkLift (g : moore G ⟶ moore H) :
    (normalizedMooreComplex (ModuleCat.{u} R)).map (dkLift g) = g :=
  (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).fullyFaithfulFunctor.map_preimage g

/-- **Degreewise surjectivity is detected on Moore complexes.** -/
theorem surjective_of_moore (f : G ⟶ H)
    (hf : ∀ k, Function.Surjective (((normalizedMooreComplex (ModuleCat.{u} R)).map f).f k).hom)
    (n : SimplexCategoryᵒᵖ) : Function.Surjective (f.app n).hom := by
  have h : Epi ((normalizedMooreComplex (ModuleCat.{u} R)).map f) :=
    HomologicalComplex.epi_of_epi_f _ fun k => (ModuleCat.epi_iff_surjective _).2 (hf k)
  have h' : Epi ((CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).functor.map f) :=
    h
  have : Epi f :=
    (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).functor.epi_of_epi_map h'
  exact (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app f).1 this n)

end DK

/-! ### The Moore complex of `BarR R` -/

section BarMoore

variable {R : Type u} [Field R]

instance subsingleton_barR_zero : Subsingleton ((BarR R) _⦋0⦌) := ⟨fun a b => by
  obtain ⟨x, rfl⟩ := barMk_surjective a
  obtain ⟨y, rfl⟩ := barMk_surjective b
  rw [(barMk_eq_zero x).2 ⟨x 0, fun i => by rw [Subsingleton.elim i 0]⟩,
    (barMk_eq_zero y).2 ⟨y 0, fun i => by rw [Subsingleton.elim i 0]⟩]⟩

lemma barR_eq_zero_of_faces (k : ℕ) (y : (BarR R) _⦋k + 2⦌)
    (h : ∀ i : Fin (k + 2), ((BarR R).δ i.succ).hom y = 0) : y = 0 := by
  obtain ⟨x, rfl⟩ := barMk_surjective y
  have h1 := h (Fin.last (k + 1))
  have h0 := h 0
  rw [barR_δ, barMk_eq_zero] at h1 h0
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h0
  have e1 : ∀ j : Fin (k + 2), (Fin.last (k + 1)).succ.succAbove j = j.castSucc := fun j => by
    rw [Fin.succ_last, Fin.succAbove_last]
  have e2 : (0 : Fin (k + 2)).succ.succAbove 0 = 0 :=
    Fin.succAbove_of_castSucc_lt _ _ (by simp)
  have e3 : (0 : Fin (k + 2)).succ.succAbove (Fin.last (k + 1)) = Fin.last (k + 2) := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]), Fin.succ_last]
  have hab : b = a := by
    have hb0 := hb 0
    have ha0 := ha 0
    simp only [Function.comp_apply, e2, e1, Fin.castSucc_zero] at hb0 ha0
    rw [← hb0, ha0]
  refine (barMk_eq_zero x).2 ⟨a, fun i => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    have := hb (Fin.last (k + 1))
    simp only [Function.comp_apply, e3] at this
    rw [this, hab]
  | cast j =>
    have := ha j
    simp only [Function.comp_apply, e1] at this
    exact this

instance subsingleton_moore_barR_zero : Subsingleton ((moore (BarR R)).X 0) :=
  moore_X_subsingleton 0 inferInstance

lemma subsingleton_moore_barR_succ_succ (k : ℕ) : Subsingleton ((moore (BarR R)).X (k + 2)) :=
  ⟨fun a b => mooreIncl_injective _ _ (by
    rw [barR_eq_zero_of_faces k _ (mooreIncl_face (BarR R) (k + 1) a),
      barR_eq_zero_of_faces k _ (mooreIncl_face (BarR R) (k + 1) b)])⟩

lemma subsingleton_moore_barR_homology_zero : Subsingleton ((moore (BarR R)).homology 0) :=
  homology_subsingleton_of_X 0 inferInstance

lemma subsingleton_moore_barR_homology (k : ℕ) :
    Subsingleton ((moore (BarR R)).homology (k + 2)) :=
  homology_subsingleton_of_X (k + 2) (subsingleton_moore_barR_succ_succ k)

lemma barMk_one (x : Fin 2 → R) : barMk x = (x 1 - x 0) • barMk ![0, 1] := by
  have h : barMk x - (x 1 - x 0) • barMk ![0, 1] = barMk (x - (x 1 - x 0) • ![0, 1]) := rfl
  rw [← sub_eq_zero, h, barMk_eq_zero]
  refine ⟨x 0, fun i => ?_⟩
  fin_cases i <;> simp

/-- The generator of `N₁(BarR R)`. -/
def w0 : (moore (BarR R)).X 1 :=
  Classical.choose (exists_incl (BarR R) 0 (barMk ![0, 1]) fun _ => Subsingleton.elim _ _)

lemma mooreIncl_w0 : mooreIncl (BarR R) 1 w0 = barMk ![0, 1] :=
  Classical.choose_spec (exists_incl (BarR R) 0 (barMk ![0, 1]) fun _ => Subsingleton.elim _ _)

lemma w0_ne_zero : (w0 : (moore (BarR R)).X 1) ≠ 0 := by
  intro h
  have := mooreIncl_w0 (R := R)
  rw [h, map_zero, eq_comm, barMk_eq_zero] at this
  obtain ⟨a, ha⟩ := this
  have h0 := ha 0
  have h1 := ha 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact one_ne_zero (h1.trans h0.symm)

lemma eq_smul_w0 (w : (moore (BarR R)).X 1) : ∃ c : R, w = c • w0 := by
  obtain ⟨x, hx⟩ := barMk_surjective (mooreIncl (BarR R) 1 w)
  refine ⟨x 1 - x 0, mooreIncl_injective _ 1 ?_⟩
  rw [map_smul, mooreIncl_w0, ← hx, barMk_one]

lemma barR_d_one (w : (moore (BarR R)).X 1) :
    ((moore (BarR R)).d 1 ((ComplexShape.down ℕ).next 1)).hom w = 0 := by
  rw [d_next_eq_zero_iff _ 1 (k := 0) (by simp)]
  exact Subsingleton.elim _ _

lemma barR_cls_eq_zero_iff (w : (moore (BarR R)).X 1) :
    cls (moore (BarR R)) 1 w (barR_d_one w) = 0 ↔ w = 0 := by
  have h0 : cls (moore (BarR R)) 1 0 (barR_d_one 0) = 0 := cls_zero_eq _ _ _
  rw [← h0, cls_eq_cls_iff (moore (BarR R)) 1 (i := 2) (by simp)]
  constructor
  · rintro ⟨b, hb⟩
    have : b = 0 := (subsingleton_moore_barR_succ_succ 0).elim _ _
    rw [this, map_zero, eq_comm, sub_zero] at hb
    exact hb
  · rintro rfl
    exact ⟨0, by rw [map_zero, sub_zero]⟩

end BarMoore

/-! ### The chain map of a functional -/

section Functional

variable {R : Type u} [Field R] {G : SimplicialObject (ModuleCat.{u} R)}
  (l : (moore G).X 1 →ₗ[R] R) (hl : ∀ b, l (((moore G).d 2 1).hom b) = 0)

/-- The components: `l(-) • w0` in degree one, zero elsewhere. -/
def gComp (n : ℕ) : (moore G).X n ⟶ (moore (BarR R)).X n :=
  match n with
  | 0 => 0
  | 1 => ModuleCat.ofHom (l.smulRight w0)
  | _ + 2 => 0

include hl in
lemma gComp_comm (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    gComp l i ≫ (moore (BarR R)).d i j = (moore G).d i j ≫ gComp l j := by
  obtain rfl : i = j + 1 := hij.symm
  rcases j with _ | _ | j
  · exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change ((moore (BarR R)).d 2 1).hom (((0 : (moore G).X 2 ⟶ (moore (BarR R)).X 2)).hom x) =
      l (((moore G).d 2 1).hom x) • w0
    rw [hl, zero_smul, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  · have := subsingleton_moore_barR_succ_succ (R := R) j
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)

/-- **The chain map `N G ⟶ N(BarR R)` of a functional vanishing on boundaries.** -/
def funcChainMap : moore G ⟶ moore (BarR R) where
  f := gComp l
  comm' := gComp_comm l hl

lemma funcChainMap_one (x : (moore G).X 1) : ((funcChainMap l hl).f 1).hom x = l x • w0 := rfl

lemma funcChainMap_surjective (z : (moore G).X 1) (hz : l z = 1) (k : ℕ) :
    Function.Surjective ((funcChainMap l hl).f k).hom := by
  rcases k with _ | _ | k
  · exact fun y => ⟨0, Subsingleton.elim _ _⟩
  · intro y
    obtain ⟨c, rfl⟩ := eq_smul_w0 y
    exact ⟨c • z, by rw [funcChainMap_one, map_smul, hz, smul_eq_mul, mul_one]⟩
  · have := subsingleton_moore_barR_succ_succ (R := R) k
    exact fun y => ⟨0, Subsingleton.elim _ _⟩

end Functional

/-! ### The cover -/

section Cover

variable {R : Type u} [Field R] {G : SimplicialObject (ModuleCat.{u} R)}

/-- **The cover.** If `H₁(N G) ≠ 0`, some degreewise surjection `f : G ⟶ BarR R` is surjective on
`H₁` of Moore complexes. -/
theorem exists_barR_cover (hG1 : ¬ Subsingleton ((moore G).homology 1)) :
    ∃ f : G ⟶ BarR R, (∀ n, Function.Surjective (f.app n).hom) ∧
      Function.Surjective
        (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{u} R)).map f) 1).hom := by
  obtain ⟨h, hh⟩ : ∃ h : (moore G).homology 1, h ≠ 0 := by
    by_contra! hc
    exact hG1 ⟨fun a b => by rw [hc a, hc b]⟩
  obtain ⟨z, hz, rfl⟩ := cls_surjective _ 1 h
  have hzB : z ∉ LinearMap.range ((moore G).d 2 1).hom := by
    rintro ⟨b, hb⟩
    apply hh
    rw [← cls_zero_eq (moore G) 1 (map_zero _)]
    exact (cls_eq_cls_iff (moore G) 1 (i := 2) (by simp) z 0 hz _).2 ⟨b, by rw [hb, sub_zero]⟩
  obtain ⟨φ, hφz, hφB⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzB inferInstance
  let l : (moore G).X 1 →ₗ[R] R := (φ z)⁻¹ • φ
  have hl : ∀ b, l (((moore G).d 2 1).hom b) = 0 := fun b => by
    have : φ (((moore G).d 2 1).hom b) = 0 := by
      have hm : φ (((moore G).d 2 1).hom b) ∈ (LinearMap.range ((moore G).d 2 1).hom).map φ :=
        ⟨_, ⟨b, rfl⟩, rfl⟩
      rw [hφB] at hm
      exact (Submodule.mem_bot R).1 hm
    simp [l, this]
  have hlz : l z = 1 := by simp [l, inv_mul_cancel₀ hφz]
  refine ⟨dkLift (funcChainMap l hl), fun n => surjective_of_moore _ (by
    rw [map_dkLift]; exact funcChainMap_surjective l hl z hlz) n, ?_⟩
  rw [map_dkLift]
  intro y
  obtain ⟨w, hw, rfl⟩ := cls_surjective _ 1 y
  obtain ⟨c, rfl⟩ := eq_smul_w0 w
  refine ⟨c • cls (moore G) 1 z hz, ?_⟩
  have e : c • ((funcChainMap l hl).f 1).hom z = c • w0 := by rw [funcChainMap_one, hlz, one_smul]
  rw [map_smul, cls_naturality]
  exact (cls_smul_cycle _ _ c _ _ (barR_d_one _)).symm.trans (cls_congr _ _ e _ _)

lemma barR_homology_one_ne : ¬ Subsingleton ((moore (BarR R)).homology 1) := fun h =>
  w0_ne_zero (R := R) ((barR_cls_eq_zero_iff w0).1 (h.elim _ _))

variable {f : G ⟶ BarR R} (hf : ∀ n, Function.Surjective (f.app n).hom)
  (h1 : Function.Surjective
    (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{u} R)).map f) 1).hom)

include hf in
/-- Above degree one the kernel of the cover has the homology of `G`. -/
theorem cover_kernel_bijective (k : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} R)).map (kerι f)) (k + 2)).hom :=
  homologyMap_bijective_of_vanish (mooreSC_shortExact hf) (k + 2)
    (subsingleton_moore_barR_homology (k + 1)) (subsingleton_moore_barR_homology k)

include hf h1 in
/-- **The kernel of the cover is connected.** -/
theorem cover_kernel_connected (hG0 : Subsingleton ((moore G).homology 0)) :
    Subsingleton ((moore (kerObj f)).homology 0) := by
  have hS := mooreSC_shortExact hf
  have hδ : LinearMap.ker (hS.δ (0 + 1) 0 rfl).hom = ⊤ := by
    rw [ker_δ hS 0, LinearMap.range_eq_top]
    exact h1
  have hinj : Function.Injective (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} R)).map (kerι f)) 0).hom := by
    rw [← LinearMap.ker_eq_bot]
    change LinearMap.ker (HomologicalComplex.homologyMap (mooreSC f).f 0).hom = ⊥
    rw [ker_homologyMap_f hS 0, LinearMap.range_eq_bot, ← LinearMap.ker_eq_top, hδ]
  exact hinj.subsingleton

include hf in
lemma cover_kernel_one_injective :
    Function.Injective (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} R)).map (kerι f)) 1).hom := by
  have hS := mooreSC_shortExact hf
  have := subsingleton_moore_barR_homology (R := R) 0
  rw [← LinearMap.ker_eq_bot]
  change LinearMap.ker (HomologicalComplex.homologyMap (mooreSC f).f 1).hom = ⊥
  rw [ker_homologyMap_f hS 1, LinearMap.range_eq_bot]
  exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

include hf h1 in
/-- **The cover lowers the first homology.** -/
theorem cover_kernel_finrank_lt [FiniteDimensional R ((moore G).homology 1)] :
    FiniteDimensional R ((moore (kerObj f)).homology 1) ∧
      Module.finrank R ((moore (kerObj f)).homology 1) <
        Module.finrank R ((moore G).homology 1) := by
  have hS := mooreSC_shortExact hf
  have hi := cover_kernel_one_injective hf
  have hfin : FiniteDimensional R ((moore (kerObj f)).homology 1) :=
    Module.Finite.of_injective _ hi
  refine ⟨hfin, ?_⟩
  have hrange : LinearMap.range (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} R)).map (kerι f)) 1).hom =
      LinearMap.ker (HomologicalComplex.homologyMap
        ((normalizedMooreComplex (ModuleCat.{u} R)).map f) 1).hom :=
    (ker_homologyMap_g hS 1).symm
  have hne : LinearMap.ker (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} R)).map f) 1).hom ≠ ⊤ := by
    intro htop
    apply barR_homology_one_ne (R := R)
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := h1 a
    obtain ⟨b', rfl⟩ := h1 b
    have ha : a' ∈ LinearMap.ker (HomologicalComplex.homologyMap
        ((normalizedMooreComplex (ModuleCat.{u} R)).map f) 1).hom := htop ▸ Submodule.mem_top
    have hb : b' ∈ LinearMap.ker (HomologicalComplex.homologyMap
        ((normalizedMooreComplex (ModuleCat.{u} R)).map f) 1).hom := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at ha hb
    rw [ha, hb]
  rw [← LinearMap.finrank_range_of_inj hi, hrange]
  exact Submodule.finrank_lt hne

end Cover

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Base
