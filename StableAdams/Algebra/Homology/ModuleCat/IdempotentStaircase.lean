module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.BisimplicialDiagonal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Completion.StableRange.Kernel
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The idempotent staircase lemma for first-quadrant bicomplexes

For a first-quadrant bicomplex `B` of `R`-modules and an idempotent endomorphism `φ` of `B`:

* `homologyMap_eq_zero_of_boundary`, `boundary_of_homologyMap_eq_zero`: elementwise description of
  a chain map inducing zero on homology in one degree;
* **`homologyMap_totMap_eq_zero_of_stair`** (staircase): if `φ` vanishes on the columns `p < α`
  and every `φ`-fixed column cycle in a column degree `q < β` is a column boundary, then
  `totMap φ` induces zero on the homology of the total complex in degrees `n < α + β`.

The proof is a finite staircase: a `φ`-fixed total cycle is pushed, one column at a time and
staying `φ`-fixed (idempotency), into the columns `p < α`, where it vanishes.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen

open StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology

variable {R : Type u} [CommRing R]

/-! ### Zero on homology, elementwise -/

section Cycles

variable {K L : ChainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L)

lemma forall_d_of_next {n : ℕ} {x : K.X n}
    (hx : (K.d n ((ComplexShape.down ℕ).next n)).hom x = 0) : ∀ j, (K.d n j).hom x = 0 := by
  intro j
  by_cases hj : (ComplexShape.down ℕ).Rel n j
  · rw [(ComplexShape.down ℕ).next_eq' hj] at hx
    exact hx
  · rw [K.shape n j hj]; rfl

/-- A chain map sending every cycle of degree `n` to a boundary is zero on `H_n`. -/
lemma homologyMap_eq_zero_of_boundary (n : ℕ)
    (h : ∀ x : K.X n, (∀ j, (K.d n j).hom x = 0) →
      ∃ b : L.X (n + 1), (L.d (n + 1) n).hom b = (φ.f n).hom x) :
    HomologicalComplex.homologyMap φ n = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  obtain ⟨x, hx, rfl⟩ := cls_surjective K n a
  rw [cls_naturality]
  obtain ⟨b, hb⟩ := h x (forall_d_of_next hx)
  have hz : (L.d n ((ComplexShape.down ℕ).next n)).hom 0 = 0 := map_zero _
  rw [cls_congr L n (show (φ.f n).hom x = (φ.f n).hom x - 0 by rw [sub_zero]) _
    (by rw [sub_zero]; exact map_d_eq_zero n φ x hx)]
  have e := (cls_eq_cls_iff L n (i := n + 1) (by simp) ((φ.f n).hom x - 0) 0
    (by rw [sub_zero]; exact map_d_eq_zero n φ x hx) hz).2 ⟨b, by rw [hb, sub_zero, sub_zero]⟩
  rw [e]
  exact StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.cls_zero' L n hz

/-- Conversely, if `φ` is zero on `H_n`, it sends every cycle to a boundary. -/
lemma boundary_of_homologyMap_eq_zero {n : ℕ} (h : HomologicalComplex.homologyMap φ n = 0)
    (x : K.X n) (hx : ∀ j, (K.d n j).hom x = 0) :
    ∃ b : L.X (n + 1), (L.d (n + 1) n).hom b = (φ.f n).hom x := by
  have hx' : (K.d n ((ComplexShape.down ℕ).next n)).hom x = 0 := hx _
  have e := cls_naturality n φ x hx'
  rw [h] at e
  have hz : (L.d n ((ComplexShape.down ℕ).next n)).hom 0 = 0 := map_zero _
  have e2 : cls L n ((φ.f n).hom x) (map_d_eq_zero n φ x hx') = cls L n 0 hz := by
    rw [← e, StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.cls_zero' L n hz]
    rfl
  obtain ⟨b, hb⟩ := (cls_eq_cls_iff L n (i := n + 1) (by simp) _ 0 _ hz).1 e2
  exact ⟨b, by rw [hb, sub_zero]⟩

end Cycles

/-! ### The staircase -/

section Stair

variable {B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
  (φ : B ⟶ B)

lemma φ_idem_apply (hφ : φ ≫ φ = φ) (p q : ℕ) (x : (B.X p).X q) :
    ((φ.f p).f q).hom (((φ.f p).f q).hom x) = ((φ.f p).f q).hom x := by
  have := congrArg (fun ψ : B ⟶ B => ((ψ.f p).f q).hom x) hφ
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using this

theorem stair_core (hφ : φ ≫ φ = φ) (α β : ℕ)
    (h1 : ∀ p < α, ∀ q (x : (B.X p).X q), ((φ.f p).f q).hom x = 0)
    (h2 : ∀ p q, q < β → ∀ x : (B.X p).X q, (∀ j, ((B.X p).d q j).hom x = 0) →
      ((φ.f p).f q).hom x = x → ∃ y : (B.X p).X (q + 1), ((B.X p).d (q + 1) q).hom y = x)
    (n : ℕ) (hn : n < α + β) :
    ∀ (c : ℕ) (w : TotX B n), (∀ m (h : n = m + 1), totD B n m h w = 0) →
      totMapX φ n w = w → (∀ p : Anti n, c ≤ p.1.1 → w p = 0) →
      ∃ v : TotX B (n + 1), totD B (n + 1) n rfl v = w := by
  intro c
  induction c with
  | zero =>
    intro w _ _ hvan
    refine ⟨0, ?_⟩
    funext p
    rw [map_zero, hvan p (Nat.zero_le _)]
    rfl
  | succ c ih =>
    intro w hw hφw hvan
    rcases (show n < c ∨ c < α ∨ (α ≤ c ∧ c ≤ n) by omega) with hc | hc | ⟨hc1, hc2⟩
    · exact ih w hw hφw fun p hp => by have := p.2; omega
    · refine ⟨0, ?_⟩
      funext p
      rw [map_zero]
      rcases le_or_gt (c + 1) p.1.1 with h | h
      · rw [hvan p h]; rfl
      · have e := congrFun hφw p
        rw [totMapX_apply] at e
        rw [← e, h1 p.1.1 (by omega)]
        rfl
    · obtain ⟨k, hk⟩ : ∃ k, c + k = n := ⟨n - c, by omega⟩
      have hkβ : k < β := by omega
      set u := w ⟨(c, k), hk⟩ with hu_def
      have hu : ∀ j, ((B.X c).d k j).hom u = 0 := by
        intro j
        by_cases hj : j + 1 = k
        · subst hj
          have h1' := congrFun (hw (c + j) (by omega)) ⟨(c, j), rfl⟩
          rw [totD_apply] at h1'
          have h0 : w ⟨(c + 1, j), by simp only; omega⟩ = 0 := hvan _ (by simp)
          simp only [h0, map_zero, zero_add, Pi.zero_apply] at h1'
          have h2' := congrArg (fun z => ((-1 : R) ^ c) • z) h1'
          simpa only [sgn_smul_smul, smul_zero] using h2'
        · rw [(B.X c).shape k j (fun h => hj h)]; rfl
      have hφu : ((φ.f c).f k).hom u = u := by
        have e := congrFun hφw ⟨(c, k), hk⟩
        rw [totMapX_apply] at e
        exact e
      obtain ⟨y, hy⟩ := h2 c k hkβ u hu hφu
      set y' := ((φ.f c).f (k + 1)).hom y with hy'_def
      have hy' : ((B.X c).d (k + 1) k).hom y' = u := by
        rw [hy'_def, ← φ_dv_apply, hy, hφu]
      have hφy' : ((φ.f c).f (k + 1)).hom y' = y' := φ_idem_apply φ hφ c (k + 1) y
      set v0 := totSingle B (n + 1) c (k + 1) (((-1 : R) ^ c) • y') with hv0
      have hφv0 : totMapX φ (n + 1) v0 = v0 := by
        funext p
        rw [totMapX_apply]
        by_cases hp : p.1.1 = c ∧ p.1.2 = k + 1
        · obtain ⟨⟨a, b⟩, hab⟩ := p
          simp only at hp
          obtain ⟨rfl, rfl⟩ := hp
          rw [hv0, totSingle_self, map_smul, hφy']
        · rw [hv0, totSingle_ne _ _ _ _ _ hp, map_zero]
      obtain ⟨v', hv'⟩ := ih (w - totD B (n + 1) n rfl v0)
        (fun m h => by rw [map_sub, hw m h, totD_totD, sub_zero])
        (by rw [map_sub, totMapX_totD, hφv0, hφw])
        (by
          rintro ⟨⟨a', b'⟩, hp'⟩ hp
          simp only at hp hp'
          rcases (show c + 1 ≤ a' ∨ a' = c by omega) with h | rfl
          · simp only [Pi.sub_apply, totD_apply, hv0]
            rw [hvan _ (by simpa using h), totSingle_ne_fst _ _ _ _ _ (by simp only; omega),
              totSingle_ne_fst _ _ _ _ _ (by simp only; omega)]
            simp
          · obtain rfl : b' = k := by omega
            simp only [Pi.sub_apply, totD_apply, hv0]
            rw [totSingle_ne_fst _ _ _ _ _ (by simp), totSingle_self, map_zero, zero_add,
              map_smul, sgn_smul_smul, hy']
            change u - u = 0
            exact sub_self u)
      refine ⟨v' + v0, ?_⟩
      rw [map_add, hv']
      abel

/-- **The staircase lemma.** Let `φ` be an idempotent endomorphism of a first-quadrant
bicomplex `B`, zero on the columns `p < α`, such that in every column every `φ`-fixed cycle of
degree `q < β` is a boundary. Then `totMap φ` is zero on the homology of `tot B` in every degree
`n < α + β`. -/
theorem homologyMap_totMap_eq_zero_of_stair (hφ : φ ≫ φ = φ) (α β : ℕ)
    (h1 : ∀ p < α, ∀ q (x : (B.X p).X q), ((φ.f p).f q).hom x = 0)
    (h2 : ∀ p q, q < β → ∀ x : (B.X p).X q, (∀ j, ((B.X p).d q j).hom x = 0) →
      ((φ.f p).f q).hom x = x → ∃ y : (B.X p).X (q + 1), ((B.X p).d (q + 1) q).hom y = x)
    (n : ℕ) (hn : n < α + β) : HomologicalComplex.homologyMap (totMap φ) n = 0 := by
  apply homologyMap_eq_zero_of_boundary
  intro x hx
  change TotX B n at x
  have hcyc : ∀ m (h : n = m + 1), totD B n m h (totMapX φ n x) = 0 := by
    intro m h
    rw [← totMapX_totD, ← tot_d_apply B n m h x, hx m]
    exact map_zero (totMapX φ m)
  have hidem : totMapX φ n (totMapX φ n x) = totMapX φ n x := by
    funext p
    simp only [totMapX_apply]
    exact φ_idem_apply φ hφ _ _ _
  obtain ⟨v, hv⟩ := stair_core φ hφ α β h1 h2 n hn (n + 1) (totMapX φ n x) hcyc hidem
    (fun p hp => by have := p.2; omega)
  exact ⟨v, by rw [tot_d_apply B (n + 1) n rfl v, hv]; rfl⟩

end Stair

end StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen
