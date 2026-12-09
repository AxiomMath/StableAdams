module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.GammaSpace
public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integer rank of the localization and the strict unit triangle

**Generic part.** For a continuous permutative category `P` and an additive, arrow-invariant, continuous
`ρ : Ob P → ℤ`, the singleton values `t ↦ ρ(a_{0,t})` of May objects give a morphism of Γ-spaces
`zRankΓ ρ : maySingGamma P ⟶ Γ(ℤ)`:

* **`rho_ob_sup`**: `ρ(a_{S ⊔ T}) = ρ(a_S) + ρ(a_T)` along the structure isomorphism `a_{S⊔T} → a_S ⊗ a_T`;
* **`rho_ob_insert`**: `ρ(a_S)` is the sum of the singleton values over `S`;
* **`zR_reindex`**: reindexing along a based map pushes the singleton values forward (fibrewise sums);
* `zR_arr`: arrows of the May category preserve singleton values; hence (generic `gRank` lemmas)
  `zRankΓ` is simplicial and natural for every finite pointed map.

**Application.** `sRho (m, n) = m − n` on `S⁻¹𝒰` gives **`sRank : sGamma ⟶ Γ(ℤ)`**, and
**`sRank_unit_triangle`**: `unitΓ ≫ sRank = rankHom ≫ natToInt`. So the strict unit carries the
positive rank `rankHom : KGeom ⟶ Γ(ℕ)` to the integer rank, at every arity.
-/

noncomputable section

open CategoryTheory Opposite Finset StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-! ### Additive invariants of May objects -/

section Generic

variable {P : PermCat.{0}} (ρ : P.Ob → ℤ) (harr : ∀ f : P.Mor, ρ (P.src f) = ρ (P.tgt f))
  (htens : ∀ a b, ρ (P.tensorOb a b) = ρ a + ρ b) (hunit : ρ P.unit = 0)
  {A : Type} [DecidableEq A] {a₀ : A}

include harr htens in
theorem rho_ob_sup (a : MayObj P A a₀) (S T : RigidSubset A a₀) (h : Disj S T) :
    ρ (a.ob (S ⊔ T)) = ρ (a.ob S) + ρ (a.ob T) := by
  have h1 := ((a.cmp S T h : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq
  have h2 := ((a.cmp S T h : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq
  rw [← h1, harr, h2]
  exact htens _ _

/-- The singleton values of a May object, extended by `0` at the basepoint. -/
def sgl (a : MayObj P A a₀) (t : A) : ℤ := if h : t = a₀ then 0 else ρ (a.ob (single ⟨t, h⟩))

include harr htens hunit in
theorem rho_ob_insert (a : MayObj P A a₀) :
    ∀ (F : Finset A) (hF : a₀ ∉ F), ρ (a.ob ⟨insert a₀ F, Finset.mem_insert_self _ _⟩) = ∑ t ∈ F, sgl ρ a t := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    have e : (⟨insert a₀ ∅, Finset.mem_insert_self _ _⟩ : RigidSubset A a₀) = ⊥ := RigidSubset.ext (by simp)
    rw [e, a.ob_bot, hunit, Finset.sum_empty]
  | insert x F hx ih =>
    intro hF
    have hx0 : x ≠ a₀ := fun e => hF (e ▸ Finset.mem_insert_self _ _)
    have hF0 : a₀ ∉ F := fun h => hF (Finset.mem_insert_of_mem h)
    have e : (⟨insert a₀ (insert x F), Finset.mem_insert_self _ _⟩ : RigidSubset A a₀) =
        single ⟨x, hx0⟩ ⊔ ⟨insert a₀ F, Finset.mem_insert_self _ _⟩ := by
      apply RigidSubset.ext
      ext y
      simp only [single, sup_carrier, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    have hd : Disj (single ⟨x, hx0⟩) (⟨insert a₀ F, Finset.mem_insert_self _ _⟩ : RigidSubset A a₀) := by
      rw [disj_iff]
      intro y hy1 hy2
      simp only [single, Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      rcases hy1 with h | h
      · exact h
      · subst h; rcases hy2 with h' | h'
        · exact h'
        · exact absurd h' hx
    rw [e, rho_ob_sup ρ harr htens a _ _ hd, ih hF0, Finset.sum_insert hx]
    congr 1
    simp only [sgl, dite_eq_right hx0]

end Generic

/-! ### Reindexing -/

section Reindex

variable {P : PermCat.{0}} (ρ : P.Ob → ℤ) (harr : ∀ f : P.Mor, ρ (P.src f) = ρ (P.tgt f))
  (htens : ∀ a b, ρ (P.tensorOb a b) = ρ a + ρ b) (hunit : ρ P.unit = 0)

include harr htens hunit in
/-- **Reindexed singleton values are fibrewise sums.** -/
theorem sgl_reindex {m n : ℕ} (d : Fin (m + 1) → Fin (n + 1)) (hd : d 0 = 0)
    (a : MayObj P (Fin (m + 1)) 0) (s : {s : Fin (n + 1) // s ≠ 0}) :
    ρ ((MayObj.reindexObj d 0 a).ob (single s)) = ∑ t ∈ univ.filter (fun t => d t = s.1), sgl ρ a t := by
  have h0 : (0 : Fin (m + 1)) ∉ univ.filter (fun t => d t = s.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd]
    exact fun h => s.2 h.symm
  have e : pullback (a₀ := (0 : Fin (m + 1))) d 0 (single s) =
      ⟨insert 0 (univ.filter fun t => d t = s.1), Finset.mem_insert_self _ _⟩ := by
    apply RigidSubset.ext
    simp only [pullback]
    congr 1
    refine Finset.filter_congr fun t _ => ?_
    simp only [single, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · intro h; exact ⟨Or.inr h, h ▸ s.2⟩
  change ρ (a.ob (pullback d 0 (single s))) = _
  rw [e]
  exact rho_ob_insert ρ harr htens hunit a _ h0

end Reindex

/-! ### The integer rank Γ-map of a May Γ-space -/

section Gamma

variable {P : ContPermCat.{0}} (ρ : P.Ob → ℤ) (hρ : Continuous ρ)
  (harr : ∀ f : P.Mor, ρ (P.src f) = ρ (P.tgt f))
  (htens : ∀ a b, ρ (P.tensorOb a b) = ρ a + ρ b) (hunit : ρ P.unit = 0)

/-- The singleton values of a May object at `𝐧`. -/
def zR (n : ℕ) (a : (mayAt P (FinPt.of n)).toContArrowCat.Ob) : {t : Fin (n + 1) // t ≠ 0} → ℤ :=
  fun t => ρ ((show MayObj P.toPermCat (Fin (n + 1)) 0 from a).ob (single t))

include hρ in
theorem continuous_zR (n : ℕ) : Continuous (zR ρ n) :=
  continuous_pi fun t => hρ.comp (continuous_ob (P := P) (single t))

include harr in
theorem zR_arr (n : ℕ) (f : (mayAt P (FinPt.of n)).toContArrowCat.Mor) :
    zR ρ n ((mayAt P (FinPt.of n)).toContArrowCat.src f) = zR ρ n ((mayAt P (FinPt.of n)).toContArrowCat.tgt f) := by
  funext t
  change ρ ((show MayArr P.toPermCat (Fin (n + 1)) 0 from f).src.ob (single t)) =
    ρ ((show MayArr P.toPermCat (Fin (n + 1)) 0 from f).tgt.ob (single t))
  rw [← MayArr.src_cv, ← MayArr.tgt_cv]
  exact harr _

/-- The integer grade vector of singleton values. -/
def zGrade {n : ℕ} (r : {t : Fin (n + 1) // t ≠ 0} → ℤ) : MonoidGamma.Vec ℤ (FinPt.of n) :=
  ⟨fun t => if h : t = 0 then 0 else r ⟨t, h⟩, by simp⟩

theorem zGrade_zR_apply (n : ℕ) (a : (mayAt P (FinPt.of n)).toContArrowCat.Ob) (t : Fin (n + 1)) :
    (zGrade (zR ρ n a)).1 t = sgl ρ (show MayObj P.toPermCat (Fin (n + 1)) 0 from a) t := rfl

include harr htens hunit in
theorem zR_reindex {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (a : (mayAt P (FinPt.of m)).toContArrowCat.Ob) :
    zGrade (zR ρ n ((arrowOf ((mayGammaOnGammaSkeleton P).map d)).obMap a)) =
      MonoidGamma.push d (zGrade (zR ρ m a)) := by
  apply Subtype.ext
  funext s
  by_cases hs : s = 0
  · simp [zGrade, MonoidGamma.push, hs]
  · rw [MonoidGamma.push_apply_ne _ _ hs]
    simp only [zGrade, dite_eq_right hs]
    exact sgl_reindex ρ harr htens hunit d.toFun (FinPt.Hom.map_zero d) _ ⟨s, hs⟩

/-- The integer rank of a simplex. -/
def zRankVec (n : ℕ) {K : SimplexCategoryᵒᵖ} (σ : ((maySingGamma P).obj.obj (FinPt.of n)).obj K) :
    MonoidGamma.Vec ℤ (FinPt.of n) :=
  zGrade (gRank (C := (mayAt P (FinPt.of n)).toContArrowCat) (zR ρ n) σ)

include hρ harr in
theorem zRankVec_map (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L)
    (σ : ((maySingGamma P).obj.obj (FinPt.of n)).obj K) :
    zRankVec ρ n ((((maySingGamma P).obj.obj (FinPt.of n)).map θ).toFun σ) = zRankVec ρ n σ :=
  congrArg zGrade (gRank_map (C := (mayAt P (FinPt.of n)).toContArrowCat) (continuous_zR ρ hρ n) (zR_arr ρ harr n) θ σ)

include hρ harr htens hunit in
theorem zRankVec_act {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ)
    (σ : ((maySingGamma P).obj.obj (FinPt.of m)).obj K) :
    zRankVec ρ n ((maySingGamma P).act d K σ) = MonoidGamma.push d (zRankVec ρ m σ) := by
  change zGrade (gRank (zR ρ n) ((arrowOf ((mayGammaOnGammaSkeleton P).map d)).singNerveMap.app K σ)) = _
  refine (congrArg zGrade (gRank_singNerveMap (C := (mayAt P (FinPt.of m)).toContArrowCat)
    (continuous_zR ρ hρ m) (zR_arr ρ harr m) _
    (zR ρ n) (fun r s => (MonoidGamma.push d (zGrade r)).1 s.1)
    (fun a => by
      funext s
      rw [← zR_reindex ρ harr htens hunit d a]
      simp only [zGrade, dite_eq_right s.2]) σ)).trans ?_
  apply Subtype.ext
  funext s
  by_cases hs : s = 0
  · simp only [zGrade, dite_eq_left hs]
    rw [hs]; exact ((MonoidGamma.push d (zRankVec ρ m σ)).2).symm
  · simp only [zGrade, dite_eq_right hs]
    rfl

include hρ harr htens hunit in
theorem zRankVec_point (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    zRankVec ρ n (((maySingGamma P).obj.obj (FinPt.of n)).obj K).point =
      (MonoidGamma.ptVec ℤ (FinPt.of n)).point := by
  rw [← (maySingGamma P).act_point (FinPt.fromZero (FinPt.of n)) K, zRankVec_act ρ hρ harr htens hunit]
  have h0 : zRankVec ρ 0 (((maySingGamma P).obj.obj (FinPt.of 0)).obj K).point =
      (MonoidGamma.ptVec ℤ (FinPt.of 0)).point :=
    Subtype.ext (funext fun t => by
      rw [Subsingleton.elim t 0]
      exact ((zRankVec ρ 0 _).2).trans ((MonoidGamma.ptVec ℤ (FinPt.of 0)).point.2).symm)
  rw [h0]
  exact ((MonoidGamma.pointedFunctor ℤ).map (FinPt.fromZero (FinPt.of n))).map_point

/-- **The integer rank of a May Γ-space** along an additive, arrow-invariant `ρ`. -/
def zRankΓ : maySingGamma P ⟶ MonoidGamma.gammaSpace ℤ where
  hom :=
    { app Y :=
        { app K := ⟨zRankVec ρ Y.n, zRankVec_point ρ hρ harr htens hunit Y.n K⟩
          naturality K L θ := Pointed.Hom.ext (funext fun σ => zRankVec_map ρ hρ harr Y.n θ σ) }
      naturality Y Z d := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ =>
        zRankVec_act ρ hρ harr htens hunit d K σ)) }

end Gamma

/-! ### The rank of `S⁻¹𝒰` and the unit triangle -/

/-- `(m, n) ↦ m − n`. -/
def sRho (a : ℕ × ℕ) : ℤ := (a.1 : ℤ) - a.2

theorem sRho_arr (f : SMor) : sRho (f.m, f.n) = sRho (f.M, f.N) := by
  have := f.hrank
  simp only [sRho]
  omega

/-- **The integer rank of the localization** `sGamma ⟶ Γ(ℤ)`. -/
def sRank : sGamma ⟶ MonoidGamma.gammaSpace ℤ :=
  zRankΓ (P := sContPermCat) sRho (continuous_of_discreteTopology : Continuous (sRho : ℕ × ℕ → ℤ))
    (fun f => sRho_arr f)
    (fun a b => by
      change ((a.1 + b.1 : ℕ) : ℤ) - ((a.2 + b.2 : ℕ) : ℤ) = ((a.1 : ℤ) - a.2) + ((b.1 : ℤ) - b.2)
      push_cast; ring) (by simp [sRho]; rfl)

/-- **The unit triangle**: the strict unit followed by the integer rank is the positive rank followed by
`ℕ → ℤ`. -/
theorem sRank_unit_triangle : unitΓ ≫ sRank = rankHom ≫ natToInt := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => ?_)))
  change zGrade (gRank (zR sRho Y.n) ((arrowOf (mayMapAt unitF Y)).singNerveMap.app K σ)) =
    vecMap (Nat.castAddMonoidHom ℤ) Y (objGrade (gRank (uTPC.rank Y.n) σ))
  refine (congrArg zGrade (gRank_singNerveMap (C := (mayAt uContPermCat (FinPt.of Y.n)).toContArrowCat)
    (GradedTPC.continuous_rank (P := uTPC) (n := Y.n)) (rank_arr uTPC Y.n) (arrowOf (mayMapAt unitF Y))
    (zR sRho Y.n) (fun r s => ((r s : ℕ) : ℤ)) (fun a => by
      funext s
      show ((_ : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = _
      rw [Nat.cast_zero, sub_zero]
      rfl) σ)).trans ?_
  apply Subtype.ext
  funext t
  by_cases ht : t = 0
  · simp [zGrade, vecMap, objGrade, extGrade, ht]
  · simp [zGrade, vecMap, objGrade, extGrade, ht]
    rfl

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
