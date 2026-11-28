module

public import StableAdams.Topology.Category.CGWH.Smash.Iterated.Permutation
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization identifies positive smash powers

The realization–smash comparison identifies positive
finite smash powers before and after realization.

* `spow X n = X^{∧(n+1)}`: the left-iterated degreewise smash power of a pointed simplicial set;
  `sflat` is the degreewise class of a tuple, with fibers exactly the fat-wedge collapse
  (`sflat_eq_iff`).
* `combP X n`: the left-iterated *topological* smash power `|X| ∧ ⋯ ∧ |X|` (the comb tree of
  `StableAdams.GammaSpaceHomotopyTheory.TopSmash`).
* `powHomeo X n : |X^{∧(n+1)}| ≃ₜ |X|^{∧(n+1)}`: the iterate of `realizationSmashHomeo`; it is
  pointed, sends the realized class of a tuple to the iterated class of its coordinates
  (`powHomeo_q`, the iterated quotient of the finite-product comparison).
-/

open CategoryTheory Opposite MonoidalCategory Topology

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower

open StableAdams.GammaSpaceHomotopyTheory.PtSSet RealizationPiZero ProdSimplex StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm

/-! ### Simplicial smash powers -/

variable (X : PtSSet.{u})

/-- **The positive smash powers** `spow X n = (⋯(X ∧ X) ∧ ⋯) ∧ X` (`n + 1` factors). -/
def spow : ℕ → PtSSet.{u}
  | 0 => X
  | n + 1 => smash (spow n) X

/-- The fat wedge in degree `K`: some coordinate is the basepoint. -/
def SFat {n : ℕ} {K : SimplexCategoryᵒᵖ} (p : Fin (n + 1) → X.obj K) : Prop :=
  ∃ i, p i = (X.obj K).point

/-- The degreewise class `[x₀, …, xₙ]` of a tuple. -/
def sflat : (n : ℕ) → (K : SimplexCategoryᵒᵖ) → (Fin (n + 1) → X.obj K) → (spow X n).obj K
  | 0, _, p => p 0
  | n + 1, K, p => PointedSmash.mk (X := (spow X n).obj K) (Y := X.obj K)
      (sflat n K (Fin.init p)) (p (Fin.last (n + 1)))

variable {X}

lemma sflat_succ (n : ℕ) (K : SimplexCategoryᵒᵖ) (p : Fin (n + 2) → X.obj K) :
    sflat X (n + 1) K p = PointedSmash.mk (X := (spow X n).obj K) (Y := X.obj K)
      (sflat X n K (Fin.init p)) (p (Fin.last (n + 1))) := rfl

lemma sfat_succ {n : ℕ} {K : SimplexCategoryᵒᵖ} (p : Fin (n + 2) → X.obj K) :
    SFat X p ↔ SFat X (Fin.init p) ∨ p (Fin.last (n + 1)) = (X.obj K).point := by
  constructor
  · rintro ⟨i, h⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr h
    | cast i => exact Or.inl ⟨i, h⟩
  · rintro (⟨i, h⟩ | h)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

lemma tup_succ_ext {n : ℕ} {K : SimplexCategoryᵒᵖ} {p q : Fin (n + 2) → X.obj K} :
    p = q ↔ Fin.init p = Fin.init q ∧ p (Fin.last (n + 1)) = q (Fin.last (n + 1)) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext i
    induction i using Fin.lastCases with
    | last => exact h2
    | cast i => exact congrFun h1 i

lemma pointedSmash_mk_eq_iff {A B : Pointed.{u}} (a a' : A) (b b' : B) :
    PointedSmash.mk a b = PointedSmash.mk a' b' ↔
      (a = a' ∧ b = b') ∨ ((a = A.point ∨ b = B.point) ∧ (a' = A.point ∨ b' = B.point)) := by
  have := quot_mk_eq_iff (fun p : A × B => p.1 = A.point ∨ p.2 = B.point) (a, b) (a', b')
  rw [Prod.mk.injEq] at this
  exact this

lemma pointedSmash_mk_eq_point_iff {A B : Pointed.{u}} (a : A) (b : B) :
    PointedSmash.mk a b = (PointedSmash.obj A B).point ↔ (a = A.point ∨ b = B.point) := by
  change PointedSmash.mk a b = PointedSmash.mk A.point B.point ↔ _
  rw [pointedSmash_mk_eq_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨h, _⟩)
    · exact Or.inl rfl
    · exact h
  · intro h; exact Or.inr ⟨h, Or.inl rfl⟩

/-- The basepoint is the class of the fat wedge. -/
theorem sflat_eq_point_iff : ∀ (n : ℕ) (K : SimplexCategoryᵒᵖ) (p : Fin (n + 1) → X.obj K),
    sflat X n K p = ((spow X n).obj K).point ↔ SFat X p
  | 0, K, p => by
    constructor
    · intro h; exact ⟨0, h⟩
    · rintro ⟨i, h⟩
      rwa [Subsingleton.elim i 0] at h
  | n + 1, K, p => by
    rw [sflat_succ, sfat_succ]
    change PointedSmash.mk _ _ = (PointedSmash.obj ((spow X n).obj K) (X.obj K)).point ↔ _
    rw [pointedSmash_mk_eq_point_iff, sflat_eq_point_iff n K]

/-- **The fibers of `sflat` are the classes of the fat-wedge collapse.** -/
theorem sflat_eq_iff : ∀ (n : ℕ) (K : SimplexCategoryᵒᵖ) (p q : Fin (n + 1) → X.obj K),
    sflat X n K p = sflat X n K q ↔ p = q ∨ (SFat X p ∧ SFat X q)
  | 0, K, p, q => by
    have hp : ∀ r : Fin 1 → X.obj K, SFat X r ↔ r 0 = (X.obj K).point := fun r =>
      ⟨fun ⟨i, h⟩ => by rwa [Subsingleton.elim i 0] at h, fun h => ⟨0, h⟩⟩
    have hpq : p = q ↔ p 0 = q 0 :=
      ⟨fun h => h ▸ rfl, fun h => funext fun i => by rwa [Subsingleton.elim i 0]⟩
    change p 0 = q 0 ↔ _
    rw [hp, hp, hpq]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · exact h1.trans h2.symm
  | n + 1, K, p, q => by
    refine (pointedSmash_mk_eq_iff (A := (spow X n).obj K) (B := X.obj K) _ _ _ _).trans ?_
    rw [sflat_eq_iff n K, sflat_eq_point_iff n K,
      sflat_eq_point_iff n K, sfat_succ, sfat_succ, tup_succ_ext]
    tauto

theorem sflat_surjective : ∀ (n : ℕ) (K : SimplexCategoryᵒᵖ),
    Function.Surjective (sflat X n K)
  | 0, K => fun x => ⟨fun _ => x, rfl⟩
  | n + 1, K => fun x => by
    obtain ⟨a, b, rfl⟩ := PointedSmash.mk_surjective (X := (spow X n).obj K) (Y := X.obj K) x
    obtain ⟨p, rfl⟩ := sflat_surjective n K a
    exact ⟨Fin.snoc p b, by rw [sflat_succ, Fin.init_snoc, Fin.snoc_last]⟩

/-- `sflat` is natural. -/
theorem sflat_map : ∀ (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (p : Fin (n + 1) → X.obj K),
    ((spow X n).map θ).toFun (sflat X n K p) = sflat X n L (fun i => (X.map θ).toFun (p i))
  | 0, _, _, _, _ => rfl
  | n + 1, K, L, θ, p => by
    change PointedSmash.mk (((spow X n).map θ).toFun (sflat X n K (Fin.init p)))
      ((X.map θ).toFun (p (Fin.last (n + 1)))) = _
    rw [sflat_map n θ]
    rfl

/-! ### The simplicial tuple maps -/

variable (X) in
/-- The quotient `Xⁿ⁺¹ ⟶ X^{∧(n+1)}` of simplicial sets. -/
def qmap (n : ℕ) : SSetPow (toSSet.obj X) (n + 1) ⟶ toSSet.obj (spow X n) where
  app K := TypeCat.ofHom (sflat X n K)
  naturality K L θ := by
    ext p
    exact (sflat_map n θ p).symm

variable (X) in
/-- The `i`-th projection `Xⁿ⁺¹ ⟶ X`. -/
def pr {n : ℕ} (i : Fin (n + 1)) : SSetPow (toSSet.obj X) (n + 1) ⟶ toSSet.obj X where
  app K := TypeCat.ofHom fun p => p i

variable (X) in
/-- Forgetting the last coordinate. -/
def initMap (n : ℕ) : SSetPow (toSSet.obj X) (n + 2) ⟶ SSetPow (toSSet.obj X) (n + 1) where
  app K := TypeCat.ofHom fun p => Fin.init p

lemma initMap_pr {n : ℕ} (i : Fin (n + 1)) : initMap X n ≫ pr X i = pr X i.castSucc := rfl

lemma qmap_zero : qmap X 0 = pr X 0 := rfl

lemma qmap_succ (n : ℕ) :
    qmap X (n + 1) = CartesianMonoidalCategory.lift (initMap X n ≫ qmap X n)
      (pr X (Fin.last (n + 1))) ≫ smashQuot (spow X n) X := rfl

/-! ### Topological smash powers -/

variable (X) in
/-- The realization `|X|`, pointed by its basepoint. -/
abbrev RP : PSpace.{u} := ⟨(SSet.toTop.obj (toSSet.obj X)), realBase X⟩

/-- The left comb parenthesization of `n + 1` copies of `P`. -/
def comb (P : PSpace.{u}) : ℕ → STree.{u}
  | 0 => .leaf P
  | n + 1 => .node (comb P n) (.leaf P)

/-- The leaf of the comb carrying the `i`-th coordinate. -/
def leafIdx (P : PSpace.{u}) : (n : ℕ) → (comb P n).Leaves → Fin (n + 1)
  | 0, _ => 0
  | n + 1, Sum.inl i => (leafIdx P n i).castSucc
  | n + 1, Sum.inr _ => Fin.last (n + 1)

lemma leafIdx_bijective (P : PSpace.{u}) : ∀ n, Function.Bijective (leafIdx P n)
  | 0 => ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _, fun i => ⟨PUnit.unit, by
      rw [Subsingleton.elim i 0]; rfl⟩⟩
  | n + 1 => by
    obtain ⟨hi, hs⟩ := leafIdx_bijective P n
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨⟩) (j | ⟨⟩) h
      · exact congrArg Sum.inl (hi (Fin.castSucc_injective _ h))
      · exact absurd h (Fin.castSucc_ne_last _)
      · exact absurd h.symm (Fin.castSucc_ne_last _)
      · rfl
    · intro k
      induction k using Fin.lastCases with
      | last => exact ⟨Sum.inr PUnit.unit, rfl⟩
      | cast k =>
        obtain ⟨i, rfl⟩ := hs k
        exact ⟨Sum.inl i, rfl⟩

/-- The leaves of the comb are `Fin (n + 1)`. -/
def leafEquiv (P : PSpace.{u}) (n : ℕ) : (comb P n).Leaves ≃ Fin (n + 1) :=
  Equiv.ofBijective _ (leafIdx_bijective P n)

lemma famEq (P : PSpace.{u}) : ∀ (n : ℕ) (j : (comb P n).Leaves), (comb P n).fam j = P
  | 0, _ => rfl
  | n + 1, Sum.inl i => famEq P n i
  | _ + 1, Sum.inr _ => rfl

variable (X) in
/-- **The topological smash power** `|X| ∧ ⋯ ∧ |X|` (`n + 1` factors, left-iterated). -/
abbrev combP (n : ℕ) : PSpace.{u} := (comb (RP X) n).eval

/-- A tuple of points of `P`, as a tuple at the leaves of the comb. -/
def ctup {P : PSpace.{u}} (n : ℕ) (v : Fin (n + 1) → P.X) : STree.Tup (comb P n) :=
  fun j => castPt (famEq P n j).symm (v (leafIdx P n j))

lemma flatten_ctup_succ {P : PSpace.{u}} (n : ℕ) (v : Fin (n + 2) → P.X) :
    STree.flatten (comb P (n + 1)) (ctup (n + 1) v) =
      TopSmash.mk (kPair (STree.flatten (comb P n) (ctup n (Fin.init v))) (v (Fin.last (n + 1)))) :=
  rfl

/-! ### The iterated realization homeomorphism -/

variable (X) in
/-- The iterated realization homeomorphism, with its pointedness. -/
def powHomeoP : (n : ℕ) →
    {f : (SSet.toTop.obj (toSSet.obj (spow X n))) ≃ₜ (combP X n).X // f (realBase (spow X n)) = (combP X n).pt}
  | 0 => ⟨Homeomorph.refl _, rfl⟩
  | n + 1 =>
    ⟨(realizationSmashHomeo (spow X n) X).trans
      (TopSmash.mapHomeo (a₀ := realBase (spow X n)) (b₀ := realBase X)
        (a₀' := (comb (RP X) n).eval.pt) (b₀' := realBase X)
        (powHomeoP n).1 (Homeomorph.refl (SSet.toTop.obj (toSSet.obj X))) (powHomeoP n).2 rfl), by
      have h1 := PtSSet.realizationSmashHomeo_realBase (spow X n) X
      change (TopSmash.mapHomeo (a₀ := realBase (spow X n)) (b₀ := realBase X)
        (a₀' := (comb (RP X) n).eval.pt) (b₀' := realBase X)
        (powHomeoP n).1 (Homeomorph.refl (SSet.toTop.obj (toSSet.obj X))) (powHomeoP n).2 rfl)
          (realizationSmashHomeo (spow X n) X (realBase (smash (spow X n) X))) = _
      rw [h1]
      change TopSmash.mk (kPair ((powHomeoP n).1 (realBase (spow X n))) (realBase X)) = _
      rw [(powHomeoP n).2]
      rfl⟩

variable (X) in
/-- **Realization identifies the positive smash powers**:
`|X^{∧(n+1)}| ≃ₜ |X| ∧ ⋯ ∧ |X|`. -/
def powHomeo (n : ℕ) : (SSet.toTop.obj (toSSet.obj (spow X n))) ≃ₜ (combP X n).X := (powHomeoP X n).1

theorem powHomeo_realBase (n : ℕ) : powHomeo X n (realBase (spow X n)) = (combP X n).pt :=
  (powHomeoP X n).2

lemma powHomeo_succ_apply (n : ℕ) (z : (SSet.toTop.obj (toSSet.obj (spow X (n + 1))))) :
    powHomeo X (n + 1) z = TopSmash.map (powHomeo X n : C(_, _)) (ContinuousMap.id _)
      (powHomeo_realBase n) rfl (realizationSmashHomeo (spow X n) X z) := rfl

lemma toTop_comp_apply' {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : (SSet.toTop.obj A)) :
    SSet.toTop.map (f ≫ g) x = SSet.toTop.map g (SSet.toTop.map f x) := by
  rw [Functor.map_comp]; rfl

/-- **The iterated homeomorphism is the iterated quotient of the finite-product comparison**:
the realized class of a tuple goes to the iterated class of its coordinates. -/
theorem powHomeo_q : ∀ (n : ℕ) (z : (SSet.toTop.obj (SSetPow (toSSet.obj X) (n + 1)))),
    powHomeo X n (SSet.toTop.map (qmap X n) z) =
      STree.flatten (comb (RP X) n) (ctup n (fun i => SSet.toTop.map (pr X i) z))
  | 0, z => by rw [qmap_zero]; rfl
  | n + 1, z => by
    have hq : SSet.toTop.map (qmap X (n + 1)) z = SSet.toTop.map (smashQuot (spow X n) X)
        (SSet.toTop.map (CartesianMonoidalCategory.lift (initMap X n ≫ qmap X n)
          (pr X (Fin.last (n + 1)))) z) := by
      rw [← toTop_comp_apply']; rfl
    rw [powHomeo_succ_apply, hq, realizationSmashHomeo_smashQuot, flatten_ctup_succ]
    change TopSmash.mk (kMap _ _ _) = _
    congr 1
    change ((powHomeo X n) (cgwhProductHomeo _ _ _ : _ × _).1, (cgwhProductHomeo _ _ _ : _ × _).2) = _
    rw [cgwhProductHomeo_apply]
    simp only [coord]
    rw [← toTop_comp_apply', ← toTop_comp_apply', CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd, toTop_comp_apply', powHomeo_q n]
    refine Prod.ext ?_ rfl
    change STree.flatten (comb (RP X) n) _ = STree.flatten (comb (RP X) n) _
    congr 1
    funext j
    simp only [ctup, Fin.init, ← toTop_comp_apply', initMap_pr]

end StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower

end
