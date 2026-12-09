module

public import StableAdams.AlgebraicTopology.Completion.Rational.Whitehead
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.TowerConnectivity
public import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.MappingModule
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unique divisibility along the Tot tower

* `mul_comm_π_kan`: `π_{k+2}` of a Kan complex is commutative (through `|K|`);
* **`uniquelyDivisible_of_fibration`**: for a Kan fibration `p : E ⟶ B` of Kan complexes and a
  vertex `e`, if `π_{k+3}(B)`, `π_{k+2}(B)`, `π_{k+2}(F)`, `π_{k+1}(F)` are uniquely divisible
  (`F` the fibre over `p e`) and `π_{k+1}(F)` is commutative, so is `π_{k+2}(E, e)` (the long
  exact sequence `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.connecting` and the five lemma for power maps
  `isLocalMul_five`);
* `tot0Iso`: `Tot_0 Z ≅ Map(Δ[0], Z^0) ≅ Z^0` (the fibre square in degree `0`, whose base is
  terminal);
* **`uniquelyDivisible_totS`**: for a cosimplicial simplicial set with a linear structure over
  `ULift ℚ`, every `π_{k+2}(Tot_s Z, v)` is uniquely divisible (induction on `s`: `Tot_0 Z ≅ Z^0`
  is a simplicial `ℚ`-module, and the fibres of `Tot_{s+1} Z ⟶ Tot_s Z` are simplicial
  `ℚ`-modules, `totSSuccFibreModIso`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.BKRational
  SSet.modelCategoryQuillen

/-! ### Commutativity and positive powers -/

/-- `π_{k+2}` of a Kan complex is commutative. -/
theorem mul_comm_π_kan (K : SSet.{u}) [KanComplex K] (x : K _⦋0⦌) (k : ℕ)
    (a b : KanCx.π K (k + 2) x) : a * b = b * a := by
  apply (realPiMulEquiv K x (k + 1)).injective
  rw [map_mul, map_mul, mul_comm]

/-- Unique divisibility from bijectivity of the positive powers. -/
theorem uniquelyDivisible_of_pos {G : Type*} [Group G]
    (h : ∀ s : ℤ, 0 < s → Function.Bijective fun g : G => g ^ s) : UniquelyDivisible G := by
  intro s hs
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · have hfun : (fun g : G => g ^ s) = (fun g : G => g⁻¹) ∘ fun g : G => g ^ (-s) := by
      funext g
      simp [zpow_neg]
    rw [hfun]
    exact (Equiv.inv G).bijective.comp (h (-s) (by omega))
  · exact h s hgt

/-! ### The long exact sequence -/

section LES

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] [KanComplex E] [KanComplex B]
  (e : E _⦋0⦌)

/-- The connecting homomorphism `π_{n+2}(B) ⟶ π_{n+1}(F)`. -/
def connectingHom (n : ℕ) :
    KanCx.π B (n + 2) (p.app _ e) →* KanCx.π (fibre p (p.app _ e) : SSet.{u}) (n + 1)
      (fibreBase p e) where
  toFun := connecting p e (n + 1)
  map_one' := connecting_one
  map_mul' := connecting_mul

/-- **Unique divisibility of the total space** from the long exact sequence. -/
theorem uniquelyDivisible_of_fibration (k : ℕ)
    (hB3 : UniquelyDivisible (KanCx.π B (k + 3) (p.app _ e)))
    (hB2 : UniquelyDivisible (KanCx.π B (k + 2) (p.app _ e)))
    (hF2 : UniquelyDivisible (KanCx.π (fibre p (p.app _ e) : SSet.{u}) (k + 2) (fibreBase p e)))
    (hF1 : UniquelyDivisible (KanCx.π (fibre p (p.app _ e) : SSet.{u}) (k + 1) (fibreBase p e)))
    (hF1c : ∀ a b : KanCx.π (fibre p (p.app _ e) : SSet.{u}) (k + 1) (fibreBase p e),
      a * b = b * a) :
    UniquelyDivisible (KanCx.π E (k + 2) e) := by
  let c₁ : CommGroup (KanCx.π B (k + 3) (p.app _ e)) :=
    { (inferInstance : Group (KanCx.π B (k + 3) (p.app _ e))) with
      mul_comm := mul_comm_π_kan B _ (k + 1) }
  let c₂ : CommGroup (KanCx.π (fibre p (p.app _ e) : SSet.{u}) (k + 2) (fibreBase p e)) :=
    { (inferInstance : Group (KanCx.π (fibre p (p.app _ e) : SSet.{u}) (k + 2)
        (fibreBase p e))) with
      mul_comm := mul_comm_π_kan _ _ k }
  let c₃ : CommGroup (KanCx.π E (k + 2) e) :=
    { (inferInstance : Group (KanCx.π E (k + 2) e)) with mul_comm := mul_comm_π_kan E e k }
  let c₄ : CommGroup (KanCx.π B (k + 2) (p.app _ e)) :=
    { (inferInstance : Group (KanCx.π B (k + 2) (p.app _ e))) with
      mul_comm := mul_comm_π_kan B _ k }
  let c₅ : CommGroup (KanCx.π (fibre p (p.app _ e) : SSet.{u}) (k + 1) (fibreBase p e)) :=
    { (inferInstance : Group (KanCx.π (fibre p (p.app _ e) : SSet.{u}) (k + 1)
        (fibreBase p e))) with
      mul_comm := hF1c }
  have h := isLocalMul_five (S := LocalizationCalculus.Spositive)
    (connectingHom p e (k + 1)) (KanCx.mapπHom (fibre p (p.app _ e)).ι rfl)
    (KanCx.mapπHom p rfl) (connectingHom p e k)
    (fun y => mapπ_ι_eq_one_iff (n := k + 2) y) (fun z => mapπ_p_eq_one_iff (n := k + 2) z)
    (fun x => connecting_eq_one_iff (n := k + 1) x)
    (isLocalMul_of_uniquelyDivisible hB3) (isLocalMul_of_uniquelyDivisible hF2)
    (isLocalMul_of_uniquelyDivisible hB2) (isLocalMul_of_uniquelyDivisible hF1)
  exact uniquelyDivisible_of_pos fun s hs => h s hs

end LES

/-! ### `Tot_0 Z ≅ Z^0` -/

section Tot0

variable (Z : CosimplicialObject SSet.{u})

lemma mapS_boundary_zero_hom_ext {K Y : SSet.{u}} (f g : K ⟶ mapS (∂Δ[0] : SSet.{u}) Y) :
    f = g := by
  apply fromMapS_injective
  ext k ⟨x, y, hy⟩
  rw [boundary_zero] at hy
  exact hy.elim

lemma mapS_matchObj_zero_hom_ext {K : SSet.{u}} (f g : K ⟶ mapS Δ[0] (matchObj Z 0)) :
    f = g := by
  apply fromMapS_injective
  refine matching_hom_ext reedy _ (deg_eq 0).le ?_
  intro b
  exact absurd (b.deg_lt.trans_le (deg_eq 0).le) (Nat.not_lt_zero _)

instance isIso_totStageBot_zero : IsIso (totStageBot Z 0) :=
  ⟨⟨toTotP emptyTrans, totP_degLT_zero_hom_ext _ _,
    CartesianMonoidalCategory.hom_ext _ _ (mapS_boundary_zero_hom_ext _ _)
      (mapS_matchObj_zero_hom_ext Z _ _)⟩⟩

instance isIso_totStageTop_zero : IsIso (totStageTop Z 0) :=
  (totStage_isPullback Z 0).isIso_fst_of_isIso

/-- The evaluation `Map(Δ[0], Y) ⟶ Y`. -/
def mapSEval (Y : SSet.{u}) : mapS Δ[0] Y ⟶ Y :=
  CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ fromMapS (𝟙 _)

/-- `Map(Δ[0], Y) ≅ Y`. -/
def mapSZeroIso (Y : SSet.{u}) : mapS Δ[0] Y ≅ Y where
  hom := mapSEval Y
  inv := toMapS (fst Y Δ[0])
  hom_inv_id := by
    apply fromMapS_injective
    rw [fromMapS_comp_left, fromMapS_toMapS, mapSEval]
    have h : fst (mapS Δ[0] Y) Δ[0] ≫
        CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [whiskerRight_fst, ← Category.assoc, h, Category.id_comp]
  inv_hom_id := by
    have h1 : toMapS (fst Y Δ[0]) ≫
        CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) =
        CartesianMonoidalCategory.lift (𝟙 Y) (stdSimplex.isTerminalObj₀.from Y) ≫
          (toMapS (fst Y Δ[0]) ▷ Δ[0]) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [mapSEval, ← Category.assoc, h1, Category.assoc, ← fromMapS_comp_left, Category.comp_id,
      fromMapS_toMapS, CartesianMonoidalCategory.lift_fst]

end Tot0

/-! ### Linear cosimplicial simplicial sets over `ℚ` -/

section Linear

variable {Z : CosimplicialObject SSet.{u}} (L : LinearStructure Qu.{u} Z)

/-- `Tot_0 Z ≅ Z^0 ≅ U M^0`. -/
def tot0ModIso : (TotS 0).obj Z ≅ SimplicialModel.U (L.M 0) :=
  asIso (totStageTop Z 0) ≪≫ mapSZeroIso _ ≪≫ (L.e 0).symm

/-- **The higher homotopy groups of every `Tot_s Z` are uniquely divisible** for a cosimplicial
simplicial set with a linear structure over `ULift ℚ`. -/
theorem uniquelyDivisible_totS (s : ℕ) :
    letI := totS_kanComplex (reedyFib_of_linear L) s
    ∀ (k : ℕ) (v : ((TotS s).obj Z) _⦋0⦌),
      UniquelyDivisible (KanCx.π ((TotS s).obj Z) (k + 2) v) := by
  induction s with
  | zero =>
    let _ := totS_kanComplex (reedyFib_of_linear L) 0
    intro k v
    exact uniquelyDivisible_of_iso (L.M 0) (tot0ModIso L) (k + 1) v
  | succ s ih =>
    let _ := totS_kanComplex (reedyFib_of_linear L) s
    let _ := totS_kanComplex (reedyFib_of_linear L) (s + 1)
    have := (totSSucc_fibration (reedyFib_of_linear L) s).2
    intro k e
    have hfib := totSSuccFibreModIso L s e
    exact uniquelyDivisible_of_fibration ((totSSucc s).app Z) e k (ih (k + 1) _) (ih k _)
      (uniquelyDivisible_of_iso _ hfib (k + 1) _) (uniquelyDivisible_of_iso _ hfib k _)
      (mul_comm_of_iso hfib k _)

/-- **The higher homotopy groups of `Tot Z` are uniquely divisible** under the growth bound
`H_j(N^{t+1}) = 0` for `j ≤ c + 2(t+1)`, `c ≥ 1`: `π_{k+2}(Tot Z)` is
`π_{k+2}(Tot_k Z)` by the convergence theorem. -/
theorem uniquelyDivisible_tot (c : ℕ) (hc : 1 ≤ c)
    (hN : ∀ t j, j ≤ c + 2 * (t + 1) → Subsingleton ((moore (normS L t)).homology j))
    (k : ℕ) (x : (Tot.obj Z) _⦋0⦌) :
    letI := tot_kanComplex_of_reedyFib Z (reedyFib_of_linear L)
    UniquelyDivisible (KanCx.π (Tot.obj Z) (k + 2) x) := by
  let _ := tot_kanComplex_of_reedyFib Z (reedyFib_of_linear L)
  let _ := totS_kanComplex (reedyFib_of_linear L) k
  have hconn := isConnectedMap_totToTotS_of_linear L c hN k
  have hb := hconn.bijective_π (k + 1) x (by omega)
  exact (uniquelyDivisible_totS L k k _).of_mulEquiv
    (MulEquiv.ofBijective (KanCx.mapπHom ((totToTotS k).app Z) rfl) hb)

end Linear

end StableAdams.ArithmeticFractureSquare.BKCompleteness
