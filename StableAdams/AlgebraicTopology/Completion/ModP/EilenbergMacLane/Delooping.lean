module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.PAdicHomotopyGroups
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Mathlib.Algebra.Field.ULift
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Product.Finite
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ContractibleTotalSpace
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ResolutionOfSurjection
import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Surjection
import StableAdams.AlgebraicTopology.Completion.Rational.UniqueDivisibility
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.HornFillers
import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.UnitLadderFiveLemma
import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.StableRange
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Delooping `p`-adic completion through the based path fibration

For a connected simplicial module `G`, the based path fibration `U (P₀ G) ⟶ U G` is principal with
fibre `U (Ω G)` (`surjAct (pq G)`) and contractible total space. Both it and its completion have
bijective connecting maps, compatibly with the units (the unit ladder `unitAff_fibComp` and
`mapπ_fibreMap_connecting`):

* `kanComplex_unit`, `subsingleton_π_completion_of_contractible`: the completion of a Kan complex
  with trivial homotopy has trivial homotopy;
* `PCAt.congr_vertex`: `PCAt` along an equality of base points;
* **`PCAt.deloop`**: `PCAt` for `U (Ω G)` in degree `k + 1` gives `PCAt` for `U G` in degree
  `k + 2`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
  StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.Affine

local notation "UU" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### Contractible Kan complexes -/

lemma kanComplex_unit : KanComplex (𝟙_ SSet.{u}) :=
  StableAdams.ArithmeticFractureSquare.BKCoefficient.kanComplex_of_hornFilling _ fun _ _ => ⟨fun {_ _} _ =>
    ⟨⟨{ l := toUnit _
        fac_left := isTerminalTensorUnit.hom_ext _ _
        fac_right := terminal.hom_ext _ _ }⟩⟩⟩

omit hp in
/-- **The completion of a Kan complex with trivial homotopy has trivial homotopy.** -/
lemma subsingleton_π_completion_of_contractible (X : SSet.{u}) [KanComplex X]
    [KanComplex ((Cp.{u} p).obj X)] (h0 : Subsingleton X.π₀)
    (h : ∀ (k : ℕ) (x : X _⦋0⦌), Subsingleton (KanCx.π X (k + 1) x)) (x₀ : X _⦋0⦌) (k : ℕ)
    (v : ((Cp.{u} p).obj X) _⦋0⦌) :
    Subsingleton (KanCx.π ((Cp.{u} p).obj X) (k + 1) v) := by
  let _ := kanComplex_unit.{u}
  let _ : KanComplex ((Cp.{u} p).obj (𝟙_ SSet.{u})) :=
    kanComplex_affineCompletion (Fp.{u} p) _ (SSet.yonedaEquiv (toUnit _))
  have hT : ∀ (m : ℕ) (y : (𝟙_ SSet.{u}) _⦋0⦌), Subsingleton (KanCx.π (𝟙_ SSet.{u}) m y) :=
    fun m y => subsingleton_π_of_isTerminal isTerminalTensorUnit m y
  have hW : KanW (toUnit X) := by
    refine ⟨⟨fun a b _ => Subsingleton.elim a b, fun b => ?_⟩, fun m x => ?_⟩
    · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
      exact ⟨SSet.π₀.mk x₀, by
        have := (isTerminalTensorUnit (C := SSet.{u})).hom_ext
          (SSet.yonedaEquiv.symm ((toUnit X).app _ x₀)) (SSet.yonedaEquiv.symm y)
        rw [SSet.mapπ₀_mk, show (toUnit X).app _ x₀ = y from SSet.yonedaEquiv.symm.injective this]⟩
    · have := h m x
      have := hT (m + 1) ((toUnit X).app _ x)
      exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨1, Subsingleton.elim _ _⟩⟩
  have hw : SSetW.IsWeakEquivalence (toUnit X) :=
    (SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).1 ((SimplicialModelFunctionComplex.riouW_iff_kanW _).2 hW)
  have hC := isWeakEquivalence_completion_map_of_weq (Fp.{u} p) (toUnit X) x₀ hw
  have hs : Subsingleton (KanCx.π ((Cp.{u} p).obj (𝟙_ SSet.{u})) (k + 1)
      (((Cp.{u} p).map (toUnit X)).app _ v)) :=
    subsingleton_π_of_isTerminal (isTerminalAffineCompletionUnit (Fp.{u} p)) _ _
  exact (bijective_mapπ_of_isWeakEquivalence _ hC v k).1.subsingleton

/-! ### Base points -/

lemma PCAt.congr_vertex (X : SSet.{u}) [KanComplex X] [KanComplex ((Cp.{u} p).obj X)]
    {x y : X _⦋0⦌} (hxy : x = y) (n : ℕ)
    (hX : ∀ a b : KanCx.π X (n + 1) x, a * b = b * a)
    (hC : ∀ a b : KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X x), a * b = b * a)
    (hY : ∀ a b : KanCx.π X (n + 1) y, a * b = b * a)
    (hCY : ∀ a b : KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X y), a * b = b * a) :
    PCAt p X x n hX hC → PCAt p X y n hY hCY := by
  subst hxy
  exact id

/-! ### Delooping along a principal fibration with contractible total space -/

section Generic

variable {E B Ω : SSet.{u}} [KanComplex E] [KanComplex B] [KanComplex Ω] (q : E ⟶ B) [Fibration q]
  (e₀ : E _⦋0⦌) (hq : ∀ n, Function.Surjective (q.app n)) {ω₀ : Ω _⦋0⦌}
  (P : PrincipalAct q e₀ Ω ω₀)
  [KanComplex ((Cp.{u} p).obj E)] [KanComplex ((Cp.{u} p).obj B)] [KanComplex ((Cp.{u} p).obj Ω)]

include hq P in
/-- **Delooping.** For a principal Kan fibration `q : E ⟶ B` with connected fibre `Ω` and
contractible total space, `PCAt` for `Ω` in degree `k` gives `PCAt` for `B` in degree `k + 1`. -/
theorem PCAt.deloop (hΩ : Subsingleton Ω.π₀) (hE0 : Subsingleton E.π₀)
    (hE : ∀ (k : ℕ) (x : E _⦋0⦌), Subsingleton (KanCx.π E (k + 1) x)) (k : ℕ)
    (hX : ∀ a b : KanCx.π Ω (k + 1) ω₀, a * b = b * a)
    (hC : ∀ a b : KanCx.π ((Cp.{u} p).obj Ω) (k + 1) (vC p Ω ω₀), a * b = b * a)
    (hY : ∀ a b : KanCx.π B (k + 1 + 1) (q.app _ e₀), a * b = b * a)
    (hCY : ∀ a b : KanCx.π ((Cp.{u} p).obj B) (k + 1 + 1) (vC p B (q.app _ e₀)), a * b = b * a) :
    PCAt p Ω ω₀ k hX hC → PCAt p B (q.app _ e₀) (k + 1) hY hCY := by
  intro h
  let _ : KanComplex (Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z) := ‹KanComplex ((Cp.{u} p).obj E)›
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z) :=
    ‹KanComplex ((Cp.{u} p).obj B)›
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) Ω)) :=
    ‹KanComplex ((Cp.{u} p).obj Ω)›
  let _ : KanComplex (Tot.obj (resPt (R := Fp.{u} p) Ω ω₀).Z) := ‹KanComplex ((Cp.{u} p).obj Ω)›
  let _ := fibration_resQTot (F := Fp.{u} p) q e₀ hq
  let eC : (Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z) _⦋0⦌ :=
    (unitAff (Fp.{u} p) E : E ⟶ Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z).app _ e₀
  have hEC : ∀ j, Subsingleton (KanCx.π (Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z) (j + 1) eC) :=
    fun j => subsingleton_π_completion_of_contractible p E hE0 hE e₀ j eC
  -- the uncompleted side
  let dU := MulEquiv.ofBijective (KanQuillen.connectingHom (p := q) (e := e₀) k)
    (connecting_bijective_pos q e₀ (fun j => hE j e₀) k)
  let iU := MulEquiv.ofBijective (KanCx.mapπHom (n := k) (fibInclLift P) (fibInclLift_pt P))
    (bijective_mapπ_of_eq _ _ _ (mapπ_bijective_of_iso (asIso (fibInclLift P)) (k + 1) ω₀) _
      (fibInclLift_pt P))
  -- the completed side
  have hb : (unitAff (Fp.{u} p) B : B ⟶ Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z).app _
      (q.app _ e₀) = (resQTot (F := Fp.{u} p) q e₀).app _ eC := base_eq e₀ (unitAff_square q e₀)
  let T := MulEquiv.ofBijective (KanCx.mapπHom (n := k + 1)
    (x := (unitAff (Fp.{u} p) B : B ⟶ Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z).app _
      (q.app _ e₀))
    (𝟙 (Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z)) hb)
    (Milnor.bijective_mapπ_of_eq_id _ rfl hb)
  let dC := MulEquiv.ofBijective (KanQuillen.connectingHom (p := resQTot (F := Fp.{u} p) q e₀) (e := eC) k)
    (connecting_bijective_pos (resQTot (F := Fp.{u} p) q e₀) eC hEC k)
  let fC := MulEquiv.ofBijective (KanCx.mapπHom (n := k) (fibComp (F := Fp.{u} p) q e₀ P)
    (fibComp_unit_pt q e₀ P))
    (bijective_mapπ_of_eq _ _ _ (bijective_mapπ_of_isWeakEquivalence _
      (isWeakEquivalence_fibComp (fp_intSurj p) q e₀ hq P hΩ hE0)
      ((unitAff (Fp.{u} p) Ω : Ω ⟶ Tot.obj (resPt (R := Fp.{u} p) Ω ω₀).Z).app _ ω₀) k) _
      (fibComp_unit_pt q e₀ P))
  let _ := commGroupOf Ω ω₀ k hX
  let _ := commGroupOf ((Cp.{u} p).obj Ω) _ k hC
  let _ := commGroupOf B _ (k + 1) hY
  let _ := commGroupOf ((Cp.{u} p).obj B) _ (k + 1) hCY
  let eA : Additive (KanCx.π Ω (k + 1) ω₀) ≃+ Additive (KanCx.π B (k + 1 + 1) (q.app _ e₀)) :=
    MulEquiv.toAdditive (iU.trans dU.symm)
  let eH : Additive (KanCx.π ((Cp.{u} p).obj Ω) (k + 1) (vC p Ω ω₀)) ≃+
      Additive (KanCx.π ((Cp.{u} p).obj B) (k + 1 + 1) (vC p B (q.app _ e₀))) :=
    MulEquiv.toAdditive (fC.trans (T.trans dC).symm)
  refine Zp.IsZpComp.congr h eA eH fun a => ?_
  -- the two ladder squares
  have hsq1 : ∀ y : KanCx.π (fibre q (q.app _ e₀) : SSet.{u}) (k + 1) (fibreBase q e₀),
      ∀ b : KanCx.π B (k + 2) (q.app _ e₀), connecting q e₀ (k + 1) b = y →
      connecting (resQTot (F := Fp.{u} p) q e₀) eC (k + 1)
        (KanCx.mapπ (𝟙 _) hb (KanCx.mapπ (unitAff (Fp.{u} p) B :
          B ⟶ Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z) rfl b)) =
      KanCx.mapπ (unitFibreMap (F := Fp.{u} p) q e₀) (fibreMap_app_fibreBase _) y := by
    rintro y b rfl
    refine Eq.trans ?_ (mapπ_fibreMap_connecting
      (E' := Tot.obj (RCech (Fp.{u} p) 0 (Eov q e₀)).Z)
      (B' := Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z)
      (p' := resQTot (F := Fp.{u} p) q e₀) (unitAff_square (F := Fp.{u} p) q e₀) b).symm
    exact congrArg (connecting (resQTot (F := Fp.{u} p) q e₀) eC (k + 1))
      ((KanCx.mapπ_comp (unitAff (Fp.{u} p) B :
        B ⟶ Tot.obj (resPt (R := Fp.{u} p) B (q.app _ e₀)).Z) _ rfl hb b).trans
        (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (Category.comp_id _) _ _ b))
  have hsq2 : KanCx.mapπ (unitFibreMap (F := Fp.{u} p) q e₀) (fibreMap_app_fibreBase _)
      (KanCx.mapπ (fibInclLift P) (fibInclLift_pt P) (Additive.toMul a)) =
      KanCx.mapπ (fibComp (F := Fp.{u} p) q e₀ P) (fibComp_unit_pt q e₀ P)
        (KanCx.mapπ (unitAff (Fp.{u} p) Ω : Ω ⟶ Tot.obj (resPt (R := Fp.{u} p) Ω ω₀).Z) rfl
          (Additive.toMul a)) := by
    rw [KanCx.mapπ_comp, KanCx.mapπ_comp]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (unitAff_fibComp (F := Fp.{u} p) q e₀ P).symm _ _ _
  change Additive.ofMul (KanCx.mapπ (unitC p B) rfl (dU.symm (iU (Additive.toMul a)))) =
    Additive.ofMul ((T.trans dC).symm (fC (KanCx.mapπ (unitC p Ω) rfl (Additive.toMul a))))
  congr 1
  apply (T.trans dC).injective
  rw [MulEquiv.apply_symm_apply]
  change connecting (resQTot (F := Fp.{u} p) q e₀) eC (k + 1)
    (KanCx.mapπ (𝟙 _) hb (KanCx.mapπ (unitC p B) rfl (dU.symm (iU (Additive.toMul a))))) = _
  exact (hsq1 (iU (Additive.toMul a)) (dU.symm (iU (Additive.toMul a)))
    (dU.apply_symm_apply (iU (Additive.toMul a)))).trans hsq2

end Generic

/-! ### Kan instances for simplicial modules -/

instance kanComplex_UU {S : Type u} [Ring S] (G : SimplicialObject (ModuleCat.{u} S)) :
    KanComplex (UU G) :=
  StableAdams.ArithmeticFractureSquare.HornFillers.kanComplex_moduleCat G

instance kanComplex_CpUU {S : Type u} [CommRing S] (G : SimplicialObject (ModuleCat.{u} S)) :
    KanComplex ((Cp.{u} p).obj (UU G)) :=
  kan_C_U (Fp.{u} p) G

/-! ### The based path fibration -/

section Deloop

variable {S : Type u} [CommRing S] (G : SimplicialObject (ModuleCat.{u} S))
  (hG0 : Subsingleton ((moore G).homology 0))

/-- The based path fibration `U (P₀ G) ⟶ U G`. -/
abbrev qG : UU (P0 G) ⟶ UU G := Umap (pq G)

/-- The loop module `Ω G = ker (P₀ G ⟶ G)`. -/
abbrev OG : SimplicialObject (ModuleCat.{u} S) := kerObj (pq G)

include hG0 in
lemma hq_pq (n : SimplexCategoryᵒᵖ) : Function.Surjective ((qG G).app n) :=
  pq_surjective G hG0 n

include hG0 in
lemma fibration_qG : Fibration (qG G) :=
  fibration_Umap_of_surjective _ (pq_surjective G hG0)

/-- The principal structure. -/
abbrev Ppq : PrincipalAct (qG G) (zeroV (P0 G)) (UU (OG G)) (zeroV (OG G)) := surjAct (pq G)

include hG0 in
omit hp in
lemma subsingleton_π₀_OG (hG1 : Subsingleton ((moore G).homology 1)) :
    Subsingleton (UU (OG G)).π₀ := by
  have := subsingleton_π_loop G 0 (fun j hj => by
    rcases j with _ | _ | j
    · exact hG0
    · exact hG1
    · omega) (zeroV _)
  exact (Milnor.π0Equiv (zeroV (ΩN G))).symm.subsingleton

include hG0 in
/-- **Delooping for simplicial modules.** If `H₀ G = H₁ G = 0`, then `PCAt` for the loop module
`U (Ω G)` in degree `k` gives `PCAt` for `U G` in degree `k + 1`, at the zero vertices. -/
theorem PCAt.deloopU (hG1 : Subsingleton ((moore G).homology 1)) (k : ℕ)
    (hX : ∀ a b : KanCx.π (UU (OG G)) (k + 1) (zeroV (OG G)), a * b = b * a)
    (hC : ∀ a b : KanCx.π ((Cp.{u} p).obj (UU (OG G))) (k + 1) (vC p _ (zeroV (OG G))),
      a * b = b * a)
    (hY : ∀ a b : KanCx.π (UU G) (k + 1 + 1) (zeroV G), a * b = b * a)
    (hCY : ∀ a b : KanCx.π ((Cp.{u} p).obj (UU G)) (k + 1 + 1) (vC p _ (zeroV G)), a * b = b * a) :
    PCAt p (UU (OG G)) (zeroV (OG G)) k hX hC → PCAt p (UU G) (zeroV G) (k + 1) hY hCY := by
  intro h
  have _ := fibration_qG G hG0
  have h1 := PCAt.deloop p (qG G) (zeroV (P0 G)) (hq_pq G hG0) (Ppq G)
    (subsingleton_π₀_OG G hG0 hG1) (subsingleton_π₀_P0 G) (fun j x => subsingleton_π_P0 G j x) k
    hX hC (mul_comm_π_kan _ _ k) (mul_comm_π_kan _ _ k) h
  exact PCAt.congr_vertex p (UU G) (Umap_zeroV (pq G)) (k + 1) _ _ hY hCY h1

end Deloop

end StableAdams.ArithmeticFractureSquare.ModP
