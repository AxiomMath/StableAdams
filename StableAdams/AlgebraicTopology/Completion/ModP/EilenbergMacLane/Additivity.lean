module

public import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.UnitLadder
public import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.BoundaryExtension
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.AlgebraicTopology.Completion.Product.Finite
public import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ResolutionOfSurjection
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.TowerConnectivity
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.LiftingConnectivity
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Additivity of the completion on homotopy groups of simplicial modules

For a nontrivial commutative ring `R` and the affine completion `F_R = Tot ∘ C^•_{A_R}`:

* `kanComplex_tensor`, `piProdEquiv`: products of Kan complexes are Kan, and
  `π_{n+1}(P ⊗ Q) ≃* π_{n+1} P × π_{n+1} Q`;
* `HStr`: an abstract `H`-structure on a pointed Kan complex, inducing an operation
  `HStr.mulOp` on `π_{n+1}` that is a homomorphism from the product group with both units; then
  `HStr.mulOp_eq_mul` and `HStr.mul_comm`;
* **`mapπ_completion_add`**: for maps `f g : G ⟶ H` of simplicial `S`-modules,
  `F_R(U (f + g))_* = F_R(U f)_* · F_R(U g)_*` on every `π_{j+1}(F_R(U G))` (at the unit image of
  `0`);
* **`mul_comm_π_completion`**: `π_{j+1}(F_R(U G))` is commutative.

The `H`-structure on `F_R(U H)` is `F_R(+) : F_R(U H ⊗ U H) ⟶ F_R(U H)` composed with the inverse
of the product comparison (`AffineProducts.isWeakEquivalence_projComparison`) on homotopy groups.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet SSet.PtSimplex StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.AffineProducts
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing

/-! ### Products of Kan complexes -/

section Prod

variable (P Q : SSet.{u}) [KanComplex P] [KanComplex Q]

/-- **Products of Kan complexes are Kan.** -/
lemma kanComplex_tensor : KanComplex (P ⊗ Q) :=
  StableAdams.ArithmeticFractureSquare.BKCoefficient.kanComplex_of_hornFilling _ fun n k => ⟨fun {u v} sq => by
    obtain ⟨a, ha⟩ := KanComplex.hornFilling (u ≫ fst P Q)
    obtain ⟨b, hb⟩ := KanComplex.hornFilling (u ≫ snd P Q)
    exact ⟨⟨{ l := lift a b
              fac_left := CartesianMonoidalCategory.hom_ext _ _
                (by rw [Category.assoc, lift_fst, ← ha]) (by rw [Category.assoc, lift_snd, ← hb])
              fac_right := terminal.hom_ext _ _ }⟩⟩⟩

variable {P Q} (n : ℕ) (x : P _⦋0⦌) (y : Q _⦋0⦌)

/-- The vertex `(x, y)` of `P ⊗ Q`. -/
abbrev pairV : (P ⊗ Q : SSet.{u}) _⦋0⦌ := (x, y)

omit [KanComplex P] [KanComplex Q] in
lemma fst_pairV : (fst P Q).app _ (pairV x y) = x := rfl

omit [KanComplex P] [KanComplex Q] in
lemma snd_pairV : (snd P Q).app _ (pairV x y) = y := rfl

omit [KanComplex P] [KanComplex Q] in
lemma const_pairV {A : SSet.{u}} :
    (SSet.const (pairV x y) : A ⟶ P ⊗ Q) = lift (SSet.const x) (SSet.const y) :=
  CartesianMonoidalCategory.hom_ext _ _ rfl rfl

/-- `π_{n+1}(P ⊗ Q) → π_{n+1} P × π_{n+1} Q`. -/
def piProdHom :
    letI := kanComplex_tensor P Q
    KanCx.π (P ⊗ Q) (n + 1) (pairV x y) →* KanCx.π P (n + 1) x × KanCx.π Q (n + 1) y :=
  letI := kanComplex_tensor P Q
  (KanCx.mapπHom (fst P Q) (fst_pairV x y)).prod (KanCx.mapπHom (snd P Q) (snd_pairV x y))

lemma piProdHom_bijective :
    letI := kanComplex_tensor P Q
    Function.Bijective (piProdHom n x y) := by
  let _ := kanComplex_tensor P Q
  refine ⟨fun a b hab => ?_, fun ⟨a, b⟩ => ?_⟩
  · obtain ⟨σ, rfl⟩ := KanCx.π.mk_surjective a
    obtain ⟨τ, rfl⟩ := KanCx.π.mk_surjective b
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    change KanCx.mapπ (fst P Q) (fst_pairV x y) (KanCx.π.mk σ) =
      KanCx.mapπ (fst P Q) (fst_pairV x y) (KanCx.π.mk τ) at h1
    change KanCx.mapπ (snd P Q) (snd_pairV x y) (KanCx.π.mk σ) =
      KanCx.mapπ (snd P Q) (snd_pairV x y) (KanCx.π.mk τ) at h2
    rw [KanCx.mapπ_mk, KanCx.mapπ_mk, KanCx.π.mk_eq_mk_iff] at h1 h2
    obtain ⟨H1⟩ := h1
    obtain ⟨H2⟩ := h2
    rw [KanCx.π.mk_eq_mk_iff]
    refine ⟨{
      map := lift H1.map H2.map
      δ_castSucc_map := CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      δ_succ_map := CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
      δ_map_of_gt := fun j hj => ?_ }⟩
    · rw [Category.assoc, lift_fst, H1.δ_castSucc_map]; rfl
    · rw [Category.assoc, lift_snd, H2.δ_castSucc_map]; rfl
    · rw [Category.assoc, lift_fst, H1.δ_succ_map]; rfl
    · rw [Category.assoc, lift_snd, H2.δ_succ_map]; rfl
    · rw [comp_lift, H1.δ_map_of_gt j hj, H2.δ_map_of_gt j hj, const_pairV]
  · obtain ⟨σ, rfl⟩ := KanCx.π.mk_surjective a
    obtain ⟨τ, rfl⟩ := KanCx.π.mk_surjective b
    have hb : (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ lift σ.map τ.map =
        SSet.const (pairV x y) := by
      rw [comp_lift, boundary_ι_comp_ptSimplex, boundary_ι_comp_ptSimplex, const_pairV]
    refine ⟨KanCx.π.mk (mkPt _ _ hb), Prod.ext ?_ ?_⟩
    · show KanCx.mapπ (fst P Q) (fst_pairV x y) (KanCx.π.mk (mkPt (pairV x y) (lift σ.map τ.map) hb)) = KanCx.π.mk σ
      rw [KanCx.mapπ_mk]
      congr 1
    · show KanCx.mapπ (snd P Q) (snd_pairV x y) (KanCx.π.mk (mkPt (pairV x y) (lift σ.map τ.map) hb)) = KanCx.π.mk τ
      rw [KanCx.mapπ_mk]
      congr 1

/-- **`π_{n+1}(P ⊗ Q) ≃* π_{n+1} P × π_{n+1} Q`.** -/
def piProdEquiv :
    letI := kanComplex_tensor P Q
    KanCx.π (P ⊗ Q) (n + 1) (pairV x y) ≃* KanCx.π P (n + 1) x × KanCx.π Q (n + 1) y :=
  letI := kanComplex_tensor P Q
  MulEquiv.ofBijective (piProdHom n x y) (piProdHom_bijective n x y)

lemma piProdEquiv_apply (a) :
    letI := kanComplex_tensor P Q
    piProdEquiv n x y a =
      (KanCx.mapπ (fst P Q) (fst_pairV x y) a, KanCx.mapπ (snd P Q) (snd_pairV x y) a) := rfl

end Prod

/-! ### Maps through spaces with trivial homotopy -/

lemma mapπ_eq_one_of_factor {X Y T : SSet.{u}} [KanComplex X] [KanComplex Y] [KanComplex T]
    (a : X ⟶ T) (b : T ⟶ Y) {x : X _⦋0⦌} (n : ℕ)
    (hT : Subsingleton (KanCx.π T (n + 1) (a.app _ x)))
    (z : KanCx.π X (n + 1) x) {w : Y _⦋0⦌} (hw : (a ≫ b).app _ x = w) :
    KanCx.mapπ (a ≫ b) hw z = 1 := by
  subst hw
  rw [← KanCx.mapπ_comp a b rfl rfl, Subsingleton.elim (KanCx.mapπ a rfl z) 1, KanCx.mapπ_one]

/-! ### `H`-structures -/

/-- An `H`-structure on a pointed Kan complex `(P, e)`: a multiplication `μ : P' ⟶ P` defined on
a pointed Kan complex `(P', e')` comparing to `P ⊗ P` by a map `c` bijective on `π_{n+1}`, with
two unit sections `i₁, i₂ : P ⟶ P'` (`c ∘ i₁ = (id, z₁)`, `c ∘ i₂ = (z₂, id)`, the `z_k` trivial on
`π_{n+1}`, `μ ∘ i_k = id`). -/
structure HStr (P P' : SSet.{u}) [KanComplex P] [KanComplex P'] (e : P _⦋0⦌) (e' : P' _⦋0⦌)
    (n : ℕ) where
  c : P' ⟶ P ⊗ P
  hc : c.app _ e' = pairV e e
  c_bij : letI := kanComplex_tensor P P
    Function.Bijective (KanCx.mapπ c hc : KanCx.π P' (n + 1) e' → _)
  μ : P' ⟶ P
  hμ : μ.app _ e' = e
  i₁ : P ⟶ P'
  i₂ : P ⟶ P'
  hi₁ : i₁.app _ e = e'
  hi₂ : i₂.app _ e = e'
  z₁ : P ⟶ P
  z₂ : P ⟶ P
  hz₁ : z₁.app _ e = e
  hz₂ : z₂.app _ e = e
  z₁_triv : ∀ a : KanCx.π P (n + 1) e, KanCx.mapπ z₁ hz₁ a = 1
  z₂_triv : ∀ a : KanCx.π P (n + 1) e, KanCx.mapπ z₂ hz₂ a = 1
  c_i₁ : i₁ ≫ c = lift (𝟙 P) z₁
  c_i₂ : i₂ ≫ c = lift z₂ (𝟙 P)
  μ_i₁ : i₁ ≫ μ = 𝟙 P
  μ_i₂ : i₂ ≫ μ = 𝟙 P

namespace HStr

variable {P P' : SSet.{u}} [KanComplex P] [KanComplex P'] {e : P _⦋0⦌} {e' : P' _⦋0⦌} {n : ℕ}
  (h : HStr P P' e e' n)

/-- The induced operation `π_{n+1} P × π_{n+1} P → π_{n+1} P`, a homomorphism. -/
def mulOp : KanCx.π P (n + 1) e × KanCx.π P (n + 1) e →* KanCx.π P (n + 1) e :=
  letI := kanComplex_tensor P P
  (KanCx.mapπHom h.μ h.hμ).comp
    ((MulEquiv.ofBijective (KanCx.mapπHom h.c h.hc) h.c_bij).symm.toMonoidHom.comp
      (piProdEquiv n e e).symm.toMonoidHom)

lemma mulOp_apply_of (w : KanCx.π P' (n + 1) e') (a b : KanCx.π P (n + 1) e)
    (hw : letI := kanComplex_tensor P P
      piProdEquiv n e e (KanCx.mapπ h.c h.hc w) = (a, b)) :
    h.mulOp (a, b) = KanCx.mapπ h.μ h.hμ w := by
  let _ := kanComplex_tensor P P
  change KanCx.mapπ h.μ h.hμ ((MulEquiv.ofBijective (KanCx.mapπHom h.c h.hc) h.c_bij).symm
    ((piProdEquiv n e e).symm (a, b))) = _
  congr 1
  rw [MulEquiv.symm_apply_eq, MulEquiv.symm_apply_eq]
  exact hw.symm

lemma mulOp_left (a : KanCx.π P (n + 1) e) : h.mulOp (a, 1) = a := by
  let _ := kanComplex_tensor P P
  rw [h.mulOp_apply_of (KanCx.mapπ h.i₁ h.hi₁ a) a 1]
  · rw [KanCx.mapπ_comp]
    exact (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr h.μ_i₁ _ _ a).trans (KanCx.mapπ_id a)
  · simp only [piProdEquiv_apply, KanCx.mapπ_comp]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · refine (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr ?_ _ _ a).trans (KanCx.mapπ_id a)
      simp only [Category.assoc]
      rw [← Category.assoc, h.c_i₁, lift_fst]
    · refine (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr ?_ _ _ a).trans (h.z₁_triv a)
      simp only [Category.assoc]
      rw [← Category.assoc, h.c_i₁, lift_snd]

lemma mulOp_right (b : KanCx.π P (n + 1) e) : h.mulOp (1, b) = b := by
  let _ := kanComplex_tensor P P
  rw [h.mulOp_apply_of (KanCx.mapπ h.i₂ h.hi₂ b) 1 b]
  · rw [KanCx.mapπ_comp]
    exact (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr h.μ_i₂ _ _ b).trans (KanCx.mapπ_id b)
  · simp only [piProdEquiv_apply, KanCx.mapπ_comp]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · refine (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr ?_ _ _ b).trans (h.z₂_triv b)
      simp only [Category.assoc]
      rw [← Category.assoc, h.c_i₂, lift_fst]
    · refine (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr ?_ _ _ b).trans (KanCx.mapπ_id b)
      simp only [Category.assoc]
      rw [← Category.assoc, h.c_i₂, lift_snd]

/-- **The operation is the group law.** -/
lemma mulOp_eq_mul (a b : KanCx.π P (n + 1) e) : h.mulOp (a, b) = a * b := by
  have : ((a, b) : KanCx.π P (n + 1) e × KanCx.π P (n + 1) e) = (a, 1) * (1, b) := by simp
  rw [this, map_mul, h.mulOp_left, h.mulOp_right]

include h in
/-- **Eckmann–Hilton**: the group is commutative. -/
lemma mul_comm (a b : KanCx.π P (n + 1) e) : a * b = b * a := by
  have : ((a, b) : KanCx.π P (n + 1) e × KanCx.π P (n + 1) e) = (1, b) * (a, 1) := by simp
  rw [← h.mulOp_eq_mul, this, map_mul, h.mulOp_right, h.mulOp_left]

end HStr

/-! ### The completion of a simplicial module -/

section Completion

variable (R : Type u) [CommRing R] {S : Type u} [CommRing S]

/-- `F_R X` is Kan for every pointed `X`. -/
lemma kanComplex_affineCompletion (X : SSet.{u}) (x : X _⦋0⦌) :
    KanComplex ((affineCompletion R).obj X) :=
  StableAdams.ArithmeticFractureSquare.BKCoefficient.tot_kanComplex_of_reedyFib _ (reedyFib_of_linear (Lres (R := R) X x))

/-- The base vertex: the unit image of `0`. -/
abbrev vZ (G : SimplicialObject (ModuleCat.{u} S)) :
    ((affineCompletion R).obj (SimplicialModel.U G)) _⦋0⦌ :=
  (unitAff R (SimplicialModel.U G)).app _ (zeroV G)

lemma completion_map_vertex {X Y : SSet.{u}} (φ : X ⟶ Y) (x : X _⦋0⦌) :
    ((affineCompletion R).map φ).app _ ((unitAff R X).app _ x) = (unitAff R Y).app _ (φ.app _ x) :=
  (congrArg (fun ψ => ψ.app (op ⦋0⦌) x) (unitAff_naturality R φ)).symm

lemma Umap_zeroV {G H : SimplicialObject (ModuleCat.{u} S)} (f : G ⟶ H) :
    (Umap f).app _ (zeroV G) = zeroV H := map_zero (f.app _).hom

lemma completion_Umap_vZ {G H : SimplicialObject (ModuleCat.{u} S)} (f : G ⟶ H) :
    ((affineCompletion R).map (Umap f)).app _ (vZ R G) = vZ R H := by
  rw [completion_map_vertex, Umap_zeroV]

/-- `F_R` of a lift is the lift of `F_R` composed with the comparison. -/
lemma completion_lift_comp {K X Y : SSet.{u}} (a : K ⟶ X) (b : K ⟶ Y) :
    (affineCompletion R).map (lift a b) ≫ projComparison R X Y =
      lift ((affineCompletion R).map a) ((affineCompletion R).map b) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, projComparison, lift_fst, ← CategoryTheory.Functor.map_comp, lift_fst, lift_fst]
  · rw [Category.assoc, projComparison, lift_snd, ← CategoryTheory.Functor.map_comp, lift_snd, lift_snd]

lemma addH_const_zero_left {G : SimplicialObject (ModuleCat.{u} S)} {K : SSet.{u}} (f : K ⟶ SimplicialModel.U G) :
    addH (SSet.const (zeroV G)) f = f := by
  ext n x
  change (SSet.const (zeroV G) : K ⟶ SimplicialModel.U G).app n x + (f.app n x : G.obj n) = f.app n x
  rw [const_zeroV_app, zero_add]

/-- The addition `SimplicialModel.U G ⊗ SimplicialModel.U G ⟶ SimplicialModel.U G`. -/
abbrev addUH (G : SimplicialObject (ModuleCat.{u} S)) : SimplicialModel.U G ⊗ SimplicialModel.U G ⟶ SimplicialModel.U G :=
  addH (fst (SimplicialModel.U G) (SimplicialModel.U G)) (snd (SimplicialModel.U G) (SimplicialModel.U G))

lemma subsingleton_π_of_isTerminal {T : SSet.{u}} [KanComplex T] (hT : IsTerminal T) (n : ℕ)
    (v : T _⦋0⦌) : Subsingleton (KanCx.π T n v) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨σ, rfl⟩ := KanCx.π.mk_surjective a
  obtain ⟨τ, rfl⟩ := KanCx.π.mk_surjective b
  congr 1
  ext : 1
  exact hT.hom_ext _ _

/-- `F_R` of a constant map is trivial on homotopy groups. -/
lemma mapπ_completion_const {X Y : SSet.{u}} (y : Y _⦋0⦌) (n : ℕ)
    [KanComplex ((affineCompletion R).obj X)] [KanComplex ((affineCompletion R).obj Y)]
    {v : ((affineCompletion R).obj X) _⦋0⦌} {w : ((affineCompletion R).obj Y) _⦋0⦌}
    (hw : ((affineCompletion R).map (SSet.const y)).app _ v = w)
    (a : KanCx.π ((affineCompletion R).obj X) (n + 1) v) :
    KanCx.mapπ ((affineCompletion R).map (SSet.const y)) hw a = 1 := by
  subst hw
  have hc : (SSet.const y : X ⟶ Y) = toUnit X ≫ (SSet.const y : 𝟙_ SSet.{u} ⟶ Y) := by
    ext m z
    rfl
  have hT := isTerminalAffineCompletionUnit R
  have : KanComplex ((affineCompletion R).obj (𝟙_ SSet.{u})) :=
    kanComplex_affineCompletion R _ (SSet.yonedaEquiv (toUnit _))
  have e : (affineCompletion R).map (SSet.const y : X ⟶ Y) = (affineCompletion R).map (toUnit X) ≫
      (affineCompletion R).map (SSet.const y : 𝟙_ SSet.{u} ⟶ Y) := by
    rw [← CategoryTheory.Functor.map_comp, ← hc]
  refine (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr e rfl (by rw [e]) a).trans ?_
  exact mapπ_eq_one_of_factor _ _ n (subsingleton_π_of_isTerminal hT _ _) a _

variable {R}

/-- The vertex `(0, 0)` of `U H ⊗ U H`. -/
abbrev zeroPair (H : SimplicialObject (ModuleCat.{u} S)) :
    (SimplicialModel.U H ⊗ SimplicialModel.U H : SSet.{u}) _⦋0⦌ :=
  pairV (zeroV H) (zeroV H)

variable (R)

lemma kan_C_U (G : SimplicialObject (ModuleCat.{u} S)) :
    KanComplex ((affineCompletion R).obj (SimplicialModel.U G)) :=
  kanComplex_affineCompletion R _ (zeroV G)

lemma kan_C_UU (G : SimplicialObject (ModuleCat.{u} S)) :
    KanComplex ((affineCompletion R).obj (SimplicialModel.U G ⊗ SimplicialModel.U G)) :=
  kanComplex_affineCompletion R _ (zeroPair G)

lemma addU_zero2 (H : SimplicialObject (ModuleCat.{u} S)) : (addUH H).app _ (zeroPair H) = zeroV H := by
  change (0 : H _⦋0⦌) + 0 = 0
  rw [add_zero]

lemma const_zeroV_zeroV (H : SimplicialObject (ModuleCat.{u} S)) :
    (SSet.const (zeroV H) : SimplicialModel.U H ⟶ SimplicialModel.U H).app _ (zeroV H) =
      zeroV H :=
  const_zeroV_app _ _

variable [Nontrivial R]

/-- **The `H`-structure of `F_R(U H)`.** -/
def hstr (H : SimplicialObject (ModuleCat.{u} S)) (n : ℕ) :
    letI := kan_C_U R H
    letI := kan_C_UU R H
    HStr ((affineCompletion R).obj (SimplicialModel.U H))
      ((affineCompletion R).obj (SimplicialModel.U H ⊗ SimplicialModel.U H)) (vZ R H)
      ((unitAff R _).app _ (zeroPair H)) n :=
  letI := kan_C_U R H
  letI := kan_C_UU R H
  letI := kanComplex_tensor ((affineCompletion R).obj (SimplicialModel.U H))
    ((affineCompletion R).obj (SimplicialModel.U H))
  { c := projComparison R _ _
    hc := Prod.ext (completion_map_vertex R _ _) (completion_map_vertex R _ _)
    c_bij := bijective_mapπ_of_eq _ _ (n + 1) (bijective_mapπ_of_isWeakEquivalence _
      (isWeakEquivalence_projComparison R _ _) _ n) _ _
    μ := (affineCompletion R).map (addUH H)
    hμ := (completion_map_vertex R _ _).trans (by rw [addU_zero2])
    i₁ := (affineCompletion R).map (lift (𝟙 _) (SSet.const (zeroV H)))
    i₂ := (affineCompletion R).map (lift (SSet.const (zeroV H)) (𝟙 _))
    hi₁ := (completion_map_vertex R _ _).trans (by
      congr 1
      exact Prod.ext rfl (const_zeroV_zeroV H))
    hi₂ := (completion_map_vertex R _ _).trans (by
      congr 1
      exact Prod.ext (const_zeroV_zeroV H) rfl)
    z₁ := (affineCompletion R).map (SSet.const (zeroV H))
    z₂ := (affineCompletion R).map (SSet.const (zeroV H))
    hz₁ := (completion_map_vertex R _ _).trans (by rw [const_zeroV_zeroV])
    hz₂ := (completion_map_vertex R _ _).trans (by rw [const_zeroV_zeroV])
    z₁_triv := fun a => mapπ_completion_const R (zeroV H) n _ a
    z₂_triv := fun a => mapπ_completion_const R (zeroV H) n _ a
    c_i₁ := by rw [completion_lift_comp, CategoryTheory.Functor.map_id]
    c_i₂ := by rw [completion_lift_comp, CategoryTheory.Functor.map_id]
    μ_i₁ := by
      rw [← CategoryTheory.Functor.map_comp, comp_addH, lift_fst, lift_snd, addH_const_zero, CategoryTheory.Functor.map_id]
    μ_i₂ := by
      rw [← CategoryTheory.Functor.map_comp, comp_addH, lift_fst, lift_snd, addH_const_zero_left,
        CategoryTheory.Functor.map_id] }

/-- **The homotopy groups of the completion of a simplicial module are commutative.** -/
theorem mul_comm_π_completion (G : SimplicialObject (ModuleCat.{u} S)) (n : ℕ)
    (a b : letI := kan_C_U R G
      KanCx.π ((affineCompletion R).obj (SimplicialModel.U G)) (n + 1) (vZ R G)) :
    a * b = b * a :=
  letI := kan_C_U R G
  letI := kan_C_UU R G
  (hstr R G n).mul_comm a b

lemma Umap_add {G H : SimplicialObject (ModuleCat.{u} S)} (f g : G ⟶ H) :
    Umap (f + g) = lift (Umap f) (Umap g) ≫ addUH H := by
  ext m x
  rfl

/-- **Additivity**: `F_R(U (f + g))_* = F_R(U f)_* · F_R(U g)_*` on `π_{n+1}`. -/
theorem mapπ_completion_add {G H : SimplicialObject (ModuleCat.{u} S)} (f g : G ⟶ H) (n : ℕ)
    (a : letI := kan_C_U R G
      KanCx.π ((affineCompletion R).obj (SimplicialModel.U G)) (n + 1) (vZ R G)) :
    letI := kan_C_U R G
    letI := kan_C_U R H
    KanCx.mapπ ((affineCompletion R).map (Umap (f + g))) (completion_Umap_vZ R _) a =
      KanCx.mapπ ((affineCompletion R).map (Umap f)) (completion_Umap_vZ R _) a *
        KanCx.mapπ ((affineCompletion R).map (Umap g)) (completion_Umap_vZ R _) a := by
  let _ := kan_C_U R G
  let _ := kan_C_U R H
  let _ := kan_C_UU R H
  let _ := kanComplex_tensor ((affineCompletion R).obj (SimplicialModel.U H))
    ((affineCompletion R).obj (SimplicialModel.U H))
  have e2 : (affineCompletion R).map (Umap (f + g)) =
      (affineCompletion R).map (lift (Umap f) (Umap g)) ≫ (affineCompletion R).map (addUH H) := by
    rw [Umap_add, CategoryTheory.Functor.map_comp]
  have hw0 : ((affineCompletion R).map (lift (Umap f) (Umap g))).app _ (vZ R G) =
      (unitAff R _).app _ (zeroPair H) :=
    (completion_map_vertex R _ _).trans (by
      congr 1
      exact Prod.ext (Umap_zeroV f) (Umap_zeroV g))
  have hw : piProdEquiv n (vZ R H) (vZ R H) (KanCx.mapπ (hstr R H n).c (hstr R H n).hc
      (KanCx.mapπ ((affineCompletion R).map (lift (Umap f) (Umap g))) hw0 a)) =
      (KanCx.mapπ ((affineCompletion R).map (Umap f)) (completion_Umap_vZ R _) a,
        KanCx.mapπ ((affineCompletion R).map (Umap g)) (completion_Umap_vZ R _) a) := by
    rw [piProdEquiv_apply]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · refine (congrArg (KanCx.mapπ _ _) (KanCx.mapπ_comp _ _ _ _ a)).trans
        ((KanCx.mapπ_comp _ _ _ _ a).trans (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr ?_ _ _ a))
      change (_ ≫ projComparison R _ _) ≫ fst _ _ = _
      rw [completion_lift_comp, lift_fst]
    · refine (congrArg (KanCx.mapπ _ _) (KanCx.mapπ_comp _ _ _ _ a)).trans
        ((KanCx.mapπ_comp _ _ _ _ a).trans (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr ?_ _ _ a))
      change (_ ≫ projComparison R _ _) ≫ snd _ _ = _
      rw [completion_lift_comp, lift_snd]
  have hg : ((affineCompletion R).map (lift (Umap f) (Umap g)) ≫
      (affineCompletion R).map (addUH H)).app _ (vZ R G) = vZ R H := by
    rw [← e2]
    exact completion_Umap_vZ R _
  calc KanCx.mapπ ((affineCompletion R).map (Umap (f + g))) (completion_Umap_vZ R _) a
      = KanCx.mapπ (hstr R H n).μ (hstr R H n).hμ
          (KanCx.mapπ ((affineCompletion R).map (lift (Umap f) (Umap g))) hw0 a) :=
        (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr e2 _ hg a).trans
          (KanCx.mapπ_comp _ _ hw0 (hstr R H n).hμ a).symm
    _ = (hstr R H n).mulOp _ := ((hstr R H n).mulOp_apply_of _ _ _ hw).symm
    _ = _ := (hstr R H n).mulOp_eq_mul _ _

end Completion

end StableAdams.ArithmeticFractureSquare.ModP
