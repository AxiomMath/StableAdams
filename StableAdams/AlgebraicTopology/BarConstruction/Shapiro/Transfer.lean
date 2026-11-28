module

public import StableAdams.AlgebraicTopology.SimplicialSet.FreeCovering
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# The transfer of a finite free simplicial covering

For a free simplicial `G`-covering `q : S → T`
(`StableAdams.FreeSimplicialCovering.SimplicialCovering`) with `G` finite, the chain-level transfer
`τ : C_•(T; R) → C_•(S; R)` sends the summand of a simplex `t` to the sum of the summands of the
`|G|` simplices over `t`. It is a chain map with

* `τ ≫ q_* = |G| • 𝟙` and
* `q_* ≫ τ = Σ_{g ∈ G} g_*`,

for coefficients `R` in any preadditive category with coproducts, hence on homology. Over a field
of characteristic zero this identifies `H_*(T)` with the `G`-invariants of `H_*(S)`.
-/

noncomputable section

open CategoryTheory Limits Opposite StableAdams.FreeSimplicialCovering
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

universe v u

variable {G : Type} [Group G] (c : SimplicialCovering G)

/-- The action of `g : G` on the simplicial set of the covering. -/
def cov_act (g : G) : c.Sset ⟶ c.Sset where
  app n := ((c.S.obj n).ρ g).asHom
  naturality _ _ f := ((c.S.map f).comm g).symm

theorem cov_act_app (g : G) (n : SimplexCategoryᵒᵖ) (a : (c.S.obj n).V) :
    (cov_act c g).app n a = (c.S.obj n).ρ g a := rfl

theorem cov_act_mul (g h : G) : cov_act c (g * h) = cov_act c h ≫ cov_act c g := by
  ext n a
  change (c.S.obj n).ρ (g * h) a = (c.S.obj n).ρ g ((c.S.obj n).ρ h a)
  rw [(c.S.obj n).ρ.map_mul]; rfl

theorem cov_act_one : cov_act c 1 = 𝟙 _ := by
  ext n a
  change (c.S.obj n).ρ 1 a = a
  rw [(c.S.obj n).ρ.map_one]; rfl

/-- A chosen preimage of each simplex of the base. -/
def cov_lift {n : SimplexCategoryᵒᵖ} (t : c.T.obj n) : c.Sset.obj n :=
  Function.surjInv (c.surj n) t

theorem cov_q_lift {n : SimplexCategoryᵒᵖ} (t : c.T.obj n) :
    c.q.app n (cov_lift c t) = t := Function.surjInv_eq (c.surj n) t

section Generic

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Preadditive C] (R : C) [Fintype G]

/-- The sum of the summands of the `G`-orbit of a simplex. -/
def cov_orbitSum {n : ℕ} (a : c.Sset _⦋n⦌) : R ⟶ (c.Sset.chainComplex R).X n :=
  ∑ g : G, c.Sset.ιChainComplex ((c.S.obj (op ⦋n⦌)).ρ g a)

theorem cov_orbitSum_act {n : ℕ} (h : G) (a : c.Sset _⦋n⦌) :
    cov_orbitSum c R ((c.S.obj (op ⦋n⦌)).ρ h a) = cov_orbitSum c R a := by
  unfold cov_orbitSum
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  change c.Sset.ιChainComplex ((c.S.obj (op ⦋n⦌)).ρ g ((c.S.obj (op ⦋n⦌)).ρ h a)) =
    c.Sset.ιChainComplex ((c.S.obj (op ⦋n⦌)).ρ (g * h) a)
  rw [(c.S.obj (op ⦋n⦌)).ρ.map_mul]; rfl

/-- The orbit sum depends only on the image in the base. -/
theorem cov_orbitSum_eq {n : ℕ} {a b : c.Sset _⦋n⦌}
    (h : c.q.app _ a = c.q.app _ b) : cov_orbitSum c R a = cov_orbitSum c R b := by
  obtain ⟨g, rfl⟩ := c.orbit _ a b h
  exact (cov_orbitSum_act c R g a).symm

/-- The transfer in degree `n`. -/
def cov_transferX (n : ℕ) :
    (c.T.chainComplex R).X n ⟶ (c.Sset.chainComplex R).X n :=
  Sigma.desc fun t => cov_orbitSum c R (cov_lift c t)

@[reassoc (attr := simp)]
theorem cov_ι_transferX {n : ℕ} (t : c.T _⦋n⦌) :
    c.T.ιChainComplex t ≫ cov_transferX c R n = cov_orbitSum c R (cov_lift c t) :=
  Sigma.ι_desc _ _

/-- The transfer of a lifted simplex is its orbit sum. -/
theorem cov_ι_q_transferX {n : ℕ} (a : c.Sset _⦋n⦌) :
    c.T.ιChainComplex (c.q.app _ a) ≫ cov_transferX c R n = cov_orbitSum c R a := by
  rw [cov_ι_transferX c]
  exact cov_orbitSum_eq c R (cov_q_lift c _)

omit [Fintype G] in
theorem cov_δ_act {n : ℕ} (i : Fin (n + 2)) (g : G) (a : c.Sset _⦋n + 1⦌) :
    c.Sset.δ i ((c.S.obj (op ⦋n + 1⦌)).ρ g a) = (c.S.obj (op ⦋n⦌)).ρ g (c.Sset.δ i a) :=
  (ConcreteCategory.congr_hom ((cov_act c g).naturality (SimplexCategory.δ i).op) a).symm

omit [Fintype G] in
theorem cov_q_δ {n : ℕ} (i : Fin (n + 2)) (a : c.Sset _⦋n + 1⦌) :
    c.q.app _ (c.Sset.δ i a) = c.T.δ i (c.q.app _ a) :=
  (ConcreteCategory.congr_hom (c.q.naturality (SimplexCategory.δ i).op) a)

theorem cov_orbitSum_d {n : ℕ} (a : c.Sset _⦋n + 1⦌) :
    cov_orbitSum c R a ≫ (c.Sset.chainComplex R).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1) ^ i.val • cov_orbitSum c R (c.Sset.δ i a) := by
  unfold cov_orbitSum
  rw [Preadditive.sum_comp]
  rw [Finset.sum_congr rfl fun j _ => SSet.ιChainComplex_d c.Sset R ((c.S.obj (op ⦋n + 1⦌)).ρ j a)]
  simp only [cov_δ_act c, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- The chain-level transfer. -/
def cov_transfer : c.T.chainComplex R ⟶ c.Sset.chainComplex R where
  f n := cov_transferX c R n
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    subst hij
    ext t
    rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, cov_ι_transferX_assoc c]
    erw [cov_orbitSum_d c]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, cov_ι_transferX c]
    congr 1
    rw [← cov_ι_q_transferX c R (c.Sset.δ i (cov_lift c t)), cov_q_δ c, cov_q_lift c, cov_ι_transferX c]

/-- The chain map induced by the covering projection. -/
abbrev cov_proj : c.Sset.chainComplex R ⟶ c.T.chainComplex R := SSet.chainComplexMap c.q R

/-- The chain map induced by the action of `g`. -/
abbrev cov_actChain (g : G) : c.Sset.chainComplex R ⟶ c.Sset.chainComplex R :=
  SSet.chainComplexMap (cov_act c g) R

theorem cov_orbitSum_proj {n : ℕ} (a : c.Sset _⦋n⦌) :
    cov_orbitSum c R a ≫ (cov_proj c R).f n = Fintype.card G • c.T.ιChainComplex (c.q.app _ a) := by
  unfold cov_orbitSum
  rw [Preadditive.sum_comp]
  have h : ∀ g : G, c.Sset.ιChainComplex ((c.S.obj (op ⦋n⦌)).ρ g a) ≫ (cov_proj c R).f n =
      c.T.ιChainComplex (c.q.app _ a) := fun g => by
    erw [SSet.ι_chainComplexMap_f]
    exact congrArg c.T.ιChainComplex (c.inv _ g a)
  rw [Finset.sum_congr rfl fun g _ => h g, Finset.sum_const, Finset.card_univ]

/-- `τ ≫ q_* = |G| • 𝟙`. -/
theorem cov_transfer_proj : cov_transfer c R ≫ cov_proj c R = Fintype.card G • 𝟙 _ := by
  ext n t
  rw [HomologicalComplex.comp_f, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f,
    ← Category.assoc]
  change (c.T.ιChainComplex t ≫ cov_transferX c R n) ≫ _ = _
  rw [cov_ι_transferX c, cov_orbitSum_proj c R, cov_q_lift c, Preadditive.comp_nsmul,
    Category.comp_id]

/-- `q_* ≫ τ = Σ_g g_*`. -/
theorem cov_proj_transfer : cov_proj c R ≫ cov_transfer c R = ∑ g : G, cov_actChain c R g := by
  ext n a
  have hsum : (∑ g : G, cov_actChain c R g).f n = ∑ g : G, (cov_actChain c R g).f n := by
    change (HomologicalComplex.eval C _ n).map _ = _
    rw [Functor.map_sum]
    rfl
  rw [HomologicalComplex.comp_f, ← Category.assoc, SSet.ι_chainComplexMap_f, hsum,
    Preadditive.comp_sum]
  change c.T.ιChainComplex (c.q.app _ a) ≫ cov_transferX c R n = _
  erw [cov_ι_q_transferX c R a]
  unfold cov_orbitSum
  refine Finset.sum_congr rfl fun g _ => ?_
  erw [SSet.ι_chainComplexMap_f]
  rfl

variable [CategoryWithHomology C]

theorem cov_homology_transfer_proj (n : ℕ) :
    HomologicalComplex.homologyMap (cov_transfer c R) n ≫ SSet.homologyMap c.q R n =
      Fintype.card G • 𝟙 _ := by
  rw [SSet.homologyMap, ← HomologicalComplex.homologyMap_comp, cov_transfer_proj]
  change (HomologicalComplex.homologyFunctor C _ n).map _ = _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

theorem cov_homology_proj_transfer (n : ℕ) :
    SSet.homologyMap c.q R n ≫ HomologicalComplex.homologyMap (cov_transfer c R) n =
      ∑ g : G, SSet.homologyMap (cov_act c g) R n := by
  rw [SSet.homologyMap, ← HomologicalComplex.homologyMap_comp, cov_proj_transfer]
  change (HomologicalComplex.homologyFunctor C _ n).map _ = _
  rw [Functor.map_sum]
  rfl

end Generic

variable [Fintype G]

/-! ### Rational coefficients: `H_*(T; ℚ) ≅ H_*(S; ℚ)^G` -/

section Rational

/-- The rational coefficient object. -/
abbrev ratCoeff : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- Rational simplicial homology. -/
abbrev ratH (X : SSet.{0}) (n : ℕ) : ModuleCat.{0} ℚ := X.homology ratCoeff n

/-- `G` acting on the rational homology of the total space. -/
def cov_homologyRep (n : ℕ) : Representation ℚ G (ratH c.Sset n) where
  toFun g := (SSet.homologyMap (cov_act c g) ratCoeff n).hom
  map_one' := by rw [cov_act_one, SSet.homologyMap_id]; rfl
  map_mul' g h := by rw [cov_act_mul, SSet.homologyMap_comp]; rfl

omit [Fintype G] in
theorem cov_homologyRep_apply (n : ℕ) (g : G) (x : ratH c.Sset n) :
    cov_homologyRep c n g x = (SSet.homologyMap (cov_act c g) ratCoeff n).hom x := rfl

/-- The transfer on rational homology. -/
abbrev cov_τ (n : ℕ) : ratH c.T n ⟶ ratH c.Sset n :=
  HomologicalComplex.homologyMap (cov_transfer c ratCoeff) n

theorem cov_proj_τ_apply (n : ℕ) (x : ratH c.T n) :
    (SSet.homologyMap c.q ratCoeff n).hom ((cov_τ c n).hom x) = (Fintype.card G : ℚ) • x := by
  rw [← ModuleCat.comp_apply, cov_homology_transfer_proj, Nat.cast_smul_eq_nsmul]
  rfl

theorem cov_τ_proj_apply (n : ℕ) (y : ratH c.Sset n) :
    (cov_τ c n).hom ((SSet.homologyMap c.q ratCoeff n).hom y) =
      ∑ g : G, cov_homologyRep c n g y := by
  rw [← ModuleCat.comp_apply, cov_homology_proj_transfer]
  exact map_sum (AddMonoidHom.mk' (fun φ : ratH c.Sset n ⟶ ratH c.Sset n => φ.hom y)
    (fun _ _ => rfl)) (fun g => SSet.homologyMap (cov_act c g) ratCoeff n) Finset.univ

/-- The projection is surjective on rational homology. -/
theorem cov_proj_surjective (n : ℕ) :
    Function.Surjective (SSet.homologyMap c.q ratCoeff n).hom := fun x =>
  ⟨(Fintype.card G : ℚ)⁻¹ • (cov_τ c n).hom x, by
    rw [map_smul, cov_proj_τ_apply, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]⟩

end Rational

end StableAdams.ConnectiveComplexKTheory
