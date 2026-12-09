module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Std.Internal.Order.Automation
import Mathlib.Algebra.Category.ModuleCat.Products
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homology of a coproduct of chain complexes of modules

* `cofan_decomp`: every element of the point of a coproduct cofan of modules is a finite sum of injected elements;
* `cofanRetr hc j`: the retraction `X ⟶ K j` of a coproduct cofan of chain complexes (identity on the `j`-th summand,
  zero on the others), `inj_retr_self`, `inj_retr_ne`;
* `chain_decomp`: in each degree, `x = ∑_{j ∈ s} ι_j (r_j x)` for a finite `s`;
* **`homology_cofan_isColimit`**: for a coproduct cofan of chain complexes of `R`-modules, the cofan of the induced
  maps on homology is a coproduct cofan, in every degree.
-/

open CategoryTheory Limits HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.KGeom

universe u

section General

variable {R : Type} [Ring R] {J : Type}

theorem modZero_app {A B : ModuleCat.{0} R} (x : A) : (0 : A ⟶ B) x = 0 := rfl

theorem modComp_app {A B C : ModuleCat.{0} R} (f : A ⟶ B) (g : B ⟶ C) (x : A) : (f ≫ g) x = g (f x) := rfl

/-- **Finite decomposition in a coproduct of modules.** -/
theorem cofan_decomp {Z : J → ModuleCat.{0} R} {c : Cofan Z} (hc : IsColimit c) (x : c.pt) :
    ∃ (s : Finset J) (y : ∀ j, Z j), x = ∑ j ∈ s, c.inj j (y j) := by
  classical
  let e := hc.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit Z)
  let d : DirectSum J fun j => Z j := e.hom x
  refine ⟨d.support, fun j => d j, ?_⟩
  have hx : x = e.inv.hom d := by
    change x = (e.hom ≫ e.inv) x
    rw [Iso.hom_inv_id]; rfl
  have hd : d = ∑ j ∈ d.support, DirectSum.lof R J (fun j => Z j) j (d j) := (DirectSum.sum_support_of d).symm
  calc x = e.inv.hom d := hx
    _ = e.inv.hom (∑ j ∈ d.support, DirectSum.lof R J (fun j => Z j) j (d j)) := congrArg _ hd
    _ = ∑ j ∈ d.support, e.inv.hom (DirectSum.lof R J (fun j => Z j) j (d j)) := map_sum e.inv.hom _ _
    _ = ∑ j ∈ d.support, c.inj j (d j) := Finset.sum_congr rfl fun j _ =>
        ConcreteCategory.congr_hom
          (IsColimit.comp_coconePointUniqueUpToIso_inv hc (ModuleCat.coproductCoconeIsColimit Z) ⟨j⟩) (d j)

variable [DecidableEq J] {K : J → ChainComplex (ModuleCat.{0} R) ℕ} {X : ChainComplex (ModuleCat.{0} R) ℕ}
  {ι : ∀ j, K j ⟶ X} (hc : IsColimit (Cofan.mk X ι))

/-- The components of the retraction onto the `j`-th summand. -/
noncomputable def retrComp (j i : J) : K i ⟶ K j := if h : i = j then eqToHom (by rw [h]) else 0

theorem retrComp_self (j : J) : retrComp (K := K) j j = 𝟙 _ := by
  simp [retrComp]

theorem retrComp_ne {i j : J} (h : i ≠ j) : retrComp (K := K) j i = 0 := by
  simp [retrComp, h]

/-- **The retraction onto the `j`-th summand.** -/
noncomputable def cofanRetr (j : J) : X ⟶ K j := Cofan.IsColimit.desc hc (retrComp j)

theorem inj_retr (i j : J) : ι i ≫ cofanRetr hc j = retrComp j i :=
  Cofan.IsColimit.fac hc (retrComp j) i

theorem inj_retr_self (j : J) : ι j ≫ cofanRetr hc j = 𝟙 _ := by
  rw [inj_retr, retrComp_self]

theorem inj_retr_ne {i j : J} (h : i ≠ j) : ι i ≫ cofanRetr hc j = 0 := by
  rw [inj_retr, retrComp_ne h]

theorem retr_inj_apply_self (j : J) (n : ℕ) (y : (K j).X n) : (cofanRetr hc j).f n ((ι j).f n y) = y := by
  rw [← modComp_app, ← comp_f, inj_retr_self]; rfl

theorem retr_inj_apply_ne {i j : J} (h : i ≠ j) (n : ℕ) (y : (K i).X n) : (cofanRetr hc j).f n ((ι i).f n y) = 0 := by
  rw [← modComp_app, ← comp_f, inj_retr_ne hc h]; rfl

/-- In each degree the injections form a coproduct cofan of modules. -/
noncomputable def degreeIsColimit (n : ℕ) : IsColimit (Cofan.mk (X.X n) fun j => (ι j).f n) :=
  (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval _ _ n) _ _) (isColimitOfPreserves _ hc)

/-- **Finite decomposition through the retractions.** -/
theorem chain_decomp (n : ℕ) (x : X.X n) :
    ∃ s : Finset J, x = ∑ j ∈ s, (ι j).f n ((cofanRetr hc j).f n x) := by
  obtain ⟨s, y, rfl⟩ := cofan_decomp (degreeIsColimit hc n) x
  refine ⟨s, Finset.sum_congr rfl fun j hj => ?_⟩
  change (ι j).f n (y j) = (ι j).f n ((cofanRetr hc j).f n (∑ i ∈ s, (ι i).f n (y i)))
  rw [map_sum, Finset.sum_eq_single j, retr_inj_apply_self]
  · intro i _ hij
    exact retr_inj_apply_ne hc hij n (y i)
  · exact fun h => absurd hj h

theorem iCycles_cyclesMap_apply {A B : ChainComplex (ModuleCat.{0} R) ℕ} (φ : A ⟶ B) (q : ℕ) (z : A.cycles q) :
    B.iCycles q (cyclesMap φ q z) = φ.f q (A.iCycles q z) :=
  ConcreteCategory.congr_hom (cyclesMap_i φ q) z

theorem homologyπ_apply_nat {A B : ChainComplex (ModuleCat.{0} R) ℕ} (φ : A ⟶ B) (q : ℕ) (z : A.cycles q) :
    homologyMap φ q (A.homologyπ q z) = B.homologyπ q (cyclesMap φ q z) :=
  ConcreteCategory.congr_hom (homologyπ_naturality φ q) z

theorem homology_decomp (q : ℕ) (h : X.homology q) :
    ∃ s : Finset J, h = ∑ j ∈ s, homologyMap (ι j) q (homologyMap (cofanRetr hc j) q h) := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (X.homologyπ q)).1 inferInstance h
  obtain ⟨s, hs⟩ := chain_decomp hc q (X.iCycles q z)
  refine ⟨s, ?_⟩
  have hz : z = ∑ j ∈ s, cyclesMap (ι j) q (cyclesMap (cofanRetr hc j) q z) := by
    apply (ModuleCat.mono_iff_injective (X.iCycles q)).1 inferInstance
    rw [map_sum]
    conv_lhs => rw [hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iCycles_cyclesMap_apply, iCycles_cyclesMap_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [homologyπ_apply_nat, homologyπ_apply_nat]

theorem homology_retr_inj (i j : J) (q : ℕ) (y : (K i).homology q) :
    homologyMap (cofanRetr hc j) q (homologyMap (ι i) q y) = if h : i = j then (h ▸ y : (K j).homology q) else 0 := by
  rw [← modComp_app, ← homologyMap_comp, inj_retr]
  split_ifs with h
  · subst h; rw [retrComp_self, homologyMap_id]; rfl
  · rw [retrComp_ne h, homologyMap_zero]; rfl

/-- **Homology commutes with coproducts of chain complexes of modules.** -/
noncomputable def homology_cofan_isColimit (q : ℕ) :
    IsColimit (Cofan.mk (X.homology q) fun j => homologyMap (ι j) q) := by
  classical
  let Φ : (∐ fun j => (K j).homology q) ⟶ X.homology q := Sigma.desc fun j => homologyMap (ι j) q
  have hΦι : ∀ j y, Φ (Sigma.ι (fun j => (K j).homology q) j y) = homologyMap (ι j) q y := fun j y =>
    ConcreteCategory.congr_hom (Sigma.ι_desc (fun j => homologyMap (ι j) q) j) y
  have : IsIso Φ := by
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro w hw
      obtain ⟨s, y, hy⟩ := cofan_decomp (coproductIsCoproduct fun j => (K j).homology q) w
      rw [hy]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : y j = homologyMap (cofanRetr hc j) q (Φ w) := by
        rw [hy, map_sum, map_sum, Finset.sum_eq_single j]
        · change _ = homologyMap (cofanRetr hc j) q (Φ (Sigma.ι (fun j => (K j).homology q) j (y j)))
          rw [hΦι, homology_retr_inj]
          simp
        · intro i _ hij
          change homologyMap (cofanRetr hc j) q (Φ (Sigma.ι (fun j => (K j).homology q) i (y i))) = 0
          rw [hΦι, homology_retr_inj]
          simp [hij]
        · exact fun h => absurd hj h
      change Sigma.ι (fun j => (K j).homology q) j (y j) = 0
      rw [hj', hw, map_zero, map_zero]
    · intro h
      obtain ⟨s, hs⟩ := homology_decomp hc q h
      refine ⟨∑ j ∈ s, Sigma.ι (fun j => (K j).homology q) j (homologyMap (cofanRetr hc j) q h), ?_⟩
      rw [map_sum]
      conv_rhs => rw [hs]
      exact Finset.sum_congr rfl fun j _ => hΦι _ _
  have : IsIso (Sigma.desc (Cofan.mk (X.homology q) fun j => homologyMap (ι j) q).inj) := this
  exact Cofan.isColimitOfIsIsoSigmaDesc (Cofan.mk (X.homology q) fun j => homologyMap (ι j) q)

end General

end StableAdams.ConnectiveComplexKTheory.KGeom
