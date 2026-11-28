module

public import StableAdams.Topology.Sheaves.Cohomology.LocalVanishing
public import StableAdams.Topology.Sheaves.Leray.FlasquePushforward
import StableAdams.Topology.Sheaves.Cohomology.MayerVietorisExactness
import StableAdams.Topology.Sheaves.SingularCohomology.CochainSheafExact
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher direct images of an arbitrary abelian sheaf and Leray degeneration

For a continuous map `f : X ⟶ Y` and any abelian sheaf `F` on `X`,
`ExtLocVanish f F n` says that the higher direct image `R^{n+1} f_* F` has zero stalks: every class in
`H^{n+1}(f⁻¹V; F)` dies on `f⁻¹W` for some open `y ∈ W ⊆ V`. For a flasque coresolution `F → R^•`, it makes
the pushed complex `f_* R^•` exact in degree `n + 1`. When it holds in every degree,
`H^{n+1}(V; f_* F) ≃ H^{n+1}(f⁻¹V; F)`, for every abelian sheaf (via its injective resolution) and without
finiteness of `f`.

* `ExtLocVanish`, `pushCx_exact_of_extLocVanish`;
* **`pushExtEquiv'`**: `Ext^{n+1}(ℤ_V, f_* F) ≃+ Ext^{n+1}(ℤ_{f⁻¹V}, F)` under `∀ n, ExtLocVanish f F n`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- **Stalkwise vanishing of `R^{n+1} f_* F`**: every class in `H^{n+1}(f⁻¹V; F)` dies near each point of `V`. -/
def ExtLocVanish (n : ℕ) : Prop :=
  ∀ (V : Opens Y) (y : Y), y ∈ V → ∀ c : Ext.{u} (freeOpen ((Opens.map f).obj V)) F (n + 1),
    ∃ (W : Opens Y) (h : W ≤ V), y ∈ W ∧ extRes ((Opens.map f).monotone h) c = 0

variable {F} {R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ} (η : F ⟶ R.X 0)
  (wη : η ≫ R.d 0 1 = 0) (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
  (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) (R.X p))

include hfl η wη hη hex₀ hex in
/-- **Stalkwise vanishing of `R^{n+1} f_* F` makes the pushed flasque coresolution exact in degree `n + 1`.** -/
theorem pushCx_exact_of_extLocVanish (n : ℕ) (hR : ExtLocVanish f F n) :
    (ShortComplex.mk ((pushCx f R).d n (n + 1)) ((pushCx f R).d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact := by
  have hS : (ShortComplex.mk ((pushF f).map (R.d n (n + 1))) ((pushF f).map (R.d (n + 1) (n + 2)))
      (by rw [← Functor.map_comp, HomologicalComplex.d_comp_d, Functor.map_zero])).Exact := by
    refine exact_of_locally_exact _ fun V s hs y hy => ?_
    let U := (Opens.map f).obj V
    let z : secCocyc R U (n + 1) := ⟨s, hs⟩
    let cls : secH R U (n + 1) := QuotientAddGroup.mk z
    obtain ⟨W, hWV, hyW, hc⟩ := hR V y hy ((extSecEquiv hfl η wη hη hex₀ hex U n).symm cls)
    have h1 := extSecEquiv_natural hfl η wη hη hex₀ hex (homOfLE ((Opens.map f).monotone hWV)) n
      ((extSecEquiv hfl η wη hη hex₀ hex U n).symm cls)
    have h2 : secHRes R (homOfLE ((Opens.map f).monotone hWV)) n cls = 0 := by
      have h3 : extSecEquiv hfl η wη hη hex₀ hex _ n (extRes ((Opens.map f).monotone hWV)
          ((extSecEquiv hfl η wη hη hex₀ hex U n).symm cls)) = 0 := by rw [hc, map_zero]
      rw [h1, AddEquiv.apply_symm_apply] at h3
      exact h3
    change (QuotientAddGroup.mk (secCocycRes R (homOfLE ((Opens.map f).monotone hWV)) (n + 1) z) :
      secH R _ (n + 1)) = 0 at h2
    rw [QuotientAddGroup.eq_zero_iff] at h2
    obtain ⟨t, ht⟩ := h2
    exact ⟨W, hWV, hyW, t, ht⟩
  have e0 : (pushCx f R).d n (n + 1) = (pushF f).map (R.d n (n + 1)) := pushCx_d f R n
  have e1 : (pushCx f R).d (n + 1) (n + 2) = (pushF f).map (R.d (n + 1) (n + 2)) := pushCx_d f R (n + 1)
  convert hS using 2 <;> first | rfl | exact heq_of_eq e0 | exact heq_of_eq e1

variable (F)

/-- **Leray degeneration for an arbitrary abelian sheaf**: if all higher direct images of `F` vanish stalkwise,
`Ext^{n+1}(ℤ_V, f_* F) ≃+ Ext^{n+1}(ℤ_{f⁻¹V}, F)`. No finiteness of `f` is assumed. -/
def pushExtEquiv' (hR : ∀ n, ExtLocVanish f F n) (V : Opens Y) (n : ℕ) :
    Ext.{u} (freeOpen V) ((pushF f).obj F) (n + 1) ≃+ Ext.{u} (freeOpen ((Opens.map f).obj V)) F (n + 1) :=
  pushExtEquivSucc f (injη F) (injη_d F) V (mono_injη F) (injη_exact F) (injRes_exact F) (injRes_flasque F)
    (fun m => pushCx_exact_of_extLocVanish f (injη F) (injη_d F) (mono_injη F) (injη_exact F) (injRes_exact F)
      (injRes_flasque F) m (hR m)) n

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
