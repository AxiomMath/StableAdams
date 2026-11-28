module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.Product
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.TransitiveFibered
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.BorelUnitary
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Removing a freely transitive factor

Let `G` act on `X` and let `K` act on itself by right multiplication.  For the factorwise action of
`G × K` on `X × K`, the map `B(G, X) ⟶ B(G × K, X × K)` induced by `x ↦ (x, 1)` and `g ↦ (g, 1)` is a
rational homology isomorphism (`isIso_homologyMap_higherIncl`).  This is Shapiro's lemma over the
transitive `G × K`-space `K` (`quasiIso_fibFunctor`): the fibre over `1` is `X × {1}` with stabilizer
`G × {1}`.  No property of `K` beyond being a metrizable topological group is used; in particular
the higher unit factor `G_I^+` of a rigid section is removed in this way.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory

variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace.MetrizableSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [TopologicalSpace.MetrizableSpace K]

variable (K) in
/-- Right multiplication of `K` on itself. -/
def rmulAction : ContRightAction K K where
  act k k' := k * k'
  act_one := mul_one
  act_mul x g h := (mul_assoc x g h).symm
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction K).continuous_mul
  continuous_act := (continuous_mul (M := K)).comp continuous_kspace_val

theorem continuous_rmulAction : Continuous fun p : K × K => (rmulAction K).act p.1 p.2 :=
  continuous_mul

variable (G K) in
/-- `G × K` acting on `K` through right multiplication by the second coordinate. -/
def orbAction : ContRightAction K (G × K) where
  act k g := k * g.2
  act_one := mul_one
  act_mul x g h := (mul_assoc x g.2 h.2).symm
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction (G × K)).continuous_mul
  continuous_act := (continuous_fst.mul (continuous_snd.comp continuous_snd)).comp
    continuous_kspace_val

theorem continuous_orbAction : Continuous fun p : K × (G × K) => (orbAction G K).act p.1 p.2 :=
  continuous_fst.mul (continuous_snd.comp continuous_snd)

variable {X : Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
  (α : ContRightAction X G) (hα : Continuous fun p : X × G => α.act p.1 p.2)

/-- The action of `G × K` on `X × K`. -/
abbrev higherAction : ContRightAction (X × K) (G × K) :=
  prodAction α (rmulAction K) hα continuous_rmulAction

theorem higherIncl_equiv (x : X) (g : G) :
    (α.act x g, (1 : K)) = (higherAction (K := K) α hα).act (x, 1) (MonoidHom.inl G K g) := by
  refine Prod.ext rfl ?_
  change (1 : K) = 1 * 1
  rw [mul_one]

omit [IsTopologicalGroup K] [TopologicalSpace.MetrizableSpace K] [TopologicalSpace.MetrizableSpace X] in
theorem continuous_higherObj : Continuous fun x : X => (x, (1 : K)) :=
  continuous_id.prodMk continuous_const

omit [IsTopologicalGroup G] [TopologicalSpace.MetrizableSpace G] [IsTopologicalGroup K]
  [TopologicalSpace.MetrizableSpace K] in
theorem continuous_higherHom : Continuous (MonoidHom.inl G K) :=
  continuous_id.prodMk continuous_const

/-- **The inclusion** `B(G, X) ⟶ B(G × K, X × K)`, `x ↦ (x, 1)`, `g ↦ (g, 1)`. -/
abbrev higherIncl : α.actionCat.singNerve ⟶ (higherAction (K := K) α hα).actionCat.singNerve :=
  actMap α (higherAction (K := K) α hα) (fun x => (x, (1 : K))) continuous_higherObj
    (MonoidHom.inl G K) continuous_higherHom (higherIncl_equiv α hα)

theorem higher_hstab (g : G × K) :
    (orbAction G K).act 1 g = 1 ↔ g ∈ (MonoidHom.snd G K).ker := by
  change 1 * g.2 = 1 ↔ g.2 = 1
  rw [one_mul]

/-- `X ≃ₜ X × {1}`. -/
def higherFibreHomeo : X ≃ₜ FibreSet (Prod.snd : X × K → K) 1 where
  toFun x := ⟨(x, 1), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

/-- `G ≃* G × {1}`. -/
def higherStabEquiv : G ≃* (MonoidHom.snd G K).ker where
  toFun g := ⟨(g, 1), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (MonoidHom.mem_ker.1 p.2).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (mul_one (1 : K)).symm)

/-- The stabilizer action on the fibre over `1`. -/
abbrev higherFib :=
  fibreAction (higherAction (K := K) α hα) (continuous_prodAction _ _ _ _) (orbAction G K)
    Prod.snd (fun _ _ => rfl) 1 (MonoidHom.snd G K).ker higher_hstab

theorem higherFib_equiv (x : X) (g : G) :
    higherFibreHomeo (K := K) (α.act x g) =
      (higherFib (K := K) α hα).act (higherFibreHomeo x) (higherStabEquiv.toMonoidHom g) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change (1 : K) = 1 * 1
  rw [mul_one]

theorem continuous_higherStabEquiv : Continuous (higherStabEquiv (G := G) (K := K)) :=
  continuous_higherHom.subtype_mk _

theorem continuous_higherStabEquiv_symm :
    Continuous (higherStabEquiv (G := G) (K := K)).symm :=
  continuous_fst.comp continuous_subtype_val

/-- **Removing the freely transitive factor.** -/
theorem isIso_homologyMap_higherIncl (N : ℕ) :
    IsIso (SSet.homologyMap (higherIncl (K := K) α hα) ratCoeff N) := by
  have hq := quasiIso_fibFunctor (higherAction (K := K) α hα) (continuous_prodAction _ _ _ _)
    (orbAction G K) continuous_orbAction Prod.snd continuous_snd (fun _ _ => rfl) 1
    (MonoidHom.snd G K).ker higher_hstab
    (fun q τ => ⟨⟨fun t => (1, τ t), continuous_const.prodMk τ.continuous⟩,
      fun t => one_mul _⟩)
  have h1 : IsIso (SSet.homologyMap (fibFunctor (higherAction (K := K) α hα)
      (continuous_prodAction _ _ _ _) (orbAction G K) Prod.snd (fun _ _ => rfl) 1
      (MonoidHom.snd G K).ker higher_hstab).singNerveMap ratCoeff N) :=
    (quasiIsoAt_iff_isIso_homologyMap _ N).mp ((quasiIso_iff _).1 hq N)
  have h2 := isIso_actMap α (higherFib (K := K) α hα) higherFibreHomeo higherStabEquiv
    continuous_higherStabEquiv continuous_higherStabEquiv_symm (higherFib_equiv α hα)
  have hfac : higherIncl (K := K) α hα = actMap α (higherFib (K := K) α hα) higherFibreHomeo
      higherFibreHomeo.continuous (higherStabEquiv (G := G) (K := K)).toMonoidHom
      continuous_higherStabEquiv
      (higherFib_equiv α hα) ≫
      (fibFunctor (higherAction (K := K) α hα) (continuous_prodAction _ _ _ _) (orbAction G K)
        Prod.snd (fun _ _ => rfl) 1 (MonoidHom.snd G K).ker higher_hstab).singNerveMap :=
    actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rw [hfac, SSet.homologyMap_comp]
  infer_instance

end StableAdams.ConnectiveComplexKTheory
