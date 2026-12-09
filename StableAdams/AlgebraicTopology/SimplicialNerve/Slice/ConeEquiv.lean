module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeOfVertex
public import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.ToMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeFamilyExtension

@[expose] public section

/-!
# Vertices of `G_d(A)` are the cones over `A` in `Q_d`

The cone of a vertex `g` of `G_d(A)` is the map `J_0(K) → N_hc C` of its interval system; it restricts to
`d` on `K` and has apex `A`. The two constructions are inverse: a cone is determined by its objects and
interval maps (`maps_ext`), and the interval maps of the cone of `g` on the cone faces are the families of
`g`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve OrdJoin

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A : O}

lemma fam_transport {Y : SSet.{v}} (g : Fam K d A Y) {t t' : Fin (m + 1)} (ht : t = t')
    {B B' : Finset (Fin (m + 1))} (hB : B = B') (h : Adm K t B) (h' : Adm K t' B') {U : SimplexCategoryᵒᵖ}
    (y : Y.obj U) (c : (Cb.{v} B).obj U) (c' : (Cb.{v} B').obj U)
    (hc : ∀ k (hk : k ∈ B) (hk' : k ∈ B'), cv c (crd k hk) = cv c' (crd k hk')) :
    (eqToHom (homEq rfl (ob_congr ht h.vert h'.vert))).app U ((g t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U)) =
      (g t' B' h').app U ((y, c') : (Y ⊗ Cb.{v} B' : SSet.{v}).obj U) := by
  subst ht
  rw [eqToHom_refl]
  exact fam_congr g t hB h h' y c c' hc

/-! ### The cone of a cone vertex -/

lemma cS_Φ (g : (G K d A) _⦋0⦌) : (cS K d A g).Φ = cΦ g := rfl

lemma ob_cS_sf (g : (G K d A) _⦋0⦌) (j : Fin (m + 1)) (hj : stdSimplex.face {j} ≤ K) :
    ob K (sufIncl ⊤ K ≫ (cS K d A g).toMap) j hj = ob K d j hj :=
  (ob_sf _ j hj).trans ((cX_of_ne (sf_ne_apex j) (vert_sf hj)).trans
    (ob_congr (unsf_sf j (sf_ne_apex j)) (vK_of_vL (vert_sf hj) (sf_ne_apex j)) hj))

/-- **The cone of a vertex restricts to `d`.** -/
lemma cS_restrict (g : (G K d A) _⦋0⦌) : sufIncl ⊤ K ≫ (cS K d A g).toMap = d := by
  refine maps_ext (ob_cS_sf g) fun a b M h U c => ?_
  rw [Iv_sufIncl (cS K d A g).toMap a b M h c ((reindex (σimg M)).app U c)
    (fun j hj hj' => (cv_σimg c j hj' hj).symm), eqToHom_app_trans, ISys.Iv_toMap]
  rw [cS_Φ, cΦ_S g _ (sf_ne_apex a) (sf_ne_apex b)]
  erw [ΦS_app, eqToHom_app_trans]
  have := (ISys.ofMap d).Φ_transport (unsf_sf a (sf_ne_apex a)) (unsf_sf b (sf_ne_apex b)) (sfPart_image M)
    (iadm_of_suf (IAdm.sufL h) (sf_ne_apex a) (sf_ne_apex b)) h
    ((reindex (τM (M.image sf))).app U ((reindex (σimg M)).app U c)) c (fun k hk hk' =>
      (cv_σimg c k (Finset.mem_image_of_mem _ hk') hk'))
  exact this

/-- The apex object of the cone of a vertex is `A`. -/
lemma cS_apex (g : (G K d A) _⦋0⦌) :
    ((sliceProj K d).app _ (⟨(cS K d A g).toMap, cS_restrict g⟩ : (Q K d) _⦋0⦌)).obj (tt 0) = A :=
  (ob_apex (cS K d A g).toMap).symm.trans (cX_of_eq (K := K) (d := d) (A := A) rfl vert_apex)

/-- **The cone over `A` of a cone vertex of `G_d(A)`.** -/
noncomputable def gToCone (g : (G K d A) _⦋0⦌) : VQ K d A :=
  ⟨⟨(cS K d A g).toMap, cS_restrict g⟩, cS_apex g⟩


/-! ### The two constructions are inverse -/

lemma Iv_gToCone (g : (G K d A) _⦋0⦌) (a b : Fin (0 + 1 + m + 1)) (M : Finset (Fin (0 + 1 + m + 1)))
    (h : IAdm (LK K) a b M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (Iv (LK K) (gToCone g).1.1 a b M h).app U c = (cΦ g a b M h).app U c :=
  ISys.Iv_toMap (cS K d A g) a b M h c

lemma coneToG_app (x : VQ K d A) (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (h : Adm K t B)
    {U : SimplexCategoryᵒᵖ} (y : (Δ[0] : SSet.{v}).obj U) (c : (Cb.{v} B).obj U) :
    ((coneToG x).1 t B h).app U ((y, c) : ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (eqToHom (homEq x.apex (hsuf x.1.1 x.1.2 t h.vert))).app U
        ((Iv (LK K) x.1.1 (apex m) (sf t) (B.image sf) (IAdm.cone h)).app U ((reindex (σimg B)).app U c)) := rfl

/-- **The cone vertex of the cone of `g` is `g`.** -/
theorem coneToG_gToCone (g : (G K d A) _⦋0⦌) : coneToG (gToCone g) = g := by
  refine G_ext ?_
  funext t B h
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun yc => ?_)
  obtain ⟨y, c⟩ := yc
  refine (cfam_app (gToCone g).1.1 (gToCone g).1.2 (gToCone g).apex t B h y c).trans ?_
  rw [Iv_gToCone, cΦ_A g _ rfl (sf_ne_apex t)]
  erw [ΦA_app g _ rfl (sf_ne_apex t) _ y, eqToHom_app_trans]
  exact fam_transport g.1 (unsf_sf t (sf_ne_apex t)) (sfPart_image B) _ h y _ c fun k hk hk' =>
    (cv_τM _ k hk (mem_sfPart.1 hk)).trans (cv_σimg c k (mem_sfPart.1 hk) hk')

end SufCone

end StableAdams.SectionedFibrationClassification
