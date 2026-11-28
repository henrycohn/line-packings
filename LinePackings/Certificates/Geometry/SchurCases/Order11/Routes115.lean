module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block115
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch36

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes115
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16511, .support (SupportBatch36.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok7 (by rfl) (by rfl))⟩,
  ⟨16512, .support (SupportBatch36.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok7 (by rfl) (by rfl))⟩,
  ⟨16513, .support (SupportBatch36.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok7 (by rfl) (by rfl))⟩,
  ⟨16514, .support (SupportBatch36.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok7 (by rfl) (by rfl))⟩,
  ⟨16515, .support (SupportBatch36.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok8 (by rfl) (by rfl))⟩,
  ⟨16516, .support (SupportBatch36.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok8 (by rfl) (by rfl))⟩,
  ⟨16517, .support (SupportBatch36.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok8 (by rfl) (by rfl))⟩,
  ⟨16521, .support (SupportBatch36.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok8 (by rfl) (by rfl))⟩,
  ⟨16522, .support (SupportBatch36.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok9 (by rfl) (by rfl))⟩,
  ⟨16526, .support (SupportBatch36.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok9 (by rfl) (by rfl))⟩,
  ⟨16527, .support (SupportBatch36.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok10 (by rfl) (by rfl))⟩,
  ⟨16528, .support (SupportBatch36.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok10 (by rfl) (by rfl))⟩,
  ⟨16531, .support (SupportBatch36.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok10 (by rfl) (by rfl))⟩,
  ⟨16537, .support (SupportBatch36.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok11 (by rfl) (by rfl))⟩,
  ⟨16539, .support (SupportBatch36.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok11 (by rfl) (by rfl))⟩,
  ⟨16542, .support (SupportBatch36.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok11 (by rfl) (by rfl))⟩,
  ⟨16544, .support (SupportBatch36.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok11 (by rfl) (by rfl))⟩,
  ⟨16547, .support (SupportBatch36.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok12 (by rfl) (by rfl))⟩,
  ⟨16548, .support (SupportBatch36.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok12 (by rfl) (by rfl))⟩,
  ⟨16549, .support (SupportBatch36.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok12 (by rfl) (by rfl))⟩,
  ⟨16550, .support (SupportBatch36.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok12 (by rfl) (by rfl))⟩,
  ⟨16551, .support (SupportBatch36.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok13 (by rfl) (by rfl))⟩,
  ⟨16555, .support (SupportBatch36.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok14 (by rfl) (by rfl))⟩,
  ⟨16558, .support (SupportBatch36.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok14 (by rfl) (by rfl))⟩,
  ⟨16559, .support (SupportBatch36.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok14 (by rfl) (by rfl))⟩,
  ⟨16560, .support (SupportBatch36.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok15 (by rfl) (by rfl))⟩,
  ⟨16562, .support (SupportBatch36.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok15 (by rfl) (by rfl))⟩,
  ⟨16563, .support (SupportBatch36.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok15 (by rfl) (by rfl))⟩,
  ⟨16569, .support (SupportBatch36.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok16 (by rfl) (by rfl))⟩,
  ⟨16570, .support (SupportBatch36.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok16 (by rfl) (by rfl))⟩,
  ⟨16571, .support (SupportBatch36.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok17 (by rfl) (by rfl))⟩,
  ⟨16573, .support (SupportBatch36.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok17 (by rfl) (by rfl))⟩,
  ⟨16574, .support (SupportBatch36.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok17 (by rfl) (by rfl))⟩,
  ⟨16575, .support (SupportBatch36.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok18 (by rfl) (by rfl))⟩,
  ⟨16579, .support (SupportBatch36.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok18 (by rfl) (by rfl))⟩,
  ⟨16580, .support (SupportBatch36.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok18 (by rfl) (by rfl))⟩,
  ⟨16581, .support (SupportBatch36.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok19 (by rfl) (by rfl))⟩,
  ⟨16582, .support (SupportBatch36.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok19 (by rfl) (by rfl))⟩,
  ⟨16583, .support (SupportBatch36.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok19 (by rfl) (by rfl))⟩,
  ⟨16584, .support (SupportBatch36.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block115.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block115.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes115
