module

public import LinePackings.Certificates.GeometryTables.Checks
public import LinePackings.Certificates.GeometryTables.Order12.Verified
public import LinePackings.Certificates.Cases.Order12.Stress
public import LinePackings.Certificates.Cases.Order12.Orientation
public import LinePackings.Certificates.Cases.Order12.Support
public import LinePackings.Certificates.Cases.Order12.LocalAngles
public import LinePackings.Certificates.Cases.Order12.Gram
public import LinePackings.Certificates.Cases.Order12.GramVectors
public import LinePackings.Certificates.Cases.Order12.GramOrient
public import LinePackings.Certificates.Cases.Order12.GramPair
public import LinePackings.Certificates.Cases.Order12.Near12

/-! # Geometric checks for the actual 12-line rule lists

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census Census.PackedDisk LinePackings.Certificates.Map

theorem stress_geometry {i : ℕ} (hi : i ∈ stressIdx12) :
    ∃ e, decodeRotation? 12 (entry tab12 i) = some e ∧
      checkRotation 12 (entry tab12 i) e = true ∧
      extra (by decide : 0 < 12) (entry tab12 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab12) verified (by decide +kernel) hi

theorem orient_geometry {i : ℕ} (hi : i ∈ orientIdx12) :
    ∃ e, decodeRotation? 12 (entry tab12 i) = some e ∧
      checkRotation 12 (entry tab12 i) e = true ∧
      extra (by decide : 0 < 12) (entry tab12 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab12) verified (by decide +kernel) hi

theorem support_geometry {i : ℕ} (hi : i ∈ supportIdx12) :
    ∃ e, decodeRotation? 12 (entry tab12 i) = some e ∧
      checkRotation 12 (entry tab12 i) e = true ∧
      extra (by decide : 0 < 12) (entry tab12 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab12) verified (by decide +kernel) hi

theorem angleLocal_geometry {i : ℕ} (hi : i ∈ angleLocalIdx12) :
    ∃ e, decodeRotation? 12 (entry tab12 i) = some e ∧
      checkRotation 12 (entry tab12 i) e = true ∧
      extra (by decide : 0 < 12) (entry tab12 i) e .angles = true :=
  decoded_of_indices (mode := mode) (size := ntab12) verified (by decide +kernel) hi

theorem gram_geometry {i : ℕ} (hi : i ∈ gramIdx12) :
    ∃ e, decodeRotation? 12 (entry tab12 i) = some e ∧
      checkRotation 12 (entry tab12 i) e = true ∧
      extra (by decide : 0 < 12) (entry tab12 i) e .sectors = true :=
  decoded_of_indices (mode := mode) (size := ntab12) verified (by decide +kernel) hi

theorem gramv_geometry {i : ℕ} (hi : i ∈ gramvIdx12) :
    ∃ e, decodeRotation? 12 (entry tab12 i) = some e ∧
      checkRotation 12 (entry tab12 i) e = true ∧
      extra (by decide : 0 < 12) (entry tab12 i) e .sectors = true :=
  decoded_of_indices (mode := mode) (size := ntab12) verified (by decide +kernel) hi

theorem gramo_geometry {i : ℕ} (hi : i ∈ gramoIdx12) :
    ∃ e, decodeRotation? 12 (entry tab12 i) = some e ∧
      checkRotation 12 (entry tab12 i) e = true ∧
      extra (by decide : 0 < 12) (entry tab12 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab12) verified (by decide +kernel) hi

theorem gramp_geometry {i : ℕ} (hi : i ∈ grampIdx12) :
    ∃ e, decodeRotation? 12 (entry tab12 i) = some e ∧
      checkRotation 12 (entry tab12 i) e = true ∧
      extra (by decide : 0 < 12) (entry tab12 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab12) verified (by decide +kernel) hi

theorem near12_geometry {i : ℕ} (hi : i ∈ near12Idx12) :
    ∃ e, decodeRotation? 12 (entry tab12 i) = some e ∧
      checkRotation 12 (entry tab12 i) e = true ∧
      extra (by decide : 0 < 12) (entry tab12 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab12) verified (by decide +kernel) hi

end LinePackings.Certificates.GeometryTables.Order12
