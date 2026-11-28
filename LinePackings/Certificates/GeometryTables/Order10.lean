module

public import LinePackings.Certificates.GeometryTables.Checks
public import LinePackings.Certificates.GeometryTables.Order10.Verified
public import LinePackings.Certificates.Cases.Order10.Perimeter
public import LinePackings.Certificates.Cases.Order10.Stress
public import LinePackings.Certificates.Cases.Order10.Orientation
public import LinePackings.Certificates.Cases.Order10.Support
public import LinePackings.Certificates.Cases.Order10.LocalAngles
public import LinePackings.Certificates.Cases.Order10.Gram
public import LinePackings.Certificates.Cases.Order10.GramVectors
public import LinePackings.Certificates.Cases.Order10.GramOrient
public import LinePackings.Certificates.Cases.Order10.Room
public import LinePackings.Certificates.Cases.Order10.NoPlace
public import LinePackings.Certificates.Cases.Order10.GramPair
public import LinePackings.Certificates.Cases.Order10.Near10
public import LinePackings.Certificates.Cases.Order10.Motion

/-! # Geometric checks for the actual 10-line rule lists

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order10
open Census Census.PackedDisk LinePackings.Certificates.Map

theorem perim_geometry {i : ℕ} (hi : i ∈ perimIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .rotation = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem stress_geometry {i : ℕ} (hi : i ∈ stressIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem orient_geometry {i : ℕ} (hi : i ∈ orientIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem support_geometry {i : ℕ} (hi : i ∈ supportIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem angleLocal_geometry {i : ℕ} (hi : i ∈ angleLocalIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .angles = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem gram_geometry {i : ℕ} (hi : i ∈ gramIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .sectors = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem gramv_geometry {i : ℕ} (hi : i ∈ gramvIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .sectors = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem gramo_geometry {i : ℕ} (hi : i ∈ gramoIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem room_geometry {i : ℕ} (hi : i ∈ roomIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem noplace_geometry {i : ℕ} (hi : i ∈ noplaceIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem gramp_geometry {i : ℕ} (hi : i ∈ grampIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem near10_geometry {i : ℕ} (hi : i ∈ near10Idx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

theorem motion_geometry {i : ℕ} (hi : i ∈ motionIdx10) :
    ∃ e, decodeRotation? 10 (entry tab10 i) = some e ∧
      checkRotation 10 (entry tab10 i) e = true ∧
      extra (by decide : 0 < 10) (entry tab10 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab10) verified (by decide +kernel) hi

end LinePackings.Certificates.GeometryTables.Order10
