module

public import LinePackings.Certificates.GeometryTables.Checks
public import LinePackings.Certificates.GeometryTables.Order11.Verified
public import LinePackings.Certificates.Cases.Order11.Perimeter
public import LinePackings.Certificates.Cases.Order11.Stress
public import LinePackings.Certificates.Cases.Order11.Orientation
public import LinePackings.Certificates.Cases.Order11.Support
public import LinePackings.Certificates.Cases.Order11.LocalAngles
public import LinePackings.Certificates.Cases.Order11.LocalAnglesFourCycle
public import LinePackings.Certificates.Cases.Order11.Gram
public import LinePackings.Certificates.Cases.Order11.GramFourCycle
public import LinePackings.Certificates.Cases.Order11.GramVectors
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycle
public import LinePackings.Certificates.Cases.Order11.GramOrient
public import LinePackings.Certificates.Cases.Order11.GramOrientFourCycle
public import LinePackings.Certificates.Cases.Order11.RoomFourCycle
public import LinePackings.Certificates.Cases.Order11.NoPlaceFourCycle
public import LinePackings.Certificates.Cases.Order11.GramPairFourCycle

/-! # Geometric checks for the actual 11-line rule lists

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census Census.PackedDisk LinePackings.Certificates.Map

theorem perim_geometry {i : ℕ} (hi : i ∈ perimIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .rotation = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem stress_geometry {i : ℕ} (hi : i ∈ stressIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem orient_geometry {i : ℕ} (hi : i ∈ orientIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem support_geometry {i : ℕ} (hi : i ∈ supportIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem angleLocal_geometry {i : ℕ} (hi : i ∈ angleLocalIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .angles = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem anglecLocal_geometry {i : ℕ} (hi : i ∈ anglecLocalIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .angles = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem gram_geometry {i : ℕ} (hi : i ∈ gramIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .sectors = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem gramc_geometry {i : ℕ} (hi : i ∈ gramcIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .sectors = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem gramv_geometry {i : ℕ} (hi : i ∈ gramvIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .sectors = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem gramvc_geometry {i : ℕ} (hi : i ∈ gramvcIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .sectors = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem gramo_geometry {i : ℕ} (hi : i ∈ gramoIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem gramoc_geometry {i : ℕ} (hi : i ∈ gramocIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem roomc_geometry {i : ℕ} (hi : i ∈ roomcIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem noplacec_geometry {i : ℕ} (hi : i ∈ noplacecIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

theorem grampc_geometry {i : ℕ} (hi : i ∈ grampcIdx11) :
    ∃ e, decodeRotation? 11 (entry tab11 i) = some e ∧
      checkRotation 11 (entry tab11 i) e = true ∧
      extra (by decide : 0 < 11) (entry tab11 i) e .oriented = true :=
  decoded_of_indices (mode := mode) (size := ntab11) verified (by decide +kernel) hi

end LinePackings.Certificates.GeometryTables.Order11
