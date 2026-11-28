module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0248

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9920 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9921 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9922 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9923 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 3, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9924 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9925 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 3, 1, 1, 0] 4 8 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x122b05100e33240ce9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9926 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9927 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9928 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9929 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9930 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9931 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9932 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] 6 55 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9933 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 3, 3, 3, 1, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9934 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 3, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9935 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 3, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9936 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 3, 3, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9937 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9938 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9939 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 3, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9940 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 0, 3, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9941 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 3, 3, 3, 1, 1, 0] 6 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9942 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9943 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9944 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9945 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 3, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9946 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9947 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9948 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9949 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 3, 3, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9950 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9951 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (8, 0x2022c3090a75660a742022c3090a75660a7588a8c30088549f0b7e88a8c30088549f0a8588a8c30088549f0b8000a2c30088549f004414c06652297a88094200a2c30088549f0046)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9952 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9953 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 4 12 w = true :=
  ⟨unpackHints 4 16 72 [
      (7, 0x1224a200ce646a0cec1224a200ce646a0ced40986011527c69159e40986011527c691546409860115093e90f6b409860115093e90ee6011c81198aa4670b22)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9954 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9955 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9956 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9957 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9958 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9959 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0248
