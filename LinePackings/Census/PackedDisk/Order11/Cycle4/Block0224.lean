module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0224

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8960 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8961 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8962 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 3, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8963 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8964 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8965 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 3, 1, 1, 0] 4 8 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x78912510103328134a809125100e33280cea8a04c3008e54a90cea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8966 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8967 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8968 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8969 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8970 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8971 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8972 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8973 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8974 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8975 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8976 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8977 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8978 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8979 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8980 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8981 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0] 6 54 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8982 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 3, 3, 1, 1, 0] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8983 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 3, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8984 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 2, 0, 3, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8985 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8986 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8987 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8988 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 2, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8989 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 2, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8990 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 1, 0, 2, 0, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8991 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 1, 0, 2, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8992 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 1, 0, 2, 0, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8993 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 2, 0, 3, 3, 1, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8994 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 0, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8995 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 1, 0, 2, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8996 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 2, 0, 3, 3, 1, 1, 0] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8997 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 3, 3, 1, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8998 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8999 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 2, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0224
