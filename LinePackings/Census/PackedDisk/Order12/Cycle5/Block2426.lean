module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2426

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 8, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] 8 190 w = true :=
  ⟨unpackHints 5 15 76 [
      (20, 0x1154408d19b1d687ce01152408d1a31d6869f01156408d19b1d5883601154408d1b31d386bf01156408d19b1d58a1501154408d1b31d386fa01156408d19b1d5883501154408d1b31d386be01156408d19b1d58a1440804bc24c551e7166d01154408d1b31d386f901154408d19b1d687cf12216200cb9b994078001152408d1a31d6872b01152408d1a31d686a001156408d19b1d5883701154408d1b31d386c001156408d19b1d58a1601152408d1a31d6875512216200cb9b99406ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 2, 0, 6, 6, 4, 1] 9 30 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x146763008d721548636)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 6, 6, 4, 1] 8 14 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x13a773008d821548737)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] 6 55 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 2, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 2, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 0, 6, 6, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 2, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 2, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 2, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 2, 0, 1, 2, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 1, 2, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 1, 2, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 2, 0, 6, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 2, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 2, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 1, 2, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 2, 0, 6, 6, 4, 1] 8 223 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 2, 0, 6, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 6, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2426
