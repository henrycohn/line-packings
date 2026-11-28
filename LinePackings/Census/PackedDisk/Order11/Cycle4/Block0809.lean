module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0809

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32360 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32361 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 6 46 w = true :=
  ⟨unpackHints 4 16 72 [
      (12, 0x1152119c98d5b0cd4200ce12a498d5a59f2a30809452b19de598ca30809452b19de5990200483328f8cd72b28200483328f8cd72f3180912011877d5726bb138c0a4d71495b1a89100cc22a497d600b2d3004822a8d7c672835118046522f4ae70b811100654aa97b600b87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32362 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32363 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32364 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32365 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32366 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32367 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32368 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32369 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32370 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32371 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32372 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32373 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32374 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32375 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32376 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32377 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x10c282154649e0b91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32378 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 0, 4, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32379 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32380 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32381 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32382 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32383 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32384 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32385 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32386 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32387 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32388 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32389 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32390 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32391 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32392 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 4 13 w = true :=
  ⟨unpackHints 4 16 72 [
      (31, 0x7100c3091154aa15a09900c3090f542a0f6e1518033a6a8a4b0c43a4e234bd8559811f370184e4115164aa0a450100c3090f54260025a4e234bd8559811f2e0184e4115164aa0b3a0100c3090f542600a47100c3091154aa159f74c503008d42a912daa444e3008d42a50cc28cc4e3008d42a90cda0444e3008d42a5006374c503008d42a912bb0098033a6a8a4b00548cc4e3008d42a90cdb74c503008d42a912bc74c503008d42a912ba74c503008d42a912d79c44e3008d42a90cd674c503008d42a912d974c503008d42a912d89b8503008d42a912b99d2234bd8559811f2820152408d163a91203010524299033a815090004e3008d42a1911d74c503008d42a912dba444e3008d42a50ccf011c2442ab9b4f0932)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32393 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 2, 0, 4, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32394 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32395 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32396 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32397 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32398 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32399 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 2, 2, 0, 0, 2, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0809
