module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0017

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g680 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 0, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g681 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g682 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g683 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g684 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g685 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g686 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g687 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 4, 0, 6, 4, 1] 10 1023 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g688 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 0, 6, 4, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g689 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g690 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 0, 5, 6, 4, 1] 5 31 w = true :=
  ⟨unpackHints 6 15 76 [
      (5, 0x79e37a28699b080a0992aeadbc0699b8c0768d2be8d920f1b2840f68dab8899b0c012ad1f68d8dc8fa2a6c30048f5b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g691 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 0, 5, 6, 4, 1] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x838cbad84023269a0995d5d78193361002768d2da0d922ae3004a75b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g692 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 5, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g693 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g694 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g695 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0xaae16719b240804a0996caf040a8a200cea099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g696 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g697 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x48e369b0efa28802099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g698 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 6, 6, 4, 1] 3 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x6de477d102011512099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g699 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g700 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g701 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackHints 6 15 76 [
      (4, 0xa34a89406bbb8c0768eb246c9b8abac0c0f68db5570719336100275b4aa46e9b0f1b2880768d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g702 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 0, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g703 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 7, 6, 4, 1] 3 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0x69690920efb2840f68e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g704 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g705 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g706 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 7, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g707 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g708 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g709 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 3, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x71a0bad8801224d75b448ece9b0f1a2880768d48eac9b8abbc0c0f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g710 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 3, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g711 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 3, 0, 7, 6, 4, 1] 9 511 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g712 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 7, 6, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g713 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g714 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g715 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g716 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g717 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 8, 6, 4, 1] 5 31 w = true :=
  ⟨unpackHints 6 15 76 [
      (4, 0x5588c9b869ac0c0f68d8a6f3611c600954f5b4a3448940abbb8c0768eb248c9b86bac0c0f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g718 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 8, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g719 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 8, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0017
