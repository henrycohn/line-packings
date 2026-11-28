module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2594

private def images : List Nat := [
  0x202b03091662a4f012b2408ccb3a0b1228a200d0b3993012b0408cab31d333a0810096a31529c40465aa71a56e8bc0455a671a6acacc04646e71a56e9c40453ea71a6ec3414400915bc9afbbc04552271a66c33102011538da8fb38699d1860115114184019d2bd569a440465a671a56e348801228b6ddf105a6c22a28a3ce3ab8699d98601151049c61220aa5da5348801228b6bef11548033acd5ce293494400910bd1af50aac200c8941d7012ee3090aa4a0da3c0455a271a66c83869ad98601153009f65110684a8d7c40455a671a6ac15c8033a6d5d53134c4022a898dded0448aa5de919db204c4675aa92adb0b8aac200c8941cb038699d1860115160aee200c8a4a0b34c4022a898beedb0aac200c8941cb158c02326f8a6ab5440465a671a6ae03c04552271a66c14c803328b4c6ef0444665a692aeae]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (40, 0x3e34c0f8d313a31947441b0ec7507441f34a4205306b14c1b05306d14c1bc5306e3099585307014c1c4530720ec5945309d0ebbb43ae8014c144b09b914c13c930442202b0a89c014c14093043220a60744290ec3646266314c1cc5307412a2703b0810ec11428064041d6c085d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (6, 0x4829e520a7a461ef90913942e654e8c63)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (60, 0x6241dd8b0d2763a9dd8ea5763a920a67a76b399dace5763aa1d8ea976b39ddace80e3e8d18a0646280518a007e1eed187bf78597dd8ea170b31d18a080ec5a518b820e42803901b462825b8f07624309aae5f6678e18b1c36241d97146a5ab97918b810e418438fb3547bcd0913a4244f9091404244fd0913d52d9c10b99842e6690b9994cd02d0913c4244ed0b99742e658e8c943a3248e8c933a325ce8c8f3a3198e8c64)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (95, 0x2707ae9c1ee9d8eb3763ac5daceda23ace707cd7e1ee9f87ae9a252e6894e7e1ea5d8e9c947a59d8e9d48595918a17461f024908d9242324908b92423e4908e92c5464b15092c53e4b15392c54a4b1489446d64908892421e490869242024907f9241fa4908a924226490829242064b14492c50e4b14292c4ea4b13992c4e24b14692c5164b13c92c4ee4b13292c4fa38b448e2d0e38b428e2d1a38b458e2ce238b378e2cda38b308e2cbe38b2e8e2cea38b398e2cca38b319241ee4907a9241e64907d9241f24b13592c4d24b13392c4de4b13692c4c638b2b8e2caa38b298e2cb638b2c9242164908492420e4b14192c5024b13f8e2cd638b348e2cce2917d8aea1218d5f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (1, 0x290c47)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 7 78 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2594
