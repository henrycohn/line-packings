module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0761

private def images : List Nat := [
  0x4eac038c251110a4d807184a2220eab0103094444ab3601c612888801cc040c251112ab9808184a222409b00e3094444000601c612888810127aa1519da81be8c4c66032ca061242441f55985283806626aa24eab138c08208c78e8c4c66032ca0249eca446959a0b7024613088a556e040c261112aada281812411c05b810309844480414186755699808c708d05d6489d16271810411949ac0e30984441d558206130889566b038c261110039608184c222409ac0e309844400063846815724006f626330196585562718124119582c4e30248232b05ccce60d240380c21848a2a50a09c8300938298003086121ea941c2820c02564a64a0d32040ab88a0448f54aa33b50080aa674cab4b00454592a0d2e3526b138c08208c04d6271810411834c58fa480451eab981c61308880082a9a136ad2e9d5607184c2220402a2c950697188064552a8cef4566b138c08208c001607184c222149c40c3094443a75881861288870271030c25110e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30440 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 0, 3, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30441 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 0, 3, 3, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30442 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 3, 3, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30443 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 3, 3, 0, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30444 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 3, 3, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30445 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 3, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30446 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 3, 3, 0, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30447 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 3, 0, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30448 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 3, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30449 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30450 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 3, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30451 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30452 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 3, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30453 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30454 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 3, 3, 0, 5, 2, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30455 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 0, 5, 2, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30456 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30457 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 3, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30458 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 1, 3, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30459 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 3, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30460 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 3, 0, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30461 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30462 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 3, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30463 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 3, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30464 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 3, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30465 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 3, 0, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30466 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 3, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30467 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 3, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30468 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 3, 0, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30469 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30470 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 0, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30471 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30472 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (24, 0x12362a246c5090dc7121b8b3235d46c3838c8d6e9701672e02cc486d68a8b6e121b592026803869946872a0a12fb1236ec1a44a820582820bcc04179a082f2c105e1000041)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30473 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (9, 0x2a2404544806a055353876fa400f3462aa2812dacf16fb9c2e26)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30474 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30475 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30476 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (44, 0x742edee85dc470b68ba17721c2da4385b11d0bb73a17701c2da0e85db608adf3f18671a1cc6fc6181f8c2fbc16c6702d9cd00411d0bbaba17771c2dace05b35b00893401036601e26461a45097b0a12fe3230d0bc6f6178dee2f1bdb5e37ac2461c048c378918713230c25c04a980011af1bd75e37aab46f6834893069125)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30477 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30478 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (92, 0x123080bc6ec578dd90918445e376624611448c282f1bab5e375abc6ebd78dd809184212308624613d78dd62f1bae1230836031ea40e4a481c9590394320728a40e4ec81c9190393d20723a40c6c9918053230626c387d78de2c818d8322ffc64609d78de12f1bc3322ffab46e92b04d0511878a230ee2460f0c8c03d417d332300cbc6f4d78de389183e5e378d4858a8c8bffc401352e02465c04a4b80944401378802685c0480b80912f1bd25e37882460f688c3b4401322e02431004c27049730001590389f20720240e291516db9a11e3287a2640e27481c7f9038a3287a1650f43481c4b9038f51c7c5238f89ca1e97943d19287a2e40e3b481c489038ef1c7c4a200b7c2149a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30479 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] 3 1 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (39, 0x1904e33209c7660d36c8271f9834df3069c64138bc8271b9834d7209c3e80df0d01be9a037d6f09e0e80defd01bdda037cef09dede13bed01bcfa037a330699660d2dc41add7001d7209c5641389cc1a63904e13106b6e000d6b800e97001db00069e000d4b800e5784f0ee00425a911e)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0761
