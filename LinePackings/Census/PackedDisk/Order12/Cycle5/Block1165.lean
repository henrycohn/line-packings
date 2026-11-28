module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1165

private def images : List Nat := [
  0x10464298f94696522cca48457c0c05119674009ac8c2512d4638099c0c251194b38099c0c2100d0758899d18a9d989201d4508d001142655c79a6f00114263a07aa6f201142b4d878a6ae3004853093b55d0008ce849056de8a01142b31c79a6b084acea20c56a8400184a44a056d6ce1280623289746d2201d68184dac90a8180223a4962ef45080623113746d45004645891a4d8e01a1271055b314800888558d1a4d8e0104833153746d400888530d3b55d010144a20cfbb650008062291163e92100cc74095b490a1008e628d7a4910100ce82095b494c1008c520d7a4a0e0228a940456b8c01008a440d7955cc008043410b73654008043214d83e540008c71853a410a7118ab4009ac8c261154b38099c0c26128ab38099c0c29228abc0456b8c042acca48457c0c070206ad8834cd8a42a8cbc8457c0c001a1571053b31487558920216508d27598920214508d251292b30098b8c2b4d89201d4508d00088a658c99d5d00118aa38099c0c201152a30098b8c2128043490d83e96010483398b84ed4128043228d83e56340041224f536960088a638c9ade1262acea20458c8c0010464494d83e960088c551077de5080246bb8834d58a942cea20c56a840a2acc920457c0c002a8c920457c0c0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 3, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 2, 3, 2, 0, 2, 0, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 3, 2, 0, 2, 0, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 3, 2, 0, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] 8 191 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 3, 2, 0, 2, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 2, 0, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 3, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 3, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 3, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 3, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (96, 0x66729599c808e2c2e2691c5cb9f572e7c869d0a04ae6809e6df02553203fde0a72760abdd8252721325b848b6a44f198d056230f5559a1517c9545f1e494341250cc4542e588eda5c421d08aab5c3fad710865c3fa988ec35c422108b2542279d70fec596f395599e596ea965c06596f0d65b7b596fc965b4a596c8965a5f59684945abf55667d459dd516be945ab351671945aec51665135986283b1d08a6a495864bc4754958452560b455731155d14557552560745573908af74223d108b1f3d202cea79a3602a8c807e2f6f2cbc3a021b34ca0ed728b41c871fc274d043622a21bd0c153df1f46887b785198468594a81067c82f207054f883622b0bc818153de00101400403),
      (91, 0x3d8ec842514c58a1f1624f7d8eebf6b466716194259b9095ed9c5987c43a3f10f93c43c4eaf753abe1be6f5739bdb2e6f4bd096c3425c1d09711f111e3c44d0ef128fab242eacaab9b10fe6c7ab82702dd203b6db5819cf16f5457b94bf0673c3d787f70f3cdbd7ac2e531dc3cf2f4cbbfd32e873f3cacaf5271d838c3cf32f57d3b99e8edeeca626b7d737255cdc9189ad75cdc8dab99751bd56add7f51bd6ececf3494335250cb4943298ad0a5cc50d7314262b3f5731440bb3b2ade1c0bb3bab5dbdad11d25581fab74f42eceda5722670a1e4958612561049582925606a2299cd82962f6f0270a980bbd209d3369a34d255ec805a556402d0)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1165
