module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0769

private def images : List Nat := [
  0x980957184c52217700958184c52257b00937184c52215bbe2022a834cd863398810091b2a928be6022ac34d586332c810091a29f2a204dbca04019cb342440090dbd1ea142c4019cbacd2c332c8100938a9f4a3e2022ac34cd86a9011bc988119cb61a0a200579228f7c66022ac34d58654660232c34d5c6156c4019cb9c52c030967185252215b4d834c680229e7a2a20232c34cdc6bc9e022a834c58661ac810091a29f2941477de8023123bb682442477a880331ca20057822549ae2675a834b0807d22022ac34cd86a32e022a477c102a49e022ac34c5860309471852522161390c3009782a54]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 0, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 1, 3, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 3, 0, 5, 4, 3, 1, 0] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 5, 4, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 4, 0, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 21 [
      (3, 0x21d0010e7e08745)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 2, 1, 0, 0, 0, 4, 0, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 2, 1, 0, 0, 0, 4, 0, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 0, 0, 4, 0, 5, 4, 3, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 4, 0, 5, 4, 3, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 21 [
      (5, 0x1070114327841bf820e1810747)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 4, 0, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 21 [
      (24, 0x646db3236d571b6ac8db4646d9ae36b571b58b8dab542f0aa178050c442862114310244f2063de281ef13cf7e9e7bf8d254c51ed928f6d147b6c90cc631ef2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 0, 5, 4, 3, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 4, 0, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 21 [
      (1, 0xd0723)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 5, 4, 3, 1, 0] 7 119 w = true :=
  ⟨unpackIndexed images 60 5 15 21 [
      (91, 0x6e1f3f70f9d388379c41b4e20d67142d38a159c50a6859b731690f8fa57c7d23e3e71f1f36f8fa77c7cf3e3e3df1f1cf8f919c501ce280a712fd3897d9c503ce26030278b6a824bd512beb7bad5beafadf08cceebeb73df5ba2fb0847d841bec21a716bf38b5e9c5b0be416df20b4f905d7c7d6be3eb1f1f5f522efa9178d48bc285c00fb0899c5c24e2e0df20c6f90627c7dabe3ed242606e1ef28d3483ec555f62aef90937c8493e4255f1feef8ff67c7fcc69a2df5d30fae998d421bec16df60baf904a7c824be41321193308c9884648c23242118fb08c838463e42320a1193708c7f84642bea091f544ae1ef1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 0, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 4, 0, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 4, 0, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 4, 0, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 5, 4, 3, 1, 0] 5 21 w = true :=
  ⟨unpackIndexed images 60 5 15 21 [
      (6, 0x3a18a1e0afaf0591781e5ba18a9c0771)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 4, 0, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 0, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 0, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 0, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 1, 0, 0, 2, 2, 0, 4, 0, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 1, 0, 0, 2, 2, 0, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 2, 0, 4, 0, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 2, 0, 4, 0, 5, 4, 3, 1, 0] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 0, 4, 0, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 2, 0, 4, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 2, 0, 4, 0, 5, 4, 3, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 4, 0, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0769
