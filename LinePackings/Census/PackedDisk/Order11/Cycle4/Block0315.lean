module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0315

private def images : List Nat := [
  0x8ca08c85cdd0011523098875222442460388caac04550464326e8008ca08c872e124080484aaf3b56022a461390dac4487d4805199288910a100a3324f12214201865cde022a48140ceab640228c2621d4881c614e8b834a9a19d300888829860090c239519d580228c2821f5988c0241d59a56d4095230204755b333aa011110530c012184a29f19b0045184e442b3730809d12a89c7333a820208a8340a232938a467798402411593dab819d4101444cda2200c854a917b446011cc9d229588c02519193d2b899d5008889299230090755235b66012184a28ef88952a80864c58e69a1410104549f1011461390dacdc6854022224a645c404ea96ac67740809d52d58cf0336a20208a93c02440c07119358806728946464812a51010cca390244260311d46284aa44043326e40910a80c474d8a81804a3a691ada275220311925200674c022220a60806728886469212215010ca931c244aa02195163a0201248abced5b80451850436b38b0809d12e58ce2019882414facc403394493131ab1c404e8982c67930808d12e58ce033a420208a83400228c2721b38c804508c8651d080912301c46556640812a35517960675040411526c848800c47518a6008a309c885260408d2855656bdb0abd1212880308803215093ead]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12600 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 6, 4, 2, 0, 3, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12601 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 6, 4, 2, 0, 3, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12602 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 6, 4, 2, 0, 3, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (16, 0xc2531081ab9110b230629850335420f23710c253a062b500a39c0081ab7062b4d033532051aaf032308032313000b89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12603 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 5, 6, 4, 2, 0, 3, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0x203c6c203c724d61094d61081e5a2d4b255e4b255d49201d223133204a0c203c791e5a24434a16434a1546502f465291443969223134204a0a203c7416598d433c8d433c8c37593b4069c53c49263459904069e94069e8204872204870285b880f24973e7a7a3c4928270eb72048932048762048b21c0c1c2048913b0205186ccb0f3e70186cca0a3e250a39b7385c050f3e6f186d6e0a3cc137593c1e64ef0a3e2434598f1e65a91e65a83359431e64f40a35f1305a3c2f5b9b1e65aa2c0cc22b027b2863df0f3e6c186ffa0a3e21270ec525103b186ffd1e5a1a1e5a212231320f3e6e186ffc203ce41e5a191e5a201e5a230a3e320a3e310a35f40a39ba1c0ec316598b1a59ef16598a16598f0f3e6d1871d31659891403b0140333120279),
      (15, 0x204a00434a1b46528c2049fe433c914f3975204a06434a19465289204a04433c8f434a1a433c90434a18203c6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12604 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 6, 4, 2, 0, 3, 2, 1, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (48, 0x4f27ca6029b04f39746f2775602baf052acb6a2e780f38264f27c960299a434a176039ce602994433c8e4f3973432e0d6d339a602b671886b00a3e490a39bf632b18602b606786ef0a3cd01a39a9632b1b6a2e6c69403b678655432dfd65277e65277d632f21602bb9602b7a5f843d433cce5c393a5a318a582bc20f38290f38275655ba5412581c0abd53123e510b7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12605 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 6, 4, 2, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12606 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 4, 2, 0, 3, 2, 1, 0, 0, 1] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (11, 0xf2372721f630c2512081ab2110b27602b555c393b5c34a00f3828701a8b701a88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12607 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 2, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12608 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 2, 0, 3, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (31, 0x830ab5891694861f87341a3e8523a2891691861f6f301aa485235c341a6d8539257e274a830b42811ab67e2aef7c278c7a12e87509a775097f780e55780e0f780f35780d8e750f41780ebb780d0f7625dd750e5c750e167616dd750e6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12609 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 2, 0, 3, 2, 1, 0, 0, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12610 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 2, 1, 0, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12611 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 1, 0, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12612 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12613 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12614 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 1, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12615 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 1, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12616 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 1, 3, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12617 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 3, 2, 1, 0, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12618 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 3, 2, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12619 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 1, 0, 0, 1, 3, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12620 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 0, 1, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12621 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 1, 0, 0, 1, 3, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12622 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 3, 2, 1, 0, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12623 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12624 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 1, 3, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12625 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 3, 2, 1, 0, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12626 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12627 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12628 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12629 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12630 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12631 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1] 5 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12632 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12633 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12634 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12635 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12636 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12637 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12638 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12639 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 1, 3, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0315
