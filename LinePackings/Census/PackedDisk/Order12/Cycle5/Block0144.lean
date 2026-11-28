module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0144

private def images : List Nat := [
  0xbc880855eb48ced95880855eb48ced12216200cb64aaf01152408d175aad01154408d174eed92880b55f148ced01152119898de8eb30809522b48cefa308095e2b48cefa45239d98a200cebc5239d18a200ceb2880951f148ceda288095df148ced92880b520d79c6992880a5a0d79c699de277d14c200488dde7ac94c20048200483328fbc66b2004871994b466bb28807329289c6901196a2850449e73008c50913856efa288065a5079c6940804619d5b4d71200ce40953a46ed510023328fbc533920403428fbb4ab1008a619d0b56693100273157a45333080463917855731100672157855b33204084a967b4ab1d229bc98e3008a3204084a8fbb4ab32040b3a12ab4ab130c075a928a4ab3204074254bb4ab9008a408d175aad50912200cd752f195de7855ab4080490910200cb652ef011523090d752f18dde7955ab408040308a119c99d6f0bd5e784dab4080401848231cbace3662880b525079c699008a408d1756ed50912200cd756f1bd5e78cdab4080400910200cb64aaf30804a39168357311006929978a5f5110068215793db5008cc51113856ef3080474117935759d5238dd6d7180411804839979a57511804441d3aadb75008c408d3856ef1100642993a45f76288075a9289c690008a408d174ead]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (63, 0x1421083e250580f1c58217571e685c799d0949538b5b10943b3e2508e0f5a3e288c38f405821716085b581b2121e66541728c00595084094210148799139613487995116164250403ccbe4250c909492425260e2d43425108f8940383c84e0f63221740d20fe02017cc004c2c4954a45eb06721419ca8241e08885f522186873c111c6800729060f3a4c24aa90672241afac0672ac6afad162c3c19ca1129fd03b1e6089c1819c7c02023c0807a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (29, 0x1424613e24f980ef4582189606cb509164f893c0e3ac16079f507e6d80e6758218141f8c6038b90943f3e24fcf8a200e3c4960863582185606cc0eb465094533e24f438eeb3e287c38ec8581e816079e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (42, 0x662b85988c7661de160864581b356075a582b1d60aae7a19b5f1c78662b81988c60e3bc198777581e85e866c74701d98ae4662328e0f59661de56085e581b2560759582b1960aad68643da144b662b89988c8383c81b86ed704825a19126e17d5a1458662c0d98b02662c1598b04662b8d988c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (6, 0x8a5219a209122186e11268020242005a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (74, 0xd4381b50e07d0380f50e08d4382740e04d4382b40e05dc361770d86dc361360d7fd835fb50dbcd436f740db8d436fb50dbfd036e750dc0d036eb30627cc18a330626c817b7205ecc818dae9f96ba7e66e9f8aba7e5ee9f9aba7e2ee9f98ba7e2719f62c67d8f19f61c27ceb09f39b249dafaad8beab66faada8c49d2e9f8dba7e3ae9f918c496ae9f8fba7e4ae9f85ba7e42d93f0b25272c9277991806bbe98ab272689788a7178e897898c49d631265a25e92897a5a25e8e89773a25dca712029918025990e90645631256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (16, 0xee1cfbc06c2f01ceb205beee1c9f205d2ee1d0bc06c1f01ce7b874cea2c4b8862ee416d39062ee418c388630)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (2, 0xf81677d059c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0144
