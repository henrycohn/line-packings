module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0221

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 8 255 w = true :=
  ⟨unpackHints 5 15 76 [
      (16, 0x320409520d2aeee1cda9008a11917ab9b086425008c11915bc1f28e1e9091001895b31ea0dea9008a11917ab9b085d16008a309d7acd3115e83204084aed2aeae16166008a309d7acd3115ed32040849cd2aeb614ea9008a11917ab9b086415008c11915bc1f28e26130c0b51c92ae7086ab3100262a8f4c6769226130c0b52292ae6e85973100262a8f4c6769227130c075a692aeb08619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x1100642a0f6d6760633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackHints 5 15 76 [
      (16, 0x115211917a39b0862e92880b56033b5c805b492880b56033b5c8062e92880b56033b5c806300115211917a39b086300115240a16ab4ef873e1221620152abced06c21221620152abced073aa288095e033b5c805be0115240a16ab4ef8727a288095e033b5c805d20115240a16ab4ef87421221620152abced06c11221620152abced07390115240a16ab4ef874c0115440a13bb4ef8b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 14 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0xbc880855433b5c8059d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 14 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x8c4a32377a5738634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x36ae040190f788b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (3, 0x100c8b3a6d2ae340d940104a71ad14cdb596a70104a71ad14cdb58ad6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (27, 0x88662a977c533e4032014c40a55bbcf19db02014c40a55bbcf19dbd0104c42a513beb6198f10146612934c5f7640200886522556be3798e10104c42a513beb6199b1200a34a0f2b6b6402e2014c40a55bbcf18d5e0104a331d14ceb6996f0104a331d14ceb6997501182b3a755a4f164ee3008e50a976c533c6063004e512934c5b745f6011c2b32713a575e4ef100c8612977c57392391008861a935c5f7123800046512514bdb505595090c30255bbcb1e2932018a30a0fbd5330d585080c322512beb672452018a30a0fbd5331d9e01844442555b5f7d3e12018a30a0fbd5331da401a0440a937b57753ea010cc40a517dd75472b0104c41a135d5f7c6bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 30 w = true :=
  ⟨unpackHints 5 15 76 [
      (22, 0x30044442555b5f7bc110184c4120fbd573061a0100a309cdacd31008f15948201cdaccf15f900288c40a55bbcf18d463004e4424b2b6f4bc067008665a6b1a63463b1118082298f8ceb6d3dd0184c412517dd750aac118102214d7d2768df83004e4424b2b6f4bc071100a3220f6d676505c100c8742ad2ae760f57100ca822af2b676538f5101630a0f6d5334f460100a30a0f6d53302e10100a30a0f6d53303d4100c8742ad2ae760e1c0104642a938bdb71d6a2014c40a55bbcf18d520104642a938bdb70d510000430a0f6ad330002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackHints 5 15 76 [
      (62, 0x2018e40a8bbc4f3b9a42300a75a671a6b0ce932014c40a55bbcf19c892014c40a55bbcf19cab10106512938bdb719120088662acf8cd35f2092014c40a55bbcf19d9f2014c40a55bbcf19da50104e532893c6f264f110146612934c5f7640510106512938bdb719712018650a977c533e3eb2300e55a833c6484d7e509882020fbd4f3629050ac8201cdaccf15f942018e40a8bbc4f3914b2014c40a55bbcf18d0b2014c40a55bbcf18d592300e55a833c6484d8f0104c33a095d6f2e4e610106512938bdb7763b2300e55a833c6484d942018650a977c533d0400004a712874cdb0849c01182b3a755a4f164e13009050acd7cd35e981100ca712d14cdb5e91b011c2b32713a575e4ec100c8612cf8cd75a76c1008871acd5ce3427440100a732671a6b083d2000466128b4c5f2048d0100a732671a6b083d401182b3a755a4f164e63009050acd7cd35d3eb100ca712d14cdb5e405011c2b32713a575e4f1100c8612cf8cd7599711008871acd5ce343bf1000c440a517b575057071010532c33ce885d615090c30255bbcb1e2902018a30a0fbd5330d5971010532c33ce885d639d995544457a0c077b62018a30a0fbd533324601844942e95b5f4dadb008c442a938bdb772092018a30a0fbd5331d9f2018a30a0fbd53332522018a30a0fbd5331da501a0440a937b577554101a0440a937b57753eb2300e55a833c6484dbf2300a75a671a6b0ce9c20154309cdbcd3117a50094c30249abcb185510008a30a0f6d533033e2300e55a833c6484dc52300a75a671a6b0cee10100e532833c64803cb2018e1190bbca34cdc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x10cc40a517dd754a7f0104c81ac95d5f2cb13010cc40a517dd755040010cc40a517dd7563eb008c82298f8ceb6bc1a00888341cd5d6761a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (41, 0x4d4735dda0341e56cc32014c40a55bbcf19b3a2014c40a55bbcf19b3f0104e532893c6f2644510146612934c5f7640810106512938bdb719932018650a977c533e3bb010ce129138d9b45cfd2014c40a55bbcf18c5a4d4735dda0341e56fd39dc714d560339a5369a010cc129117d2f24e0e010cc129117d2f24e3a01182b3a755a4f164e53009050acd7cd35d3e4100ca712d14cdb5e404011c2b32713a575e4f0100c8612cf8cd7599701008871acd5ce343bef04ce98d1e0129a5850d5090c30255bbcb1e1442018a309d7acd310aea2018a309d7acd310af8acce98d9e0129a5ed01201ca30a176d5333db59191010157abcad73ceaa4735dda0341e5704c201ca30a176d53331ed2018a309d7acd3116b8acce98d9e0129a5effd2018a309d7acd3116c901a0440a577b57553b50090a30213ab4af8412001c430a156ad3300ac2014e119176ca34ce339d4714dd60339a53a31010cc40a517dd7550aa010cc40a517dd75646e0104c33a095d6f2ccc2001c6201928a46b8034000714cd60339a50027)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0221
