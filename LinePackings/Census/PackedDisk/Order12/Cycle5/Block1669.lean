module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1669

private def images : List Nat := [
  0x40952a00cd859c42014ca08d375a080104e332c99c68a301c241151a4ecc1010671191a5e4a008903224dbbe8a2301653a634d60620182519179560e0104c53ac99d606201867091585e4a01142430d584dd63008ea090d85a4a3004e811899de8a100c88114f95e8c300907090d95e8a0090451991a4ece0100c72a878c90210090419cbacecc100ca41191a4ece6101672a878c902000867090d8564a008c472991a5e482018aa090f95a06019c460951a5e48000823290f9468c040ce90089651421010451991a4ece000c46094f956082018613a0baa67600002400cb745840104a41991a4ece000023110d83e4a200c25390d956165100ca08d375a0810086729898de924080671191a5e4a3080e41193b468a008c44314f9469602882430d584dd6310107090d95e8a100c8542456d6ce008c4539899d6d092050a00cb759840008a139879a6b002848900cd851c4000c2541056d64e02050900cb751840100c908cb752083080e811899de8a030823290f946961180a41191a4ece018446214fa5e501100851a0dacece0204451991a4ece0008a132878a66e018024114f9468c00806711898d64a100d043aa55cecc30050722456de8a010025190d9560e118088114f95e8c20182438cb9561612012811477de8c20142430d584dd60104a919898de8e12ac03308984dd4011423510d83e56bcaaf3c14c2004800082430cb84dd4011823290f9469650ac0220cd83e5401810709056d64a201423510d83e56201823290f946960080a411878ce8e000823290d83e5400808811477d64c0088832a0dabef200044519898ce8e0004032889745920026f3c14c200480104a622477d6d00104c519c99d6d0011541221769df231002532714d6ce310025522f4cecc310025322f4cef41100662a917de4830048232d19aeae11804742ab6de4890914019d7595b030804442ad5cece110065224f6d6d0100cc22217aae6e300482328f8ae766008a11a17aa66e118047220b6d6d21180463a695d6d011804652295cece3100265a714aeae3100263a714aeb6a008a1221769df2038c2b32654c68a030c2b52254be4a310026522f4ae76138c0855692b6f211006552f17b6483080485aad5a66e1180484aeb6be88a09120119789dea03080a2a233be48008ce22a978a66ca2880b49e33b60802880a49e33b60811006522917b6f2acd23badc0341a53080483aad5a676118048224b6bef45008c1225779e340008a1221569df211006442af6ae76008cc22a577a6341100654ae97b6b053080b52233be4811804442ab6bef21180475a695b6b03080475a6d5a634100ce44af169575,
  0x40a40240d462dd620242430d682dd4011423491573616012823291673612011823291783e5450a80220d67361220146151938a5f720246129978a5f4201823291783e5400906041d3595b5129040519389df7122040495779db5019c2041156957300a003209463d522018812a5779e3420146131d59a636000440298989df20104672991a5e480118a15a878a66e6100aa090f95a0610086831c99de8a500823590f9468c1180882a4fbd1840184c71151a5e48118107224dbd1443081043acbacd84008c443151a4ece100ca2224fbb6b0510146090f95e06100c82424dbaeae0184ca114f95a086008e35a634c68a0204671191a5e4abd60f3c94c20048030867091585e4a01182438cb9561651012a090d859c614a803209163d56038c460951a5e480100a6090f956060100a9090d851c66100eb1a0bac9020008e332634c68a1008882a477de8c0184472991a5e483004e642a55de480104e32993b468801882539179560c2014e608d585e480104c32a91bbe480104a43291bcdc63008e6091585e4a3004e41193b468a100c87115585e4c10088519d3b468c00086609137560a0184453993b56080100c53a634d60650980220cf946962380c542a34de4650988a00cf95a04018825410da5e4e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0x9ce9c09b1f6154b4c15290604324c0432460432520431f60431301427ec0432ad0432c313b0ec044ee1044e9c09b25209b24614199609cdc309cd93044f2f13ce4f122fad09afac0c10440f09d40410d60f0b781100ae1089bd0410e30f0b770e008e0d4e4f0d30ec0b27f4042fac0c2fad0aa9060b199e09cf2f044d93044dc30acb4c09b2c309b2ad08808e07076e06861901124f0545c2044e1303c5c202876e028635011250000dfa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x9b24c1a8b780990d61210441a89d41c999e1ca7f41b99961ba7ec1a8b770990e31909bd17924f180619179250168dfa070635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x2b9a002ba9062bbc112a926818061a18061b2992551805f5201ca12827f4279458201c7c0431e626a70627a091279912201cab201c89044e9326caa925afad202fac2414860e007a0e008f0e0090230b0f2205f5219209201ca8201c851fc5eb1e87821d85a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xf0b122c8aeb0f08dd0f0aeb0f0b112c8b11)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x421147400ced400d53419af0401d993f92553e61043d8b773cf58a3b01423a90e33a8d5c39dfe53884003797722da7ec369dbb35849a34811c33813132f5c63180cf3000302f803f2e196d2d9996)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x5f46005e990e5519155d12565c12025b12683480905a861b43c94c591d6c4f16f158e95457598f5696e2551afa3d982b551af954845253049c52040651013b5081314f27a94e9dad4de9174c135843a07e4b49494a930b4983a74883634700d0460de445bc02440370438da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x400d50619687618ac5608001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x627889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x42114a400d08400d584239a3401da4401ca83a8d5e39dfe63797a336b2c3369dbd66040767833666040665f5bd640361634dc736cf2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x79cd7883e29382dd628172458053ea8069807f40257f402e7e996f7e99757e99637e996c79cdb779cd877d64ee7cc7287cc6067b12387b13077a999d79cdc478472778472b77e4ef76c6bd751d9e751c8571d3e174c5eb734af23ab2ad3a9db06de4037298e172934b71cb4c7092397092096405596f03c76e199e6dbbe96c4dc36c4d936b836b69198f6a640269199b6919896a69156919976845f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x8483ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x8f40288172438e46058dc0287e998c7e99988c198c7cc6057b12008c19988b998d8b9999751daf8ac5f28945f23a9daf8891ff8711ff86855269198d85c5f56919996845f5400d5d401dbc3a8d5d369dbc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x9e4a619d75bb9cf58f9bc6ae9a11449912ad56cae756a79d99127599126599125698115e9746b896032d9500d094ca7f94ca709303a992996c56bc05913be7908df7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xaa27abaa27efaa27edabca6daa4b13a91997a43c01a8cf45a7d38da60912a58de5a43c03750d3ea14be7a38a8fa14b4ea2538ea14b309602359603ada00df99f05bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xac1685ac0ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (28, 0xbd8c46bd8c09400c47bc0bc4401afbbb864eb98e29ba8636b98b25b350b2b20c46b8d0b1b70636ae0e29b6064eae20ebb59711b4809eb350b1b20c0965f5d2b1032ab0009eaf9afbaf8c47ae0b25ae1711ad002e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1669
