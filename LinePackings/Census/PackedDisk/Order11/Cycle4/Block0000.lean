module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0000

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g0 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0x104693148855f0b73010c27214c95600b74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x3a9a81008910a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x3004e411548cd94bc200082519914cdd00c6008c4621d35d610b6d20142622913be416790104a322156be52f82000001114f3a59910f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g17 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (12, 0x1882729934c6859862300a708d0ac916255010c2621d35d61592f00886431527c6928752018e151513a6765d901142622913be4344e6100e518489560624e008c4431d35c6828480090432a156be52ee520142622913be4168a20142622913be4346600082621513be400f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackHints 4 16 72 [
      (11, 0x1142a19914cdd12a930044729106d6528591180e4308a8ceb1b3000082621513be4032d100c4729934c680be850082a19914cdd2d8f01142622913be4166200082519914cdd02e48d26f1b12b300926c101046539106ce8286e01048640ce5ceb2edf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (29, 0x120c0811527d193a08010c2621527d602aa201102519948cdd2a63128044324f3c69651d8d5333b1ea1008817701840711934c54028b01048649513bea1550008c0711106c95004350880919106d5c5a7b50880919106d5c5a70120c0811527d191a7e010c2621527d600fb01200482a4d3be915b3010c2921506d5c0a7f01046539914ce9121f94102700cbab0826f301046539914ce92cb700102700cb8b08913b20048649513bea15aa010465324f4c690b7a12080819d55cd80f7601102519948cdd0ee901102519948cdd0f6f0080643a0d2ae6015e010c2522156cdc0ae201102a19915cdd0cf012080819d55cd8134b010465324f4c690b82200c2522156cdc0b82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x32040711938d142835130c071110ac950b2d100ce4520d2ae61a8984902700cbab0826bb11804729106d650b8711006431d35c680b81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 4 6 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x1046431527c690b92010c262150acdc0a7b12080519d59c580cea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (23, 0x1142432919b8d14e47cead3c14400911f941180c71110ac950b3103e4d3c14400910190100c4431d59c540be07c2ad3c94400911f9f7c2ad3c94400911fa151012608ceac110e830100a608ce9c1100947c2ad3c94400911f9d7c2ad3c94400911f9eabe6d3c14400911f96abe6d3c14400911f95abe0d3c94400911fa4abe0d3c94400911fa3abe0d3c94400911fa2ac9cd3c14400911f22abe0d3c94400911fa05100c9090fac0c13125100c9090fac0c1331ac9cd3c14400911f215100c9090fac0c132d00082329938bd000eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x24008a7b0d910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (59, 0x1046539934d61457a83a4660089aa8457a601048651513be433af201cc328488ceb784f550809090f6c0c5d39011c660951ac905a44a3a06600899a8456e9a3a06600899a8456e803a06600899a84055f01048651513be4165204e2c1b92b3009049a028809090f6c0c040f12804432913cdd79f2201d0518486d6474489d12e3b22a10088b032018e518489560624d2018e518489560624f1200492a8f3c59471774080a9a4b6a05883dacd2e3b22a10088b1101046539934d614dc10088e519126d6084b20088c329127c6984aa04d2e3b22a10080871028809090f6c0c05e52018a708d0ac91625c1200492a8f3c591ef61200492a8f3c59480701046a31514cdd2d8204e2c1b92b3009049b04e2c1b92b3009049c01046532914cdd123e0114271a156c91729aaa66e1c16d30098b2a0184a811d54cd871bf12806622912be47cd7550809090f6c0c5d1301142619d3ac115af830048241d55b65717b008ce411548cd94bc301142619d3ac115b08008064424d2adc017c0104862a913be432fe74080a9a4b6a05883c028809090f6c0c05e3acd2e3b22a10088b1001046532914cdd2cd80088c41a155cdc2fad0088a322156be52f85008065224f2b60074f028809090f6c0c05e1001025008c8b8d91622004862a913be415b6008048224d3bd500f62004862a913be415b82004862a913be4330001046532914cdd124420046532914cdd2cdf000805090f6c0c9184)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackHints 4 16 72 [
      (96, 0x3400274aab2b514c31010c2729938d104d5140a4a800cdab88494b2024a608ceac112a0040a4a800cdab88494c2018a708d0ac91433d010c2a29917c903a2601046532914cdd1b5e01046532914cdd3a3a3400274aab2b514c32010c262a917c902cfc0104692a8f4c590be60104692a8f4c590bc001046532914cdd1b6101046532914cdd3a3d1208054a8f6c0c47102024a608ceac110e6e01102532919b8d32f29d12e3b22a10088b02408c092a8f8b0972a58184093aab4b084c33011cc328488ceb686a9d12e3b22a10088b149d12e3b22a10088af49d22c1b92b300948e29d22c1b92b300948e1600c2a11517c9010a78184093aab4b084c343018470910ac955905128044524f3c59653440a4a800cdab88693b40a4a800cdab88690a80a48700cbab08173740a4a800cdab8869c960144708d0ac9114f90180274a0b2b5104e200a4a400cd8b88067d01a0e4004a9b0907fc0090a800cd9b88069200144608ce9c110091120048524d3bd516449d62c1b92b3009490204e2c1b92b30090499128044524f3c59657d408c092a8f8b09715f8184093aab4b084b7b30102711938d1459ca9d12e3b22a10088b01408c092a8f8b0971e7101c6411548cd9290430102711938d1459250104a331d34c6865828184093aab4b084b7c808c0aa24d7a891ac48184093aab4b084c3510144419d59c582903018027426b2b5104c90380434a0b1a580809008c042a4f8b090748000c2611517c9000b61200484aad3bd51549752130308a38d33a86000c29114f6c10003a1200484aad3bd5154a128044524f3c5965a6822b23080463d4813f008c08224d7a890160018027426b2b5104ca50880a224f6c0c65fa50a486008eac0d6f8750a486008eac0d6f8d50a486008eac0d6f8a74e150308a38d35067838043524b1a588943128044524f3c59658a40a505008cab8d38a71200654a8f2b60717150880a224f6c0c66492028c5090f9c0c2e4e0194224a156bd17ccd40a505008cab8d38a050a486008eac0d86770104a33a154cd879cb01a12209557b507cd9010c262a917c901b733400274aab2b514b7a80a8e4008a9b0d09c800a085008c9b8d056b010c262a917c9012581200484aad3bd515a1010c2a2a4f6c100b8b1200484aad3bd515a2128044524f3c5965a7010c2a2a4f6c100b9d50880a224f6c0c66d3010c262a917c901276),
      (1, 0x3400274aab2b5152b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (5, 0x10465524f4c590b8312080942ad5b8c15a312080942ad5b8c154b008064424d2adc016a01102932915b8d1349)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (21, 0x1046431548cdd1b7aac9ae3c14400911f25ac9ae3c14400911f280104642a557c590bb42018a708d0ac9115097d5b03c94400911faa951ae3c14400911f24049ae3c144009101871200434a156bd5154f000c26114f9c1000397c9b03d14400911fafa41ae3c94400911f31010c272991ac9012031200434a156bd515a8010c262a4fac100b89010c262a4fac100b9101046431548cdd126b7d1b03c94400911fabac9ae3c14400911f26000805090d8b8c911d20048329948be415b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackHints 4 16 72 [
      (32, 0x31002641d55c91306031002641d55c9140cc3100263a935c1128a0030c29114fac100abd038c261151ac901acf75206600899a8456ea11006541126d5c403a530809090fac0c3d96530809090fac0c3d88530809090fac0c3d94530809090fac0c3d8011804829127d193a2a30804831d54cd4306231002722156c95839a530809090fac0c5d1e530809090fac0c5d25530809090fac0c5d1b11006621527d608764530809090fac0c5d1830804831d54cd42d87028808090d9b8c005d1100643a155cd8123c100ce4520d2ae61a8830804732934c5428a111006522156cdc58fd530809090fac0c5cf41180442a557c59595611804722156c950fc411804a21d36c150a7e11804722156c950ba030804732934c5428a2100ce4424d2aea1b65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g37 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 5 30 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x928808090dab8c0cd4936ae3c14400911f29030c29114fac100ac5008ce4308a8ceb1b2f936ae3c14400911f2711804621d3ac150a86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g38 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0x104672910ac990b74010c29298fac100b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g39 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0000
