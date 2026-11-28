module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0135

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5400 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5401 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5402 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5403 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5404 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5405 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5406 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5407 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 2, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5408 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 2, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5409 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 1, 1, 0, 0, 2, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5410 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5411 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 1, 0, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5412 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 2, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5413 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5414 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 1, 0, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0x10469314e442b0b73010c27215164aa0b74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5415 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 2, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5416 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5417 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 2 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x3a9a54080910a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5418 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x3004e4114da4674bc2000825198f8a6700c6008c4621d19aeb0b6d201426229389de16790104a32213ab5f2f82000001114d79d3910f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5419 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (12, 0x1882729959a6259862300a708c985656255010c2621d19aeb592f008864315593e328752018e1515289d365d9011426229389de344e6100e5185144aa624e008c4431d59ae228480090432a13ab5f2ee5201426229389de168a201426229389de3466000826215389de00f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5420 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 4 14 w = true :=
  ⟨unpackHints 4 16 72 [
      (11, 0x1142a198f8a6712a93004472913836b28591180e4309454671b30000826215389de032d100c4729959a620be850082a198f8a672d8f011426229389de1662000825198f8a6702e48d26f1b125598126c101046539158366286e01048640d472e72edf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5421 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5422 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5423 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5424 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (29, 0x120c08114d93e93a08010c26215193ea2aa2011025198fa4672a63128044325579e3651d8d5333b1e550808177018407118b9a62028b010486495489de1550008c07110b83650043508809190f836a5a7b508809190f836a5a70120c08114d93e91a7e010c26215193ea0fb01200482a5569df15b3010c29214f836a0a7f01046539958a67121f94102700c55d5826f301046539958a672cb700102700c55c58913b200486495489de15aa01046532557a630b7a12080819cdaae60f76011025198fa4670ee9011025198fa4670f6f0080643a126956015e010c25220fab660ae201102a198f8ae70cf012080819cdaae6134b01046532557a630b82200c25220fab660b82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5425 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x320407118b9c682835130c07110b85650b2d100ce4521269561a8984902700c55d5826bb1180472913836b0b8711006431d59ae20b81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5426 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 4 6 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x10464315593e30b92010c26214f85660a7b12080519cdace20cea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5427 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5428 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5429 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (23, 0x1142432878cdd14e47cead3c14920051f941180c7110b85650b3103e4d3c14920050190100c4431cbace20be07c2ad3c94920051f9f7c2ad3c94920051fa151012608c975610e830100a608c974e100947c2ad3c94920051f9d7c2ad3c94920051f9eabe6d3c14920051f96abe6d3c14920051f95abe0d3c94920051fa4abe0d3c94920051fa3abe0d3c94920051fa2ac9cd3c14920051f22abe0d3c94920051fa05100c909077d6013125100c909077d601331ac9cd3c14920051f215100c909077d60132d00082329899c5e00eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5430 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 3 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x24008753d9910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5431 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5432 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 2 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (59, 0x1046539919a6b457a83a46600834d5457a6010486515389de33af201cc328544467784f55080909077b605d39011c6609498d645a44a3a06600834cd456e9a3a06600834cd456e803a06600834cd4055f010486515389de165204e2c1b9255981049a02880909077b60040f128044328f89e779f2201d051853436a74489d12e3b22550808b032018e5185144aa624d2018e5185144aa624f1200492a8d79e3471774080a9a435b51883dacd2e3b22550808b1101046539919a6b4dc10088e51911936a84b20088c3291593e384aa04d2e3b2255080087102880909077b6005e52018a708c98565625c1200492a8d79e31ef61200492a8d79e3480701046a314f8a672d8204e2c1b9255981049b04e2c1b9255981049c010465328f8a67123e0114271a09ab65729aaa66e1c16569818b2a0184a811cdaa6671bf1280662293895e7cd755080909077b605d1301142619c99d615af830048241d3aadb717b008ce4114da4674bc301142619c99d615b08008064424f6956017c0104862a9389de32fe74080a9a435b51883c02880909077b6005e3acd2e3b22550808b10010465328f8a672cd80088c41a0faae62fad0088a32213ab5f2f850080652251795a074f02880909077b6005e10010250087645d91622004862a9389de15b6008048224b69df00f62004862a9389de15b82004862a9389de3300010465328f8a671244200465328f8a672cdf00080509077b609184)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5433 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5434 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 7 127 w = true :=
  ⟨unpackHints 4 16 72 [
      (96, 0x3400274aa9595b4c31010c2729899c684d5140a4a800c56d5c494b2024a608c975612a0040a4a800c56d5c494c2018a708c98565433d010c2a29898be43a26010465328f8a671b5e010465328f8a673a3a3400274aa9595b4c32010c262a898be42cfc0104692a8d7a630be60104692a8d7a630bc0010465328f8a671b61010465328f8a673a3d1208054a877b6047102024a608c975610e6e01102532878cdd32f29d12e3b22550808b02408c092a857c5972a58184093aa55a584c33011cc328544467686a9d12e3b22550808b149d12e3b22550808af49d22c1b925598148e29d22c1b925598148e1600c2a11498be410a78184093aa55a584c34301847090b85655905128044524d79e3653440a4a800c56d5c693b40a4a800c56d5c690a80a48700c55d58173740a4a800c56d5c69c960144708c9856514f90180274a09595b04e200a4a400c56c5c067d01a0e4004554d907fc0090a800c56cdc069200144608c974e10091120048524b69df16449d62c1b9255981490204e2c1b92559810499128044524d79e3657d408c092a857c59715f8184093aa55a584b7b301027118b9c6859ca9d12e3b22550808b01408c092a857c5971e7101c64114da4672904301027118b9c6859250104a331d59a6265828184093aa55a584b7c808c0aa2456bd51ac48184093aa55a584c3510144419cdace229030180274269595b04c90380434a0d58d20809008c042a457c590748000c2611498be400b61200484aab69df1549752130308851c73a86000c2911497b60003a1200484aab69df154a128044524d79e365a6822b23080b231e813f008c0822456bd501600180274269595b04ca50880a22477b6065fa50a486008775616f8750a486008775616f8d50a486008775616f8a74e150308851c75067838043524d58d28943128044524d79e3658a40a5050087655d38a71200654a91795a717150880a22477b6066492028c509077ce02e4e0194224a09ab5f7ccd40a5050087655d38a050a4860087756186770104a33a0daa6679cb01a1220949abda7cd9010c262a898be41b733400274aa9595b4b7a80a8e4008754d909c800a085008764dd056b010c262a898be412581200484aab69df15a1010c2a2a497b600b8b1200484aab69df15a2128044524d79e365a7010c2a2a497b600b9d50880a22477b6066d3010c262a898be41276),
      (1, 0x3400274aa9595b52b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5435 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 5 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (5, 0x10465524d7a630b8312080942a76adc15a312080942a76adc154b008064424f6956016a01102932878add1349)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5436 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (21, 0x10464314fa4671b7aac9ae3c14920051f25ac9ae3c14920051f280104642a4dabe30bb42018a708c9856515097d5b03c94920051faa951ae3c14920051f24049ae3c149200501871200434a0bab5f154f000c2611497ce000397c9b03d14920051fafa41ae3c94920051f31010c2729898d6412031200434a0bab5f15a8010c262a497d600b89010c262a497d600b91010464314fa467126b7d1b03c94920051fabac9ae3c14920051f2600080509076c5c911d2004832993a45e15b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5437 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5438 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 6 63 w = true :=
  ⟨unpackHints 4 16 72 [
      (32, 0x31002641c9aae5306031002641c9aae540cc3100263a899ae128a0030c2911497d600abd038c2611498d641acf75206600834cd456ea110065410f936a403a53080909077d603d9653080909077d603d8853080909077d603d9453080909077d603d80118048290d93e93a2a30804831cbaa663062310027220bab65839a53080909077d605d1e53080909077d605d2553080909077d605d1b110066215193ea876453080909077d605d1830804831cbaa662d8702880809076cdc005d1100643a0daae6123c100ce4521269561a88308047328b9a6228a1110065220fab6658fd53080909077d605cf41180442a4dabe35956118047220bab650fc411804a21cb9b610a7e118047220bab650ba0308047328b9a6228a2100ce4425469561b65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5439 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0] 5 30 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x92880809076d5c0cd4936ae3c14920051f29030c2911497d600ac5008ce4309454671b2f936ae3c14920051f2711804621cb9d610a86)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0135
