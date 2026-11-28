module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0225

private def images : List Nat := [
  0x45204674ead8468f928803090d6d5f28204601151abe4a200c2435b57c6481180454e917a8803090da39b28204601140228c243a748b2ae6ca081180453e0da49023008a009040199193d4011944441b57cab06be481180450004408ce5cdb0955b072046011400104664573720023110e9b6b05564f828803090d0008233a2b9b5001188884db57aa8d7ca081180450a08019d55cd8401186122159add56be50408c022ab17c944018486c5afa49023008a7ce3451006121ad7c692408c022a0d7d2481180454e2fa28803090da45f251006121a06be50408c0228117c9440184868046611547c5336be33a2046011526be34408c022aad7c64811804556717a8803090da4e2f51006121a06be32408c0228138bd4401848680c2232934c5ea40a0022a4fa30c02284664a3472048800ceaae6c2008c119d35d6080118811a13abd4fab650408c0228002184872e71641eda49023008aabdb282046011407b650408c02288051848836b370002200cc4c5ea7d1b282046011402094893cf1a308050910ab66e33eb1928803090d0104a451e78cd80008066452f5100003d44018486c1b57c9023008a0184822a4fab600200c2441b35b9b27c688118045100a408ce9d5b0010485329389de0008c0229f14b2081008a93e8c32880122156cdc6ac5ed9acc2011356ca0e408c02280a208cc9468e400c222a157cda86be92820460114e6d250408c022a2fac944018486c9f5828803090d0204022a0f930c02004874db1598805184874e916100a119928d1c8a3e2b9b0c0120a230088752336a8040184874e2b63e915cd860090520148119d49b6002090a64a913bc0011804541e96388081848549b59900e3090a836a030a48229917d404040c2429ed98aae019934c544ab602449e75100030a08229927d404038c242a0d98092122156adc60384c3008854660989860110a7c6ae130c0221519cea261804429f1a384c3008854674989860110a7c404708d09aead43aa26180442a33009c0332698a88402a081198e9d400130c02214f89010121d56cd66]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9000 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9001 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9002 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9003 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 2, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9004 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9005 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9006 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 2, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9007 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9008 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9009 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 3, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9010 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9011 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9012 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9013 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9014 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9015 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9016 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9017 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9018 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9019 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9020 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9021 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9022 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9023 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9024 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9025 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (34, 0x2815a72815b2260f721f1fb3240bac2200c9200c691f1fa91c0b3b1a00a509167e0d120a1316661316651700e71810121700f51500c413166811125a1316671112590913ba0f15610d0f8b0915c70d0a0a0b12b709166e09166d060053051208039121000933)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9026 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 3, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9027 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (7, 0x361f3a350a4e320036301f3c2f0f532c12f22b911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9028 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (23, 0x530edb500f5c500f2f4f1f203f00644c212d4b0ab7411f5c411f82480a1e442136411f59462500442135431f8e431f8f411f5b411f5a3f00573c00063c000a3a0b74390b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9029 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9030 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (7, 0x60230e5e0b395c00a35a252f5912055614ab55911e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9031 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (1, 0x63910d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9032 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9033 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9034 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (8, 0x6a0f546e1fa86d159664911b6a0e686920e8671675649118)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9035 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (21, 0x870f59870eda6a0f666e1f9c850ad1821a82810fc5781fa6761f9b3a0b90390b767f13483a0b887c1f997c1f977a0042781fa5761f9a740191721208709121)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9036 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9037 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (94, 0xb22305ab2070ab20bdb22306ab206fab20bcab20b3a823d6a72119a72125ac2304b01a989f207c9f20c3ab20b2ae1a6aa120d09f207d9f20c4a223239f2079a4252ea22324a120cea120cf9f207a9f207b9c01fa9b01b69b01b8ac22fbac22f7ac22f0ac22f59f20789f20809f20819f20c59f20c69f20c2ac22f6ab206bab20b9ab20b1a823d5a823d3a72116a72123a823d4a72118a72124a223219f2075a4252da22322a120cca120cd9f20769f20779c01f99c01f79b01b39c01f89b01b49b01b79b01b59423e69423da9423d99223cf8f2110991b6b9423e78f21149625409423e891212b9223d09223cb91212c8f21118f21128f21138f211f8c02148c02118b01bd8c02158c02128b01be8c02138b01bf8b01c0881b3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9038 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (56, 0xdb0f69db0ee5db0f83d62302d622fed92082d62303d622ffd92083d62300d5206cd520bad62301d622fcd92084d622fdd5206dd520bbd5206ed622f8d622f9d622f2d9207ed622fad622f3d9207fd622f4d5206ad520b8d223ccd223cdd223ced223c9d12115ce1f30ce1f2fc81faeca1f2ecc0b3ac600a4ca1f2aca1f2dca1f2bca1f2cc81facc81fadc6009dc50b3bc21fa9c100a5be1f23bd0037bb0a5fb91ff8b70059b50ab9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9039 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 1, 1, 0] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0225
