module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0878

private def images : List Nat := [
  0x452046746756c68f92880618486d5f28204b30091abe4a20186121b57c64812cc024e917a88061848a39b28204b30080228c2439b3a46ae6ca0812cc023e0da490259804009040198b8c9e0119444426dabeb06be4812cc020004408ce8ae6d955b07204b30080010466452b9b8023110e9adb58564f82880618480008233a295cda01188884d6dabe8d7ca0812cc020a08019d52ae6c011861220facd756be5040966012b17c944030c2445afa4902598047ce345100c3090d7c692409660120d7d24812cc024e2fa288061848a45f25100c309006be5040966010117c944030c2400466115493e296be33a204b300926be3440966012ad7c64812cc0256717a88061848a4e2f5100c309006be3240966010138bd44030c2400c2232935a62f40a0022a477d1802284664931a3848800cea95736008c119d34aeb00118811a0b9d5efab650409660100021848735738c1eda490259804abdb28204b300807b65040966010805184883db598002200cc5a62f7d1b28204b300802094893da78d08050910a9db373eb192880618480104a451ed3c66000806644a97a80003d44030c2441b57c902598040184822a517d5a0200c2441ed9adb27c68812cc02100a408ce8cead010485328e9c4e0008c0229af8a6081008a91df462880122153b66eac5ed9acc8100956ca0e409660100a208cc92634700c222a154be6d6be928204b3008e6d250409660122fac944030c2449f582880618480204022a077c9802004874ced8ac8051848736748900a119924c68ea3e2b9b0c40090230088751719b40401848736715be915cd862004820148119d1a4da02090a649d489c00118045360f4b88081848a2a4d9900e30914541a030a4822a8c8bc04040c24494f68aae019932a62aa32234cdc032ca030a0822a8c93c04038c24495068092122153b56e0384c3009242a20989860120853eae130c02490a8cea2618048214fa384c3009242a34989860120853c04708d09a5756baa26180492151009c0332654c54402a0811a8c74c00130c02410a79010121d53b66b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35120 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 2, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35121 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35122 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35123 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35124 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 2, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35125 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 4, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35126 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35127 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 2, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35128 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35129 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35130 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 4, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35131 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35132 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35133 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35134 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35135 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35136 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35137 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35138 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35139 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35140 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35141 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35142 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35143 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35144 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35145 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35146 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (34, 0x2815a72815b2260f721e1fb3240bac2200c9200c691e1fa91c0b3b1a00a509167e0d120a1316661316651700e71810121700f51500c413166811125a1316671112590913ba0f15610d0f8b0915c70d0a0a0b12b709166e09166d060053051208039121000933)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35147 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 4, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35148 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (7, 0x361f3a350a4e320036301f3c2f0f532c12f22b911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35149 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (23, 0x530edb500f5c500f2f4f1f203f00644c212d4b0ab7411f5c411f82480a1e442136411f59462500442135431f8e431f8f411f5b411f5a3f00573c00063c000a3a0b74390b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35150 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35151 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (7, 0x60230e5e0b395c00a35a252f5912055614ab55911e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35152 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (1, 0x63910d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35153 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35154 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35155 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (8, 0x6a0f546e1fa86d159664911b6a0e686920e8671675649118)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35156 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (21, 0x870f59870eda6a0f666e1f9c850ad1821a82810fc5781fa6761f9b3a0b90390b767f13483a0b887c1f997c1f977a0042781fa5761f9a740191721208709121)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35157 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35158 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (94, 0xb22305ab2070ab20bdb22306ab206fab20bcab20b3a823d6a72119a72125ac2304b01a989f207c9f20c3ab20b2ae1a6aa120d09f207d9f20c4a223239f2079a4252ea22324a120cea120cf9f207a9f207b9c01fa9b01b69b01b8ac22fbac22f7ac22f0ac22f59f20789f20809f20819f20c59f20c69f20c2ac22f6ab206bab20b9ab20b1a823d5a823d3a72116a72123a823d4a72118a72124a223219f2075a4252da22322a120cca120cd9f20769f20779c01f99c01f79b01b39c01f89b01b49b01b79b01b59423e69423da9423d99223cf8f2110991b6b9423e78f21149625409423e891212b9223d09223cb91212c8f21118f21128f21138f211f8c02148c02118b01bd8c02158c02128b01be8c02138b01bf8b01c0881b3c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35159 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 2, 1] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (56, 0xdb0f69db0ee5db0f83d62302d622fed92082d62303d622ffd92083d62300d5206cd520bad62301d622fcd92084d622fdd5206dd520bbd5206ed622f8d622f9d622f2d9207ed622fad622f3d9207fd622f4d5206ad520b8d223ccd223cdd223ced223c9d12115ce1f30ce1f2fc81faeca1f2ecc0b3ac600a4ca1f2aca1f2dca1f2bca1f2cc81facc81fadc6009dc50b3bc21fa9c100a5be1f23bd0037bb0a5fb91ff8b70059b50ab9)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0878
