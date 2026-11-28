module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0328

private def images : List Nat := [
  0x7026c22aa71a610320402494fa34483008a7466ca80c40090c7c553038468548d9214f6d2481440451d8620048a49ea8c04e300956266b9b28a2022243ce24180453a9164ccc1008a75248800c40090c93d51139860126aa452022046829af9500261153326ae800861220c5cdd4009c4654c95c2401115489933638061221523e4a6004e342a44cd8a10144645077d255838c024d235b65071804aa46b6818234264abd0a018489548f8a982048d06a0afa2a1271804aa46b6808254aa66c10e81802551d34918012914890f36380233a932262c50048955e43c54cac1020124a3bda2400d0aaa6e2308c5567103d023118aa4e207a04655004644537190a6008e98ab03214c01213155e642a8023a229b4c80104a954cf6a21282040251477b6061008a93da8a4e35710093356383804654d350900208d0aa9af4484e3008aa452c999c201150a351234002551d34919282040255477b450200cc451ea9094401a0c9a5d412080339538b2828180453a6965669a30808894f38906011909add50280464453719005008e88a6d3201040804928ef6818233a64ac10a01102339556c251a494403c4869db5941027808a3c6b25100f121a7010c2439548b25574a081340451c02200cc449ea80002332249b90a00046744936a140218488326b752ad941027808a38a0033aa89b08aac64a201e2434ed7d2481440451e0da49027808a3ce345100f121a7a464a201e2434e06ca0813c0451c11928807890d3808811a0cabd520104664954722040184872a9164aa2618049a9f1481c234264ab50a70986012aa8cd2c32880151127c5a29c0c0a91c9589c401988a455280a6e302a462575145c604c8c4ada692040a915178a04019ca4cd9490234511e919da691002431f1551510119414dc644cca20054435f104c467548d82140988d0a91af428ce200486424aa30ca2005443e331448033114929c0888cca126e42811119d424da851a040090c93d5414080339534b290349020548a7b44851006831f2a8912510103328f782ac30a682ae3003902355656c980ab8c29a0ab8c04a200d2625f50504674c8d82140a08d0991af42848200ce5522c90242332848b90a04846750916a146620402414f9555201194145c6438d04081522a4d70a8c302644c56a13080349c98d4483008a74a2ca40d24080e22a8d14006751136114662040239528544e200cc4524a8090c3008e54693,
  0x3810309156957390880339514b28c31002451f154c4a3008c44eae80282332249b90a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13120 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 3, 4, 2, 1, 0, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13121 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 1, 3, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13122 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 3, 4, 2, 1, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13123 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 3, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13124 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 3, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13125 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 1, 3, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13126 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 1, 3, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13127 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 3, 4, 2, 1, 0, 0, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13128 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 4, 2, 1, 0, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13129 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13130 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13131 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13132 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13133 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13134 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x190a7b0812b9010a0cc34b23010256f0812b88083db43214f0170c770a178a83c808426b31c102578078fb4830690416170e0826bb030d44810a0d4041702010b2d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13135 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x221fc6130fa40945a60444288222350060d1b88028fc3e1ea61d12f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13136 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13137 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0xa828e45415a8280cd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13138 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] 6 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13139 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 4, 2, 1, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13140 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 2, 0, 0, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x24311691883607282a0394c0f2298a890d97887282a8394c132096248fc48147a265e350b8d1a85c90eca0b034b1ce3931600107b28d829d46a170a330cce18956e8b97834586a382c3494)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13141 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 2, 0, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13142 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 4, 4, 2, 1, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x535147279eba954e6d09a72f253525d29a93094d4988a6a4c6535265280acf8d42e106619a04f3b47269be7134df3c94a5024a5283209d0e0f44cb866199a2c392f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13143 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13144 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 4, 2, 1, 0, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13145 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 4, 2, 1, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13146 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13147 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13148 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13149 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13150 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x5716662b8b3416c4968b2256e57166e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13151 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (46, 0x10e1dca870f69411180a088bf10a41088222fd409036a0482ed0240dc82230241117f21482090446068222ff429041a088c010240d88120ba3f059d1f07cb8f401487900373b802c9d069a8d241a067207d3390621c88c10e0353067207c3390619bc82c8d446466720793612971a88c90d2419c6920cf33903d19c81ecc803f46301b63180dc1844d20be16ec5c0b90)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13152 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x350fd71b08f58d24232692125350fd31c87e6d121f8a701a82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13153 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x71982eb80ad2d2702f0cb7e4958b470294f6253eae70df4f2852ae8fb2df921ba516a98871949c0dba4e06e540589e98871149c0c024e060922bcf69381c75343d62243f1978e3acb8619a6dacddb6136fd270324c8590f5522343591b811e0b54d57e1169bf12b444c1d78df0cba63b667ad22b353cf596fcdec8590263abd03153cd91a0d02c22cb5609962a4e0725270394be36945343d5a9a09a9407de4bc706d5e37ac27d5b8970c1eeba639e5c3082270da5d6eb5f4b75ae25ab949acdeac162d1b893819a49c0caa4e065d270346ae70c35738662b0dd55121f74aa33c9544170a9a0a0d4058a2a03a1e52a56728c2a45407de8701a974fab719c066cd386d2c96601a4d090824e062d310e5896403349c0c8a457ec92a1fee93818c489fd223c16991a0d088a0378),
      (9, 0x9664414b22beadd6c652cc5d8e543df49c0d82dd6c61227426a03ef0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13154 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13155 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13156 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13157 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x1ce23dee71246)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13158 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (54, 0x1f88822b75aa15bad4bad5caedf88827083ce95bad343c4fa096ae544fc4415831cba3f0dc61f86e24ea28ea5e3892c14c5012cb60cb75af55ab94bc0d647d26fca0fc362f0107b52243f06021504b75a987f9d7e2d5cab96ae592fc37157d85ea3a8a3c0e0353af9031b7b8ae83d0ea0dd451e67234b579956d1a8d340e469727234b6391a5d1c8d2dce46970890fb777a0b33c4f9edde82daef41747685a33a8a3d0e03538e902c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13159 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0328
