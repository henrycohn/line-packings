module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0803

private def images : List Nat := [
  0x2019030917929f50189640950732b399eaa7c6c34b080530537101441a1748e6e5dea78b08048e6e5d6c78b080bb6491ae0fa1804010d3b284e8228d4284fbd24401a0d010d7a284e8224d201d3b298685523530558101641a4f20191a2ac674d23230099d9ca11a151214f91816612151014f91904652f122811bd188119d3010d1a284c7225722813b31c811a1553051bd10401a4f00895819c8532d3018979204e62a91230119d94e30914010d79284c7221523813ab150309161010d81a44552ef00893b38c85329148eb06aee79b880838d5610124095601053b31503228f010d3bd1ca1220d010d5b3a0a1224d201899bac255227010d3b31ca1221501051a314e322573be4a8de856a0401aeee9a6a56c0c01a6ac8cec55b8c0a285161012419d60091771a0aa49a501195819cab4d233be8a9c6c56a04002ad371188a44e303ac811a0c9d56504aec22a8883ce334a8a20050b21af1cece5a6a78b0809d52023ae71adb033988100959aa3758d306dea79b88035e040090b6c9f404a0e30914bb4ab15ea4019cd5cd3105aa8119d19acad1ae154ddcd91804332c2011499c5f4332c2011498d1f28a85361014419d712ac60118f8cd3505a2c22a7479c69356c2011499c5ed34ec2011498d1ed152c60118f8cd2b34a840090b6d9f135988100959aa2f90089bc1c2532a7628537101441a17b285161012419d503aaa23270ba46703a7651190aa46780089ad9c2532671214e30094b32331410c30095929f71514e30092b322933a0a20055921b71220c200d2bb9753410c20055929f71411571812511963424a20057a21af35a0a20055921af3490c20057a29f114a0c200d4bb969740d561012409568a85661012419d50285161012419d50522455a6d79c69b8089ac1c25326701853b309042a8f1215781814611d314917718145119171009ada0a11a4d00089ac1c2532673004dbc2445228f011578184ca224faa660232c33c5ea100cda2244742eb610099d9ca11a1510091a2146732d3142e4019cd5d53303ae811a13aacad1de154adcd91804336e0122857c66a336a0122457de2a9a8557101641a0d052e6122517b4ab046a233ae99acad728558101641a4d05a6a2322eaa467136e0342a55a66e04d2465a2b19df405e245526d79c6912ea033ac54ce2c136a0342c55cd2e9a8567101441a0d028537101441a0d008d1a2888732d31008fbc90662a91030937185452217]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 5 29 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x2ba800588000783)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 4, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (35, 0x656b48c1888184e6b2ed9545b00f4aa66394402b26a28a4a723085f5c0e5f911cbf24397f908dcaf10c2101f757c39556c72aae0d30bf193e9e2d851450ba5895beb12877a213f1022f8e845f1e08bf341f42e4307ee0552d308a99a0c104410939011b2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x7a4b9cf11ccde239a3baf18193e94e4d9b885f629fdcec1cbf2a7f797c72fcb1fddde1cbfceeae9d5d5d5739301f218436e099dc7dd611fdcd41caabc7f791c72aafb7acc61a6348327d3064fa5b6b9f66a5cb2d382ac5b0a33354f966a9fac478e588f223246c16267868fa6e18242023e9b95fb904bb3cb575960ad8ac947d37cb2a6015d3322ba0bf545132a7a4651f289288da04f605e9a82e92f678a4306f47d376893ee44a1e5a24fbb449f74893ef112829a250540c202e891a1912343a1036c12b7f2256fe04a1e60943ca109f8c213f14feec0045f243fbafe117c94fee89045f9d41a196834330308218610140aa5b4154b60feeb00454e536b9147b2c38eed629c8f8736b91a60f57cd4232830412),
      (19, 0x114b9499aa7e3246c088b2551165489a6cd92afbb872ca9087be60a4c59351478128d64a7245f1ab53c504878a092f142cdfdd153e2b33)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (33, 0x36b9f4987db348eb568ed0db354f547d374cd53da8480c4f46a747d37ecd53e27a35327b02a2ed9708fa6f2725b6954c9f2ed966553298bb65acdca569885672ef7ad9aa6c4ac7aa933e0f22e8b91f4dec736af66a9d45532f0aa66146f04c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0xc0a155a19397769f267e144e7da03d173f728cba65196edda7c7b700b39f679745cfebf9c737f3837669cd1dd4bde7da0fc952f55d327713346e05ce0ae992f899a2f02e6f574cbfc4cd3781743e04a7fc0a081a19387774c0e864e6dda7d79f8a435aeb0eff7b6d6bac7a98a434a6bf65196cca32eb94658f774c065196fdda7d5b700bb6e012e2f245d6bac5a98a4f4a6bc604a1bbf9c757f37a3674645fce0ed9a76b7773f4eecd4976d01d6bac9a985134a6c060472bd0c9dd93181b3f149e67245b8805d94666328cc664c605c680518bc90f0e0146046febf9c257b176eeee7f176cf2b880596e5a9edcb42db96a9b4d987594f82cf49655ce93b1e4135d17aeb29f0d5ccbe2edffb4f900ea22f953e4ac),
      (3, 0x1c0c4cb81898f03148)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 5, 4, 3, 1, 0] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 5, 4, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 3, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 4, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 3, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 4, 5, 4, 3, 1, 0] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x750bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 4, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 4, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 3, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 3, 0, 4, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 4, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 4, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 3, 0, 4, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0803
