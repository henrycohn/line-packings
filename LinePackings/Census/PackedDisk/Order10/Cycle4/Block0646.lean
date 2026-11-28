module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0646

private def images : List Nat := [
  0x9109bda751004545f23b5029c102010cc53df240804331512004893e0d3aa717a880408cc93e2a2018612004549f11a5860118f8cc6959a717b080408cb0114f8cc6961a71510023390d51002441d369df3820403308a1008a84de76a1f2510023410d9c144008ce4348033a7158d2c8204022a4f3b5f250804645277c1020119251df240804645475100243e4d3c6336a840338891008a8cde76a26f6a840340892004883e6d3a8801221369dea34daa1020e22592508047452782880121d369cd2510027410d34da81020e228d2510026391034e08101cc22a481008a8bced7808a8cc676a0d0510029390d80d6c748064159040804749479804883cad3a8d1510029390d7808a84c676a00b9c0c26110f04e2e30944434535b8c08208c02e6e30984440138b0c25110e12e6e3020823011930c25110e1466c301c82285371006441ab14d840191072c119288c3392314e060114c7262023a6938d6d54e2c201023384c200ce4426b83db240966010d250804731319100243d6d3c662011915a4ef728402321349cd250804839895464c20102339a0122512bcea7100664d1058cd3610028214f91002545af3a6620114f4c4ed4808c9c4677a8099b08e11a0b6804a944af3a5881008a74e27710024417369e04009125b5e76466a201c6120d2408047315114dc60110a6444a200cc74e2932880121d0935cc2004a44a27138c0231528a44e3008c9452b3204022a717b444019915a5f2100ce9aca98b0c4009105b66f628801221279c4c3008a849e91100674dab4c40e2326989c6b31002549af8a671610023214f1100684ded5a40c22a5143ce31100664d698bc0233a6b495b0308045452f9b6337b54241804610024417379df19b5424180411804549af8a4081008a645e71308033a135a410408ce64d65310024496d7c4136115143ce38a66c201423380e30910549a5310025490d7c408119d36456530804549317b4c2011504be6d6be7040966010460119253e299be0a20102332498b080508ce8808c9a4e35b81151193339238be4a201861224f40804331517c64a201023300f4080433151008d09ad256bdf38a8806184892880120ce8340a2004833a0d,
  0x464a291adc68c942011cc49e3240804731477a8801221269e2c2004a449e78cd84008c853c8012a4f69e29011538bced409020114f89db29a62e20142335840095193ce950804646693bd020114f9c4ed011914cc6b71a2a1008c74d277a0402299389c8012a5179d2c20048945af3aa514b0807184a1008c9c5277a88012a516bce92004a93e0d3a6698b080508ce8c942010ce624025367179d244c64c2014233a3371804129897c66a201861222f92880408cc7a880120d09344022a4f89da82004893da78a9f25080433131]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25840 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25841 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] 5 19 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x1738c82d2a085658a8acf4114996e267c24485410688d60793fc235d5046bd70688d71092a41e19e81864d830c9e0619440c3280140ca0706350d11b01a23643240c0580730a38c8137c242065b83ca000618600a064406441030c3101910a0a0648140c98231e0038acc0526b80644200719b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25842 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 4, 0, 4, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25843 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 4, 5, 5, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25844 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x4a738c94875126a0623d37445a880855b0105b0e1e8aa83e0ac07a2a881c5681d135238631c6e4690d18841a310434620c660a98c31c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25845 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x2b2aa8b275e929ce52521d84f429cac60011e9d827985a562a748f5be13cc2f290a1e521434a80660f82b5290a183a26b8a24cc8d16dc2798524f30c4660c91340af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25846 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25847 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x2b27c456757129ce42521d649a800565c611e9d22ed35e2b3fbc8f5bb9769b01e8aac3d1554a80650f82b11e8aa43a26aca24b90d16e01a2dbc345b7c660c196c505)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25848 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0xc005d0acb13159e7c5124b0a273f97c9d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25849 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 0, 4, 5, 5, 5, 4, 1] 5 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x18c553)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25850 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 4, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25851 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 0, 4, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (66, 0x110baa21cc9e43993679a45cef4d11caa3832162a642c4cc858a1e6a1739547480a6ed095102029ba3a181a7d4de0e548b9ca91a395232642e3d054d7a029d23217186f6174dec2d990b8d36185a80a760be6001ac87f3f38925f300cd864f19cc473398905f2fe8c6cf198dce031b9c67d4ddcc6e7098dce437b0c2637394f4c6f99cc4a3cd26277a644e54f91caa2638540c743024e548a1ca9183854006f6188d88539ac861349a4c673124c84fa1909f13213e4642aa8c8555990aad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25852 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 4, 5, 5, 5, 4, 1] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (56, 0x4399441373392ce64a59cce361944984b012c859a590bb349a4e885eb90e650251b3509bafa643d04c879f190f3f4a36501375ed28d8724eb603a18188e480d23068a460d0321fe282a6c1015bb990fef4723ee8e4810c87f81b0c2f4056f85f2a74d64401f90752f95486c3258ce87717ca99319cd0634390c687518d0c431a1cc6343acc686298d0ec3f20f863439cc8758190eae321d5e8c3af51875da28d2d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25853 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 5, 5, 5, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25854 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25855 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 4, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25856 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 7, 5, 0, 4, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (36, 0x5a8c6ab822116c4d72d89aa5b1356b51b0560469ad89a95a92d4b0234964c63ab49a95811a2af23495e469aa86c1569356ad26a95a4d71ac884550c6aa81599502b3a944dc540ad0a604f14427c29452d510aa2a003854a29f2885525001c49f143138050a6c0b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25857 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 7, 5, 0, 4, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0x18233d2e0885439862c45ced8cb6fb047105811aac6620d825b9304b745d11b28730c18cb693198405c1104c45dd1864fab04789609fb6c13f7574495af94605f28c6ba25c57a4bcae8998)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25858 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 7, 5, 0, 4, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25859 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 5, 0, 4, 5, 5, 5, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (15, 0xa514b9442aa2800e7528a7ea215554007427c50d4e01489b02c54a2a02885565001d29f143d38052a6c0bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25860 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 5, 0, 4, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25861 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 4, 5, 5, 5, 4, 1] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25862 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 5, 4, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25863 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25864 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 0, 0, 5, 5, 5, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x1924cd371a096d1106da2215b44423249736c2e74d85cf1b0b9db389aa6a11c2d62351ac46ab588d36b11a4d62345a8483324999682db8d330a5a6618b389ae6492e4d05b81a0b6f3416df671356d06211a0c41341883671352cc631d9646932492c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25865 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 0, 5, 5, 5, 5, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (29, 0x39068b708e22e11c3dc238837c6c17096eae12dc5c25b937c96a749352cb234dc25bb384b737096e8e21b05d24d5ba49aa74935ce72211c846b3908d77211b0e42365c431ab8466b708cf6e119e5c233d37c635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25866 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 0, 5, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25867 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 5, 5, 5, 4, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25868 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25869 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 5, 5, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25870 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25871 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 0, 5, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0xf10659e20c3bc4157758682eb0cfdd6198bac33e758660ef0ff1d842f3ac340)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25872 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 0, 5, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25873 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 6, 0, 5, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25874 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 0, 6, 0, 5, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x8d5235041c3e28f084929af88adbd1961762eb9e3d03319118572230b644614b9c87f73910708055de65843ccb7f7993d30b311e0833cc0cb8090d39d14677e3551c410b768ed36d147256254ddc10b758a3c2f12a6ea22c4247d3787b91c2f40cfa3b4e7451c968d5233041c4628f0c44a9d288adc119616e2eb9d3d033f8a356912a76222b6e439c4986b41308061de6584bccb807993d50b31220833dbe0b807c171cf82e3dfe345be0b8b7c1718fa25c9f05c6be89737a0683072ffa0e6003e8999839806fa266a100cb3ccbba799441072fea08335bf0a207e13d4fc27a5a664dbfc8d8819774fc2e01f85bfc017547f91aef82c25f85843e0b157f91acfc1bc5f0589be892c7c1628f72419e81a03ccb29),
      (28, 0x9817fd276ad1a6615c0cb8b93bc312778424ef0bc9de0f9741aeec0ff1e6378c0cb8e93b92d14677a5b4d1410b7393b92b14722e3551d410b718a3c1f2aa88222c414a0c0d6591a8f40cc24ecefc9d9de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25875 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 0, 6, 0, 5, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25876 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 6, 0, 5, 5, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25877 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 6, 0, 5, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (47, 0x130300e82e24b6887f81971b3e616e7cc2ecf13789d981b032c52606004869d869985b032e32434e94b69af90d37539a88206589c0cb8f9bd23337a46a6f48bc10b7490d37737a8ea6f50bc10b7288b106cb23566f51c4929a28d522f041c4222b6fc5d73b911862e722160658acd575491193722327a0833d4c0bfa99189132311da664f3fc8d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25878 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 6, 0, 5, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25879 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 0, 5, 5, 5, 5, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0646
