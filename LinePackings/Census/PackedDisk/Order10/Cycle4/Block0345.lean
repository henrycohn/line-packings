module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0345

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13800 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13801 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13802 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13803 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13804 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13805 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackHints 4 14 65 [
      (3, 0x823298f4c67035004309487b61301aa810090534ef9430e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13806 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 1 w = true :=
  ⟨unpackHints 4 14 65 [
      (1, 0x540d6603089)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13807 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (8, 0x300447216d84a4e788c07208d8aa714a840311cc5a63201aa0208ca43db0989d00104861a2b74e5fb00443214d7ca32740023110e6ae71139e20110662e3278bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13808 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 3 w = true :=
  ⟨unpackHints 4 14 65 [
      (1, 0x1188c72573840d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13809 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (6, 0xce1020c2a66a0a5402184c525f2809cf12080540ed9b85fb2882049874c5dbc4c480120a69df297ec0208ca63d319c9cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13810 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (6, 0xc40098e4ae7093a0271810415b254543100ce441a55cc2a198402398b4c64274046011c85b61281a82200c873573880d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13811 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 6 w = true :=
  ⟨unpackHints 4 14 65 [
      (3, 0x823214d7ca30354043098a4be5001a824100a81db37030e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13812 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13813 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13814 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13815 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13816 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (4, 0x8c4649e98ae0530082519d14cdb2bd404128ce8a66d855e00004022d2c3b08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13817 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (27, 0xc4139905cd26914805304884de796824029824426f3cb460104c522277cc5ef180e111914cd7691c404188a8be4d132802098a444ef98be41200a819e56cc9b7900a609109bcf0bb404129868a5d397ba02094c3452e9cbe301142649c989c5ee9804709526c5368e8c01388a9a62d348e02304a93cf14cbde100c82324f8ae4ca0804419935c5e265400310487b60b68e0242810934af3d36f2018a119f3824176894c0224f2c4fb43480628467ce09168203088e44d706da452018a119f38245a300ce209116c9668e880509927262717c640304a93cf14cbe4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13818 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 30 w = true :=
  ⟨unpackHints 4 14 65 [
      (22, 0xc0111c89ae0d93be03098443e70580970100a119b172587b28041498f3c5371800a2304884de785b86009d042cad9547c50082931e78a6e2e88c04288f8b278f7c06130888be4b04f6230208235ea9c5263004e821656caa3ea8041498f3c537178023118e8a66b853a20194883cad9a3e151012119ed824dc30080508cf6c12c8e004028467b609666e201910734ab98537010465222f934579900a609109bcf0ba004119488be4d055a0000823356e4b094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13819 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13820 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (17, 0x3104e9357149a0840a0e0117361c3e020507008b9b0e1f0802219105b66f93408141c022e6c387d001142649c989c5e8080451a0f6cd2ada8c01408c5a66f575a02304a93cf14cbdc008c4441ed9ac5378048219d15cdb29e8040298e38d30e66600184463d315f31400082339ab8a598701c6032091acbcbf480509927262717a640304a93cf14cbe2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13821 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (27, 0xc4141cd5cd28f10805304884de796664029824426f3cb3c0104e629278c9528980e111914cd76920404188a8be4d13744030467417349aba50988011f381d2eb900a609109bcf0b9404131c64ae12d4a04030c2549f14da9f01142649c989c5eb98048094d7cd38fb4403288e8a66dd43e02304a93cf14cbe0008c4441ed9ac5f90048219d15cdb270000310487b60b68e4242810934af3d3742018a119f3824178094c0224f2c4fb43880628467ce09168801188a445f26aa1d2018a119f38245a480ce209116c9668ec80509927262717b440304a93cf14cbe6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13822 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13823 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackHints 4 14 65 [
      (27, 0x38d0600499a8a5a3480628467ce091f7c40314233e7048fc22300a938e34c2dbc1180549c71a616ddc80628467ce0937080110d042db27cc3d20150119b37244a3900c7184b922375998403a6a19e283a182549002362e3a0740114c1221379e16c308074d433c5074c8024188a8be4d5e080230c2549f14da9b6100e9a8678a0e9ab08074d433c5074dc4850212695e7a6d8e2020c50cf34247571a0c00933514b5c00ce209116c966a780242806745a5e4a0073006820ab1b2ff008c45222f934a528804440cd5ba630f048838045cd87074a0339801262a2b29e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13824 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13825 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (26, 0x80628467ce090aca402a023366e481162018a119f38247df8082331498c9e2f84480120e3b66b111c02090a61e3274bd412a48011b171d039808a609109bcf0b4df269e2a20048dd480011423362e4b1b41220e0117361c1d238d0600499a8a5b3806730024c545653a4029824426f3cb2f2014c1221379e170100c508cf9c120bb080628467ce09168a001980125ea2b0b440a0e0117361c3e0a0507008b9b0e1f3c06009cc2ae2965f80121c022e2c3b17b000462292f8358df45af3cd440091ba9c020110e3b62b63340034ef51002470d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13826 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13827 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (22, 0xa240466cdc91288c010ce9ac6989c7c50082849a77a64c6b00433a6b1a62720050438045cd870752e3400c9246b2d974008ca23a299b6a5530809b8c35c1172f0067088c8a66bb5720230467417349ab6141c8019935961d60048219d15cdbbc18024015061de564c80730c022a291f2a11410e0117361c3e980c2711498c9a40b4c2041cc2a66a0a440309c4526326948402050230ef9ae4480880522076cdc2f4e4d83d4249006dd6a00104a834ef4f1bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13828 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 62 w = true :=
  ⟨unpackHints 4 14 65 [
      (39, 0x91003a4b2b4f224448801d2595a7911e6011c2536714da31100883317193c4cf891003a4b2b4f2240046095279e29a11402304a93cf14dc5701182549e78a68423080928477a2070fc80130d04ae6fa10c400986825737cbe233a0c00933514b6bc04803a4b2b4f231cc0111d04ae6da06661011071573614881180e820ad92a29e404803a4b2b4f231840311107b66b38cc01190463e335ca8630082839ab9a55c4008a609109bcf2cb4024188a8be4d14f02010c8535f28dc6a300448216d93f5d7808c508cf9c122d0002401d0595a7e33a012808834af3f424000c4121ed82d989004a4008d8b8ecdfc04031423bd10668a0010c2535f14f31b300447412b9b650c80c2711498c9a2850061388a4c64d1d7020188883db358502809007496569e46280041320b4bcec668060384a2b629e5fa000886725716f1bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13829 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13830 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13831 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (5, 0x6009d042cad9547f00082429a77c788a80462298f4c67031880508cc9a62f055e40284664d3178af5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13832 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 3 w = true :=
  ⟨unpackHints 4 14 65 [
      (1, 0x403312b2f08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13833 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackHints 4 14 65 [
      (2, 0x1da91008b611c000069618045708c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13834 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (12, 0x1882439ab9c4d171180549c71a616dec043094c7a633b45c0110ce42db0949cc2018e30972446eb2808a119934c5e2be18403a6a19e283aca01188a43db0989c810088819ab7485f6900a119934c5e0af880508cc9a62f160e00104662d317b115)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13835 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (13, 0x22848934ef8c2be01142449a77c6152808a1224d3be30abcc01118e4ae7093902301d0415b25454200082331698bd8e80806221cd5ce20319402091269df195f0a01048934ef8cb0701142332698bc15280041214d3be3c740061388a4c64d28fea01048934ef8caf5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13836 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 14 w = true :=
  ⟨unpackHints 4 14 65 [
      (2, 0x41198a4be50139802090a61e3274bed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13837 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13838 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13839 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (44, 0x3384084da55a475b0086131534c5e2b88482025079dab052424100a944ef691991208054a277b42e980881494d3be30a484a01112835e7bc902400ca9322f2a3fc9b5e78a88012374f880a220cf6c267920061020e695696484050082441af3f336008c0429a57c7a2880460410b2b5fc909422024889ded38bc6708109b4ab4947c12006549917951efa844049113bda71755201048835e7b70c251808934af8e3e10304622a4f8a613da844049113bda71800c228467ce0905b824181092cad7c5373384084da55a4a3e8a003224a7b4a14980a01048835e7e66e02184c54d317829d028041220d79f91c0082329927c530ab480530467ce0905d00208ca649f14caf300004121cb69f84a008232a506bd30348482021379dab045a2410109bced5820701102549a77c611a0002311506bd3c3b404309528a5ed018c6708109b4ab4947f00880441e76ad88a89040426f3b560c380411952835e981aa40184a9452f680d4)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0345
