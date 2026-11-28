module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0897

private def images : List Nat := [
  0x340801224dabd4272880332a99c4d020048935f4548d1a284073089a9a325080e61126a0804549ed8204a7180465233480d1928407308902c4674ea56c102538c0232548a4d520048935f155120232331adc66240474ea35c0c6a880454a2f6a1e09d60a2184868a8e3008c9452ba82299b086129f103eb2510c243453510066553179aa4009106be4a3548012a4d7c52299006751698b19251002442af38a26011947a66b14c0672ea98b086a8804549ed8200f20048934f150a8c3008a93e2904944009106bce2890066512f929a28566e418045444d9d1c83008a14184019d55a666641020128f5484aa30c0249e988a6c200ceaad3115144019938a5e2538c0232914cd910115491de810aa4019d15cd2c14c06651eb8a48c81002448cea284861804549f1a090c3008a849f461a8a2004e8224c04674510c243d808ceaa218487d0d25100263910a9a4a2004c7220d352481020e22a26a2880131c890a66011958a56e01a4a2004c7220299006651317a8543008a9be29601e022a503b502148c022a357a58272880332698d0515100664d2fa40d4920407308a354024424d7a882451860120f5485101994925ea254d2820407308a01a504080e6114289804551e99b04861804541f2a199240804745548bc04552476a04b14e8e3020823262aadc60410460a84019924c5ea15080332497c140888cc950ab7218692880151c884660229f41a586338801220dac94c0566e30944441f101152a0d2c344159b0c25110e902346184a221d28808a7d06961a6c1a62ea008a3ac53ab8c08208c58a93718104118a9808c8d069719f301151a0d2c34413a38c25110d70a9361810411531522c301c822802945860390455050930c07208aa8a126180e4115114a8c301c82284e51006656698c1e022a541a5865440464a834b8d160d2fa480451c04a38c24414d98d897ca9101965582b37184c222111526b301c82300f0115090d2c301834be5001147882926184a221c2a80cc9412f512209d18612888700138b0c25110e12186011557c642430c022ab07ca2f32e7460d24040555b8c09208c0124c3091053a82449860128e541f10119498d2b34aa022a0e3b50250a9161012419c664902011d4546af20048934f1519944080474d5193c801228d3c5499808c8d06b719f201131a1daa13e0022a923b502012b38184c521e02566e3098a44048a30c023a0a900948b0c29290e,
  0xce9288015208689149b8c08288c122ac200d2839624518401a0e5ccce94102055845199251002a3910abc04546476a04244d8401950756af0115281da810912510068399412274610107196024eaf4094c3424f01151a1da810093ac102530ce40aad79812512099808e8d46b69902ab6060494473ea0226323b54270a93598104118e055703098444a62a456603904650135b8c261110a02716184a221ce34a08102ac229f50115281da810914618048494f12a6e30088a3231780899d0ed50a66a288013a0868a860119193d2b3540243a0d92882880cb9d12f610cc92840252297c52023a931ada63320810094929f232db58384022450ab880349ab489d3610068556913a6a200d0ab1314808c9d46b71a29011d3a8d6d3020d408d27556514184019d2aad228308033a4baa6290119498d6e34c0f8d1443090da01f19a886121a6649020129153e807c64a218486895371804a458912a2e30092a312299006651717a4cca284023a698c053ab4c04288e90aad798085120ca204022a713be54200488b5e7519d3608048556990aad81808511d2145f4428c02313101193a1dea11a4a200488368f80a7571808511883524a1020e2313101173a1dec119d3508048558970269ab08612a2691002451af8a812818486d1e559a44009546be293504022a517b502a180464df14acd21008a83ead434d3a284083889]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35880 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0xc3d64001710000b90)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35881 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 5, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35882 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 3, 0, 5, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35883 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 3, 0, 5, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35884 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 5, 0, 5, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35885 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 0, 5, 5, 5, 2, 1] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x309780184c0c081cf8040fae02073281039ec082410040f51)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35886 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 0, 5, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x2cafc21658050b2c04840b7b4285b8e0f33600996e383cb7b42066c00d580506abf083cb7c01ab0480a5478052a3382952c814a91a08270d0413860209c2c1042c4081fdf040fd28207e98104f980827cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35887 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 5, 5, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35888 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 5, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35889 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 5, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35890 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 4, 5, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35891 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 5, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35892 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 0, 5, 5, 5, 2, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35893 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 5, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35894 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35895 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 0, 5, 5, 5, 2, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35896 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35897 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 6, 5, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0x20851d90428cc82144c3d168c2106fb0d869908214743f1a351e8b490a82c007412a21d08d80e846d8742368303e9a3516971a8b4b0d45a846a2d4035169f1a8b4f0d869407011bc361a4a1b0d1e0d869145814983516b81980180cc00b06201f82a0a2717050d0b023445414802800331389730943cbc444262211b180f05280742944362d70181f3a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35898 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 6, 5, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (31, 0x15c669cba1b845719ed2d8c121403294ae3356500ca82c8cd995c6688a019525518cf2989ab14032989e186845090122848011424488a122245091022848791424388a121a4708bb22847a12c002c9a125c4b001324846312423488e11a24508de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35899 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 6, 5, 0, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (71, 0x18c35f4c619f0630cf731867c86c5c04362e001b17020d92fa86c97d0d643a8630d853186c398c3618c61a06630d0531868206c5c14362e081b17030d92fc06c97dc364bec6309763184bc18c25dcc612e66309723184ba06c5bb4362dd81b16ee0d92f486c97a0364bd4630d933186d418c36a8c61b526913a31f8bc998c3458c61a2a630d173184b418c25a8c612d263095f3184af18c2580ce4afe630d953186d598c3464362df0640e003186be18c33d8362dfe640e940d8b75990459cc61b24630d143186ca0fc5ea0c61a301b16f71505809802f149a162c5e0a5b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35900 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 5, 0, 5, 5, 5, 2, 1] 4 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0x8211864108c031847a0d869985415f0591a972b8d428a82bf06a2d3835169b1a8b560d45aac6a2d543516a91b0d260d868f46c348e3300023804d10b82870541484450aaa2285549142a988a154a450aa42285518cc0000dc11d06d0a1a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35901 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 5, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x30eda150589178297054162a591a9817055b9142aa08a154e470a4c1b0d338a82c44b2353a571a8c2c8d4e0a82c505c1570591a9e1705629d46a24e63618361b0a398d898b022ec500084450ac02285619142b088a1582450ac4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35902 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 6, 5, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35903 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 6, 5, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35904 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 6, 5, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35905 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 6, 5, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35906 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 5, 0, 5, 5, 5, 2, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35907 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x4607432282ed5105796882bcc441467a1c9e11005044802820401410a143874ec5c38762e1d3b170f2082b0d004f087e027d3e85d71ec39c40615b8782bf03b17099d8b850ec5c2c762e15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35908 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (51, 0x214301c0612420309250184919d8b69cec5b50762da33b16d01d8b684ec5b448822963b113a1d889c0ec44e27622733b11391d883cd462be87620f03b10791d883c4ec5b32762d983b11349d883b110431088218950901b28480c9424066a1203450901ba8481514240aa9f204a4d9030a70942d3640c09b20624105542008528fc038c991b774b80d6a5c06bd2823da820aa641048824c3fe52003408f0a92)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35909 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (46, 0xec539e7629d73b14e3af871b8841beebc25735d90172ec7dd1703494b60a40591e4e9d8a7394e7d62b53ea5581cb6ac8e9d16069929b28f04d9477a6ca3d13651dcae1f474d947eab87ca55a4d76ab148e5488f429cbad14e7be8030acf0185659d88938ec449476224b3b11269d88930ec41c4a5145c3b106f9d88384ec41c0a127f35093fa27c9f610411e8900191)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35910 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (70, 0x21a78810056b8802b5bc2929b1fe7261095579581be34015b8e00adc30620c38293274087e0a00ada90056d37f9a4abf05369f64ea8fb39367c2a40350e139e840a8f6547d7b2a3f3449631e83f18ce1b0c7a13f9b2c0ba4fa1748f31c9578028c3102dc9881278ef1a50768d283acf055d2c4fce7789c709f0037434f9aeaaeedd0d47699b4b34cda39c84164dd0d4871850f38575edbebda0dd0d456d094b3649cb5b27236d754a66a1c26b308129a66d10d336906892c73307e119c3626cc27d86581781f42e9d921bdcc703746205b831024ed8411bcc008d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35911 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x8bae514f107f276c4e60f336b9a1a8acd0d24672200f313b3d979bdacbcdee26e1fe134392c9986b24c4f5625e72cc9c4a1c539f54a9cfa514e7bb2ff3526539eea220af72583ea29c4b5e960f9926ca3b63508c32968fd441102ca9541254ab472968fb8a40fc2208a6910442b2a5514952ad6c9deae635042ca722b453925f4a95479462beb277ab78d40df29c8ab14e49731a839c8d4211ca5a3f22903c11a839b87b3edca5a3ea2903d71a820787b41349deae23504112436a3518afb48cebd64675ed128e0187b3ee482380a1ecfb4102de6081e1c47ddc42350420a72ebb539efc850b70d4a28cb1c6ee98d40dda9cba994e7bdd1a84628baf0da20a6dc1e66c40f336307991203cc89420668f1944008baf0f4520d9d105e94882bdd89470043d9f1a2107e90f67c5),
      (61, 0x1315b4ea92a22d1581e1104533525455a1b4bc29c8ac2a4a8bb1a81855391544ed7df676bef945607c9dafb74ed7db68ac0f3516935a8b49a50da5e6486d4f2436a5919d7c4ed60f276b0772f57e99a13a150da5d94e5d6f4e2716a6bf6aa9cba8a62b97e0f33690799b403cc89d105e93342abca2b03d220bd2276b0733b58389dac1a99c95f2949213482655a4132c28c7692902e8a0f336aa307f9d158f1c1e644d4563c1a1b4d9cf9848a8ac78d4563c0a1b4db505d12e82a6f53e41a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35912 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] 4 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (46, 0x2c213eb6110bfae2a9ad7ce2deb8aa515f40f6ae2aa2d7154e93893d0b037c1ad9f7a56cfbce0c40f905264a810fae22086f110437a8021af4010d820086c500435c8021adad92652709462b649930621f83f00eca502816a82d5905173eac8b57a209d61104eb2f4203640139a2009cd5a24b12f41f793f0138b1024dea82d42872304ab9096a1c85290e46b35416b8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35913 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 5, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35914 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 5, 0, 5, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x6ac020355f7c1aafc164273db213fa83cb7bc1ab047705476b82a3bd90877ae0a8c3705462b213f95c152c2e0a96370548bb82a465889c22c44e126b21ccb110cad88865ac44329622001b110015888002c44e09622705b11380d889c0ac44321622191b10ffe5887ff4d64fcb622148b110a4d88851ec43f95621fcbb10fe4d887e6ac43f37622788b113c4d889e0ac44f07622781b78ba75bc5c3ed8395e640e96b78ba45bc5c22d8395c640e95b78b905bc5c5ad83a726411862787ed93c3f689e20944f101f2788105bc5c689e20556f1751b78b8a5b072c0c81d2f6c1d3b3208ca13c3fbc9e21396b16b5b58b475a068e2cc1487681a5db3058d1342a3c9a162f660b19b213f993c2e92c44006641a523593f30846c66c44294211b77b10fe60846c5ac44f084f0bae),
      (42, 0x254aa040d58c03590e44a9544aead1766b21da952a8ddddea78d643ae0d5a5b06ad2e03569281ab4977568d5bab46b490da8a4675ef64214c3590151ac8130d6408e0d580706ac040355f8c1aafc96421b4b210f0040b78eead1726b27e80a16dfdcdc4a8d64faa0f335f079911d909e4c265b8a0f2dec0819a183562f8d650260d5803)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35915 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 0, 5, 5, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35916 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35917 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 5, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x17e2558bf12b25e4a7eaf253f77d2e4dbc952a5e8b6aaf45b53792a52)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35918 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 9, 7, 5, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x18a2305c9903864c82f72641679321ec0799b3e4ca5441e5be59137de0796d5018b9531c36198a23a0c51c92010a8340855338c16a7c511ad6247dd7123f17891f850214fd010a8330c44d18620ebc005b8e002aa300155d821f99c20d416089e1c0854a5800ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35919 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 9, 7, 5, 0, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0897
