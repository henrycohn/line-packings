module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2278

private def images : List Nat := [
  0x8008a408d2a598e5de069d5c81008cb522f011476c902a59f1121479b08012257200cd5d60e8d1429d9883008e8c942b51883008e12215200d75cdcc610069d9c2442ab01a4f5090d2c69612ad3300914d58e40956818149b08e11804ac1c8532d301848aba0454aed0008a8184c7d112100ce428909d9941008c820caa59d330048b308e84954100cea288885993710029d98642a916008a71856a4910118049220a63ad5951428d9883008e0094c9190475a91100ce9a890ad98971a17200556c90a8b080aa66a119d771a57200506d10a95102b3d503008ca2880bbe4c30910a59028bd523008cab2d1100933bd48b28807c68c30912b4533011835d5c663935012035de46b3133011c35d606332b7100938bd484b880aceca11a0d64d35011c35de06b891271810a288c9b880ba6aa11a0d8cd35011835ddc67d102b45523008c8091471812b288c100cca208e9d95100914718128a88c62880bc68e30912628808cece30914628808da8e30912999d7200556c10a65237011477c902bc9f4121478b08033297100938bd48951f6121478b0804b0808cece3095412a93300978a58ea3e36121479b080408048d146732d381804addc25326912ad3300948a58e919d640810ab08a81804ad9c2532697008a8184cb51127a8808d2c8119934b0809c6ca119d5b9804ac1c2532698b0804ceca119d57a880bca8811991b88047c90662a91a8804bc10662a4f7a8808de88119937a880bd6481199161a162004eac90aa49f7011476c1028a880bbe8c3091233297100917c9488a8807de8c309128a8807da8c309127a880ade4c30910142f5200cb4cdcc13ad3200d54c58a7a880bd24c30910100cc9208e8d9541008a9b8c8a59911008ab38c89519102880abe4c30910028807c68c3091200804ac10662a4f819d6408159b08a12257300907d14ca28807de4c30910951027d9503008cb28807d24c30910028807d24c30910756cc1a66022a277d2f1011434cd86999d62004dac10a53275011c34de0671a162004dac90a5de0e1a6a023267b2a33011834d5c6ad9cc1a66022a27bd5cc1a66022a278b0809de88119cb8b0809d2c8119cb819d640813a308a6c1029d6c4019cb7008a81856a490d8008c408d2a59cb6c1029da84019cb9008c408d1a59cb85dcc1a6a022a677da33011434d5867c9026d6c401a0b33277100917d148619d620053ac10a8a880ade4e3090d7c902b51503008ca59f1011434cd8655a33011834d5c68091271817a288c8a880bd24e3090d100cc920968d14f055cc1a66022a27332371008fac9488d9c6951881008a619d420053b410a9d9c68d1881008a,
  0x1046442b69adaf3100265232bbd2b138c0855769a4ad100ce44aeaa45a53080475a70ab5691180475a748a56d11006442b2bbdab3384085572bb4a9010c2652369ad2f12080549f4bc4ed5104095df0ab4e91200485aae9ada7008c465232bbd2b3004475a748a56d1180e44af5595b1100c475a70ab5690104654af48a5ed01048652f279e2b00886442b69adaf008c4442b2bbdab1008833a76ab571000002b5077a8400104654af0ab5e9010c254af48a5ed4080485aae9ada7ab8044cee253227122b2718178a88cabc808de481198b200488d9526d1e7408048d2ce62a672004a9d9887d227342f3508154b88c610028cec642a8f33ad4408138b08a33ad5200536c10a40804bc24662a8fb3e33011434d58654675011834ddc633a752004dbc10a33a7640811a308a00914b308f3c55301154718576c910408047de8c9aa27408047d2cc9aa27408047ca8cb2a27342b72004d7c90a928408de867118933ab6408138b08a65677100913bd48ab8c08cec25118933a76200556c10a12254718178a88c01194408d19d9cb01194408d28d9cb510027de868224d51002ade467220d82040bd6466114f920407de866115182040ada466114f01152408d78d18e01154408d28d98e1221651012ab8cc12256610155c0ce01154820579b0ce01156820549b0ce0115282057a30ce12216510159b8cc0115482052b30ce90914718178a88cb99d4408138b08ab8912718158a88c051448bee233269049447d6e23322932040bd60e6115231002bc94c7221532040bc24e61154130c0bc68e41152130c08cece41154130c08da8e411529890e200d1bd18a999d640811a308aa008c408cb9d9d0130c0bce904114fa9a162004d7c90a4da33011835d5c64b275011c35de06a19d6408138b08aa99d6200536c10aa008a818567c90da008c408d19d9cba008c408d28d9cb0308a8cec2451e78090e200d3b518a7caf4121478b0806891481812b288e018486c24ab51e54d671011877d942710029d58642ad111804bca0a63aa930048b30909514fa5a29011835cdc6b3269011c35d60663aa9012035de469b2a9011c35de068da69011835d5c6322572004f8d14c33ab3100898d98a1008cbc0d34d5cb65a69011c35d6068c9427dea0321a50008a818547c90db4d31011877d14275533011878d9429d52b011c36de061008ebc8cc4d60b8d942acd883008e01191409533bed46008a818567d11268916818149a88e71a152004dbc90abd1f1121479b08033ad3100954c58a452f10094f3cd8441a16508159b88ca5a33129874b8804095481812b308e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (90, 0x218fc51f9338218fbe1f96a8218fbd2089ab1f933a1f933b0c92e308cee01ede481dace41627241cdcd51cde4816272308b2451cc4cd1dacdd098bba0890d41c91901b90e81a903c1990e81592e21592e31292dc18271b17272318271c1727241727251627260eace30eace41627250eacdc0eacdd14225814225714225914225a1422561592e714225b14225c14225d139e81119eb1119eaf1292de119eb210915b0f8d2a0eac850d197a0a22580c92e70a220a0ba2160a225a0ba2150a22590a225d0a225c0ba2120a22570a225b0a22090ba2140a2256098ba70890e70890df07a22f07a23107a23806a2310507d30480b603123b029e810192de009ead009eae009eaf009eb0009eb1009eb2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x46653545cd9944ca8d3d4b474336f03d4e8c42cd243d4d25390abb38070f3c07313c0732412f9d412f9b412f9c412f9e412fa6412fa4412fa5412f9f412fa7400a4e1586853f46f13ecda83ecda93d4b4d3c077d3b1ca93b1ca63b1caa3b1cac3a148f3a14933a14943b1ca43a149f390b0d38074b37ac6d3193cd2e94742e946e3193d43193d02e946736134a359c2f359c2d339c22339c20329c90339c24329c94329c920c933b34131f2e94640c931e339c16339c14329c8b339c18329c8f329c8d31940b3010e02f0b722e94822d0a212d0a222d0a242a80f329816429815e2c8b8d2c8b8e2b88d02a80f92981662800f924291224291124291327279826898925942225948925940c2429152594212594882429142429162394ab228103),
      (96, 0x5a53290c92f159d4fa5759810e8ea20e8ea30e8e9f0e8e930e8e9415871a15871b12870d54a3d554a3d154a3d90e8ea0158713589f4b589f4c5757ad56d0b40e8e5e0a250a0a250b0a250c0a24ca0a25070a25085535865535875535a90d16d70a25090c92f954a37854a37054a37254a37454a37b530ca95281e551bb0c50bf3550bf334fbb534ea0e43f458c3f458b1627094d2d964ab1161dad1f3613194aa7c14aaa4c4ca70c49e48849e48d49e3f949e3fb2730fc272a384b1aa93f45960c931849e48649e48b49e3f849e3fa272d822727834aa7c04aaa4b49e56f49e57249e56d49e5713d4be03d4bdc272a3648ca823d4b2727277f3d4e5f3d4e593d4cfd3d4cf73907e940084d4008543907e240084638068015869112867e47b6b2),
      (58, 0x51bae850bf0b50bf054fbb364ea0ce63289361383661383467265d67265e67265c24291924291765482d49e53a49e537654d4649e5346036b827318166acba400857654d9949e5356036b264b95451baf850bf2150bf1f4fbb444ea0d06328946293ee6138375f9c536138355f9c4f63289262942a6138335f9c826036b55f9c8124291a2394b22429182394ae5a533d5a533c1627275a53115a530b1dacd65ec6bf59d4fe5de0e85cd2445b1d4d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (95, 0x882b50882b51882b5287c2d86b1fe66b1fe84ea0e57cb9ac7cba7c86ad227d1b027cb7777cb8c585b7126cee7882677f2730fd4b1aaa8267b50c931777680a82676084641b8267be272d832727847cb7767cb8c481ee9274ed5983e5ba74ed5a48ca8382674827278081ee5480e69c77688a80e69d54afba54afbc54afc054afbd54afbf54afbe7f862c75cbaf7ee81416270f7cb9a97cb9ab7cba7a7d1b387cb7617cb7737b54447a6e8776e12b75d04e74e8f2272a400c933a3413207967410c931d78465177680476e12875c73874e8f52727972d0a372d0a382d0a397390737390c1720f097102b97102ba7102bb2b8ae8704e4654a9366967532727996fc64d6e926e6d45ff6ce4d46b14c76b14b954a9346ad3b26967cb686126)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x8d6cca82679986aceb99cac991db0097e24598db075b1d4e90d3450c92f491daf197e24407a26507a264139e8096e08b95d17b0d197b7ee6e80c92e694e4388d660e7ee7369364167ee73086acee16273575cbae7ee7051627327ee7147ee7187ee71992a69391db068951550d16d890d1ea0c92fb07a22e07a23007a23707a23407a22b0507db8f01b98d6f3182679a86acdb8e63ac8d71f674edf274eb3e5b1d4f8267b70c92f08d71f374ed4f54a3d354a3db589f4e74ea258cf55c75cbad7ee8171627387ee8227ee8277ee8288bc3468a6f8d8951520d16d97967370c92f854a37a54a37654a37d530cb05281e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (60, 0x882f1b882b4a882b4b882b4c6b1fe06b1fe19e44b19e44d29bc4986720bc6720bd6720bb27319766acb787c2ea87c2ed87c2f09fc1ea4ea0cf9e5e1f9e5e4b9e5dfc67266167266267266027319566acb674ea3b74ea4074ea439d66789cef536036b927318266acbb882b58882b5a882b5c87c2de6b1fed6b1ff04ea0d19bde419bde5e9bdddd74eafa74eac9882f1f882f11882f13882f159aa89a9aa89b9aa89d6036b76036b627319966acb566acb366acb0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] 5 18 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x882ef66b149b51a325882b3c882b3d6b1fda6b1fdb632ea8613a02613a01632ea7882eb1a2aa52632ea69aaeab9aaeac242f8d66acb451a33b882b39882b3a6b1fd76b1fd8a105cda0a70a73b1c2722d316e944a6b1449242f8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 9, 9, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 0, 9, 9, 7, 4, 0, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0xaaad14b9a34eaaace3a9cceca8dcd5b8271ca692e2b7a212b7a215b6197aa49eb0b5123bb41207b4120ab39207b21271b185f3b08665b08664af85faaaad11ae05bd1f933ead206cac8d941f9339ab87e7aaace4a9cee0a8de48a72724a692e3a52257a52259a52258a49eb1a39e81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 9, 7, 4, 0, 6, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 9, 7, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 10, 9, 7, 4, 0, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0xbe87e8bd884bbd8a45bd8a51bd8a5bbb076aba8787bd884abd8a44bd8a50bd8a5abb0769ba8785c009acbe87e7bb09c4bf2cf8bf0ebbbf2d14bf0ee4bb091cbf2d11bf0edfbb08b3be87e6be87eabe87e4bc8687bc8686bd8849bd884ebd884fba86b9ba86babe8b0cbe8b0ebe8b0bbd8a43bd8a4fbd8a59bc8741bc86c7bb0746bb076bba8786)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 9, 10, 9, 7, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0xd79341d09b33d6206bce2d49d59b9bd4155a91d9f2d41568ce274dcaa0b0d41560cb9349ce2076d21de8d31b81d21de9d31b7dd21de7d21de6cd1a73d21de0cb92ffd11bf5d11c00d11bf1d11bffd11bf0d0ad1acf6327cf6326cf632acf6329ce276ecd1a74ccc59ccb9300caa295caa29acaa292c99eb3c89e82c41931c79934c4193bc7993ac4193cc41938c69211c51215c3120ec41945c4194dc5121dc4193ec3121ac28633c18616)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 0, 9, 10, 9, 7, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0xd0ad1ce1b547e03ee8caa298d0ad1bdfee72de67e7caa297d0acefdde49adde49cdc2721db92e1caa2afcaa2b2caa2adc99eacc89e7fc186150a24b755353f553540caa29631936b359b86359b89339b7fdb92e062952d5f9d055f9d0025952525951e6295a35f9d2e5f9d2925959d2595966295de5f9d47da15e3c186140a21ead98d7cd89179d8915d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 0, 9, 10, 9, 7, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 10, 9, 7, 4, 0, 6, 4, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 10, 9, 7, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [10, 9, 7, 4, 0, 6, 4, 1] 10 510 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 4, 0, 6, 4, 1] 11 110 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 6, 4, 1] 10 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xd0ad17e4d059e4d05ae3a109e20739)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 4, 1] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 1, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 6, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 6, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 2, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 2, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xe78634e60635e58bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xe8f888)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xf09250ef8dfaee0635ed1251ec98dfeb9251ea1250e918df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xf18635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xf60dfaf51250f418dff3f5d1f298dfe79250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xfc9251fb8de9fa0de9f91251f88634f70634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xfd8635f50634f40bc5)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2278
