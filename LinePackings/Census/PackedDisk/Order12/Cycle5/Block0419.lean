module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0419

private def images : List Nat := [
  0x954488580b71984102f0412b253ced050467588d8224ab02ae30a70434ab9194400acd441f404c488500b7198433ac81028c22a3233ac81024c22a3500914612f253cf161011a592674d630114e30ab04367633aa40094d442d233ac40095044a8c1220e302ca2329333aa40094d442f21224e302ca2323533ac81024c22a9033ac81020c22a550114e30ad2441b501148119d465a70121c40195464af001148119d265236121c401956652320119240ace341751220a2028e332d21220a202ce332740115040acc33a751220a2024e332971220a2028e332776008e30aca442b33c6747d9496100230053612e8551f11180d942e47552b30051612e854aaf1180d442a475a6b1180b83aa465a6901853b3968855a56009030aca449f5100d4512ee64d31331c201116552323ce2cad94f408043c5f69d14d40804819c81028c22ad271a040094d44af471a0400952452cc40950302cc23a759522255809611c6322440098f5523641a0a1028e232770118812a93b44ef951e245811511867009030aaa44aed03ac2341149acad9008811a0c75aab619c40095044af48090e302ca2329341a0a102ce232b31ce374d58f510061a6775d5d161006819c81024c22a971a636acd8f510061009781aac74d2b3009240aec5522f300557126a65a296d22245813511c67de625500961206b10099b222551e702ace2327489c6941a0a102ce2327465a202284fa2246ba04fa2a2023267a204fb2a202326769a08102ce22a74490157326255a2789013b312675563990156392685d63a1011b312674d6369a081028e22a7789017a29e2449a7041a2349057d2ca142a0338899b2ca342e01208f92a8c12a66011c965ab0332820110f54af015aa0338899b22a142e033889ab26a12a60230c9abaf0a8950302cc2393349013b3222551e704d24655c35de0615a60230c9ab970051a2448c55c2ee122860119155a6e122460118f5523612ac6011d164d35b10136392685563610157412695d63919c81028c22a3795e2255009611c603ac811a5582cad61013b392685563142e40198b755330090c22ad2a3cf1019c81028c22a32019c81024c22a3501011a312674d6301013639268556313a6033091b2a88122460119455a2eb1011a29e2449a795de24501151186049e2450115118612240228d7a322e332c201114549f0a1017929e2441a7142a033893b312a92057a29e02322761a0400952451f6100d2412ec5522f1009041aac75a6b100d45122e65a6971009ab26255a27a809030aea449ed9901662a22451e78009230aea451eda890e302ca232330009030aaa449ed1009571a6a65a29,
  0x83804658d450912b3a0600ab2434aba5c0464c4b71a081aea9bba602322783a4600af4434ab854d2bb40f40944040ceb4c834b28a050ceb4c456a20ab50489340b819c4a5c489340b819c40384685c8d9228a0404895c877aa8c050489340b819c448ed3ab220229e71208033251a29f71208033953b3234011023414dbc9f40110233a4bbc1b4120c023215b397258e75b39202322748e93b3220229e748e75b3220229e73384022a17921b510208954c55bacc1010a954c56c2ce91802451d1511964180255213611d61288033a93b31312284033a55821b7628047545781a480118a121d1b4cf5b365440a04019cb34080129d7a313374004658d450912230c0121d7941750190255251bbcad1288034195b3933ac0d2bb40f40944b280464c5571a08a58489340b819c4101c6856c55cd2cbd0489340b819c481880129d3b31350194245091b326e128c023915b41b2ba5d56120201a4b0104a658cfa225034802451d1511961480685949711943200255213611d65088033ac99b2345580464c5571a08530047545781a483404023113b29f45010234ac57d22cbc292301aa121e5019d0954834b2ca5088034189aba76120c023213b397534002449d451196140067591461152010c24418baba76858d2ab40f409440094444ac77d22c0114cb444fa2246101c6656055de48301c4656035de4848eabbba602322703046754978224a00e69ab220229e7128046591571a12408c023a4bbc1b41200685953711941020675d056ca8a30102552056caee0104aa5ccd9220e808c0232c9ab9724184023251a29f78184022a4fa21b710144651077caf00184022a0f921b50280464c5571a08008c02390bac1b210104552076caee008c023209ab9722014cb444fa224620154bbc4d92206011c6855834ceca010ccb4c557220a0184885c8f92a8c2018ab4dc34d606010ceb544d8224a50994bcc09712060104685d4f9228c0088eb4d478b2880188cb444fa2a48010c2449cbbc2ac01142459c79b2b050914bbc0d91a040184aa5e056a24e201ccb544b81a4820194bcc4b71a0801142451878da6e3004885c8f92a8c100ceb4c898b28a2004aa5ccd9220e000467548d8224a010489598b819d43020eb54456a24a1014895c878b28e010467594d8225410110b54877aa4c0088a95cc98b28e00806851497119200048854877aa4c0000464c4b71a08abc489580b81984011c811ad164d751224a2028e33237012d040a8c339737d4489580b81984331020120f54ab6550046585371a086194400a90449f7702f030ab2434ab80ace3028a2313398ace3028a23131121860128f54a36,
  0x12080339559b2360098455a678a6ae1408033117a29f204446654977224a04c4675c8d8228a13c069594981194130c02410bbc9f4128c023a49bc1b41488033949ab236044046544b71a48544046545771a48b44046544b71a48b4448a340b919c448ef59b960341a52028cb45433be4848eb3b3960341a52014cb46833be482028ab46433bda8b500464c4b71a08102468350b2bef43010253e512b6b6101068364b2bef40098674ec54c68a89e93b29e0121a50104aa5ccf6a250801c4626a71aef2849c6012b66246b5018474ec33c688019d0b4c834b28ab41c6012746246b038d0b54456a24a0088aa4dc74b2d03384022a51a21b7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x1a30308e8d7107de2763551311aa8a18d181b47de21e3de3ab1e6cba0edb7c436b3c8334977102cf687d88d4746baa129b011c9b888e0e30c1557163742e90555ba82aae104fc9da36f25a1aa6c88d1759863331404c02a19a4c788167bc6484703196e4025e9a82aadbc5e9d9030dcb51799150ba50e05b4ccc2c20821598bc0a8eaa83c5eae1e2f5614d4ff09f8ed851cebe27e441137227096a0b0487c60238cbd1143fc8873b944364ae2059ee0fb11a078d6643bc6121cbc620ce4ed86d67b03450a419c9df0c00f205c06fc2c07381504560a05cd84e29ac233862129b3708ce1804205741f16040e145206c989030919c1654580a9c770484dc0231ae80e8be606e60c019cb7814c7b00a63ea0530e5029868812c3ac06730402ad4f0156a700ab53402052e008b23),
      (75, 0x16526a8914e6e51e31e2ca4d59229cc49ed0ba5523752211191649e48b295c2119c1726cf1793678c0b038fa48a71127b491926515c9341205761942bb0ca95957fcacac005523d22a51250e8d7507074f653af8910e6e414ba3248849ba1de3070ef1831478c80a1d31a1b6cc027b4c510a9fd482d18e4e4de308ce0e046706c9b3c6e0e144105987692651189859b44c2cea261690930b3b09742024aa02324cfe090590dc81c82a4565c924539a11da4d88c3bb245663122111a90c675085962a4163af20749281b983c81c82e06e60d1f78848edb53836b3981f62331d1ae70e0e3087f7e823b6a24)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (17, 0x60997831097298743c4aa46f244222c3053c91826600b435b25a2cf82fed9994bbd5cbd247c5a1ad22ee9ad17240bcb61bc45a2d14)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (57, 0x6f1f17370f641b45230d20bee6f1f16370f631e48cbcf04434779902368a139d926242338646905f63a8f681d27b3ce7281c729ec7384fa31c67b40e13e326f1f19370f639b45038d90bf26b05a03542d01a417e4ce0d7264068733042718c1fa8d15a2865891c344772198293cc6161c6608493183f31a2b3e0d11d76660a433185861962710ce0d7464068633042798c1f90d15a226588b334476f99c1e18cb0ed6660a5932c3a31901b1cc80e82630b0b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 6, 6, 4, 1, 0, 1, 0] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 4, 1, 0, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 6, 6, 4, 1, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 1, 6, 6, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 1, 6, 6, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 6, 6, 4, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 6, 6, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 6, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 6, 6, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 6, 6, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 6, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 6, 6, 4, 1, 0, 1, 0] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 6, 4, 1, 0, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 7, 6, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (45, 0x871aaf438d5821c6ab90e3594871acb438d56a1c6b350e3598871ace3f89ef1fc59f109281c86190242e4c4a12509d09291884947c3f89ee1fc4f68fe27b27f13333f89991fc5a8cfe2d447f16a1419101a0c88110544347f13db40cf65a067b29033d8e819ec640cf642067b25010d1a7f167b3f8b3c9fc59e8fe2cf07e068a3ec4559f07b40f73d9e7a00d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 7, 6, 4, 1, 0, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x8b1ac94542eca241c69110d0088870f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 6, 4, 1, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x14561caa2ce4c5520152a46629509b38a7f587537adfa979831498d74a3f0ee515e982859479408be69f4e1d48c583a7b73f13ae4889c53cc4de00e26a6585339c2098c5da4b8929a591bd92b0100941ad249e9ad24b92a1232dd49098d747c91f2380fc91b0ab48c8025)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x70f112b83db05b8bda4dfe6f96f35bfb6d51f5baec58dad57c6d6abdb7151d1b6a8e2dad57a6cd4a1360f8f9ae49e0d63d6c66660bb2f6f49abd522ccaa9665e1d3b2f6f19999810cbdbfa65ee06357aa49995502cbc3cd65e1f53353899897786b753a366a6f6b332f0d999760d4d4c569e9cbb49da4da2a98ebb8950685fda33d626d9de37acd4f0b6699413332dc597b704cbdbb165391c32777f590ee78c755e2632ef0b1912798b1b60c4bbc46186e7aba0ee98414dcc1d56660eab2307559d83aacac08a2b57412eac4ae116d9636bf661f5f45c02c4ae157bd2b6b754cf5e72e32ee25595d0776ba81465ce8332e3a381624d46b7540647facaa9b19016d4ffcb568e75a236c2c1254567505cb2687e5895c32c09c3960955caf020f5741dbab6136d581406ab82a8),
      (31, 0x3c13a39e063bef299bf794dafbc4222de0996eefad5a77c79fbba27e1d23f9ee924ec767176bb6a0d9d9c5c4ea99b675cc7a3aa66ddd536a8e91fd07492773a063e9842c68e76362735fde397c2edb8bd00e4465e71fad23672dc9c5b73edc5850)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (93, 0x1133e21665500b60f885d249d31226f7889ebcc40a2f1b3519cd83e436c1f21332a74e1e4bad0ea6fc6b1eb6b60faa9b07c40d83ea96c1f0fb58f35db07d34d83e9967782bc0fd91a1bb1390c71127fb59d40fd91217a5dafad5bd8504a3c150f2197b7eccbc3c85ba976c2756f613ab7909d5bb842a272ee251d9de224cf589c7f3b2241face997b75acbdb7f837b494156eb608a48303f645816920beb56edf5ab7901d44e57412c400d7459de0d8fe76c56665c5b332d7997b71aca6fa27dbb7f3fdadadfced8cfad5977d6acb3eb56559952e8cca91e7b9f1fbf69b9dec7adef63d6e65ede9bf304319eac84cbdb607dbb7ebeb5661f2eb4af8c53d665462bdcf901ee7c82f63d707b1e6b3d8f361ec79aaf63cd97ac67d33d7a2de9eb9cf30333)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (92, 0x90121ec5ae2722b6da514412e8a20b845ae26a2b6dcd1441768a209c3c08bca2d713315b6d18a2096c5105be2d70ff16b87b8a20bac5ae2c22d71c51fa6168b5c05c5adf1e2b6d9314412c8a2095c5104d228826715b6b28b5c04c5adf162b6d9114412a8a2094c5ae0fe2b6db71441748a209bc5ae36e2d712516b86a8adb6fc5105ce2882e516b8ad8b68d845b46ce2d71bb16b8c18f0610476194239174b00434f8db067bd3d8f230a35f16d1aa8d79e2467107a2d712918389e8b5c3745e0c322d708316b8588adb6e45105e62b6dbd14417c8a209cc5104ee2d713716b87d8adb73c5105fa2882fb16b85a8a20bfc5104da2882791441358a209ec5ae2622d712716b86c8b5c3cc56db962b6dc114417b8a20bc45105de2882f514413a)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0419
