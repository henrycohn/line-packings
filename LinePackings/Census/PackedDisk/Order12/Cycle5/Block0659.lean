module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0659

private def images : List Nat := [
  0x88a33a768a6ad53080b523279c6901048532ceace270104662a92bbe290008062a3279c6900080549f069c69120c083ab69acad120c075a748acad1208092a968bced0110254af56bcf11208054af48bced71840b42b26aca90118a11a134d6ef1291401a0f2b6f310106552ed2be33010cc122135d6ef0098622a934c5f71014444af13bdb5708c085ab34acad4184084af47b4ab1300452250adde7756d3818045090d0388c309148caeb01840822547b4ab008c0442b35b4af3200283acc9d5650088a33ad14cead01840742b26aca900144122513bdb501840442b27b4ab008c083ab34acad008c0752714acad12254019cd2aef16580471a0895563009c6232d55cd310110233ad56cd71b4e91718045090d0388c122933c6eb50880952f14bced6188075a748a46b028c223ad56cd310098433ad14cd750300471a089556312804442ce9d5a734002732caa4d2500880532934c4ef0088054ab14bced50acc01a512bea920154119d14ceed2018a11a134d6ef9da91718045090d0088a419d48da6d0004622a506d5e900804522506d5e70008a119d14cead008044428e5cda72018e122933c6eb50ac8011d13cead2014c122513bef512004942ce5d5a70104654ad06d5e90180283a8c4cd650008c122513beab010485328e9de270104662a927de290004a01a0f2b66900251718045090d33040b3a70aaca910144322177d5b3008c043a748acad1010433ad56cd710184063a70aaca900944332977c5330088042a548bced5088044af48bced0384622a926de292284064af0abce912004542ce9d5a733840642b2baca90104662a50adde91208082a54bbced010c2532969c52f12240819d6aacad01142619d6acd313008e122555b6f12004a332377a6750118252256abcf1610165522919df22004c33a778a57511810449b5595f7028941220f3b6f330808849b7795751180e85573495b7008c822a976be3330082822577b5750114c11a134d6ef00906232935c5f710086442b35b5f7100c4532934c5f70118a122513bef500900819d49acad0094041a149b4af000c412a514bdb50100e5326919e340100c5522919df200086122555b5f130044732778a575100c442a578bdb590900819d6aacad00082619d49ad3101810121b5595f300044332357a57360086742b2bac690308e11a554aef1008ca232977c5336101674d3138d75019c222a976c53301182322177d573152480118f3c6eb00904332977c57300082522556bcf10100c74d3138d753081075577695330184e232755a6375008292216ab4ef1100a449f789db5bc2b27a8803312300082522149b4ef,
  0x46222555b5f101048619d6aae710104652256ab5f10088a332377a67500806511949a62f1280441a169d5af0184822a556ddf10280411a134d5af12006511969d22f5580411a134d5af03046222555ddf150880a32d34c4ef0308a122513bef514006411569d1ed010c263ad55cd3101046522556ddf100004119d14cd6d00046222135d5af01046522169d5af200c2532969c52f0104833a756ae3701046442b35b5f72004833a756ae370104643ad15cdb50080622a514bdb5010c2652f35c52f12006232935c5f70104643a778adb50110285ab35b4ef1280433ad14cdb551040442b69b4ef008c0652327a4ab50880652369a4ef12004332977c573009c4342b34adb72018e55a6919e34202cc5522919df23384082254bb4ab33040742b2baca90098433a778a575010c2652369ad2f3384044af48b4ab12080532969c4ef01102942f55b4ef01102542b69b4ef0128a1220f3b6f3408c083ab69acad011cc342a91aef2858d20094d2bea92014295df569d31b300471a0895563101845523349df7bb6557a04022a27710c0b42b26ac69b018474d3138d7512154011d13ceed81ad20118b1a6af010c0742b26ac690188e12a934c6ed0018474d3138d75610c0b3a70aac6930102849b779575010ce122555b6f1408c075a748acad009c6232755a63730102855b7795730104a342f27b6a910144449f789db5228029328eb452741840742b2bb4ab3200283acca4d6500880549f48a4ed012ca122513bdb561880b52327a46b0508a119d14ceed04848232ce5d62701880652327a46b7300481a48a5d63202ca6523279c6901942232977c53371880b32748a46b81880732b69a46b7188065a748a46b128c0442b69b4af01880732748a46b201541220f3b6f32028a1220f3b6f3201cc342a91aef2008c8232d55ce2f0288c11a134d6ef800c275aad2ad33801c434ae91adb402563ab60f918040180283aac9a565a2880b49f069c69008ce22a934c6ed03080a2a3279c69011cc11a554aef1b3080a2a3279c69aa563bb60f91804acd23badcd818040284823ad06d667010c2742b76ad33010c275a756ad31bb563abe5141804bce27abd4d4080403563abe5141804000482328e5ce270104863ad05d66701046552f26be2900948011d13cead001639b60f4180455080b49f069c69201cc11a554aef1011427327789d35011426523779d332004a342f27b6a910144322578bdb500888332d47c66b0004622a926be2902880a49f069c696a563bbe51a1804ba563ab60f91804010c263a76aad3163880b2a7489c690380481a48a35631280444af0ab5e70104654af0ab5e9,
  0x7de928a880331235584801a0f2b6b3708c0b32748a4ab0188c12a514bef50184042a548bcadbd6507a880331230104a322177b6b37184082254bb4ab0184072212ab4ab008c0732748a4ab0120e34ae91adb412156011d13cead1200651196ace2f50880a32369a4efbc2927a880331235088063a76aa4f100880532349a4ef00806511954ce2f0008a1220f3b6b31280441a56ab5f11200491a16aadaf01046522976be330000411a134adaf5080441a56ab5f14d563bb60f918049d523badcd8180440a54019cd2aef165880a2a3279c693004822a976be33100ce232755a6372004a322177b6b3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x724ca0f4a7001c93a83d29fc1d2288044ae706ddf38332984178d700a46ae04c8af023d6ec0f065a0683a901c9568109e740a1bee043c0501c92b00865b002eb1e0080d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0xb6645458321c2bc6000449010aa4958534fde29cb1314d3d58a129b44f4fda279997136cc789460ac2b4f52243c0211c6f204e6be828929822935810b4aa08275b03e26161ec9490eb48b87076b43702761a849c0c81b186011482e074e1683700acb788105b882840fc140da209cd7c84804c423080c1080d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x67eba23298df1886fd0c249405e31be2e1250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x780c322e12271789860d5d6a4768cf63a80cb1c83638e0012c6a2d4e3516891bc4570d803646a2d0a34bc00)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x6531bc30924f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x7f4fd84e9dbb27cbb914184109d21c64f8b772746ae135d62899eb8c4b80cf25424d1260470910262471147236ff291433b48a1aa6451d99224d7810e4954850800410142200cb68fe66587c00603d003f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0xbe22bc5e4a612ea35c171d6ecb6eb1e34cae71a53ce96449d4b224ca5912562d08a21644ab4b194fe58ca702b9df395b1ab8aa075254996c29c6fb8d2f014a4065a5100d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0xf328b07999121e02fa9e24824ee293876a7443a89839c9673cd88d687409bd39c69e1c97c80e3a99870f5c137854b99b4ff8b6eb186c464836cb719b65b84db2dc46e505737283e1b64ac4d88bc446dd3f35f2709a9d750d29b246803b431816798c0f48cf091a5499633369ce0d2f010cb8dc264008d3181e39880d84c3027a6080cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x7ca7f4274e50a3e2c491bbf388eb9a246efcfa33415d19a0b88cd05045a5a721774fd14a9a28883b444c49322209110f011e87807a43c0481fa354d0bbfca7e8ced41c8a3a1b8a4cfd1ab085dfe634a6bc1fa342107229484494c41c8a22081148fd1aa081c0283f46aea0249a0ff97ce7e8d3e3e8cce9f26678f700047a8001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (25, 0x4eb24c274ed193e5dcd2fc20a4e90d627c5bc13a355d2fc20896721444409ea5611b893023694013b2388a411b7e4c8a19dc450d54228ecd24cdd4d25340091852d2080a19f469e5210062908030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (75, 0x114c7d88a9d3892a9064965a623e2bad1f11baaa0aeb47c588aa45e91519b7ea8cdb74e6ce6a736bc8be2088738d014e6cf2a7367a539b39ea746b452acc829af4a94ab31e85db84526eb0a176e14d29b0ca3845c31819da690094cb8d56a284593f486b2862de1372088a189d43f4871a862ddd40137a9f80ae43c0471fa355ce4b3ca7e8d014f48a4a737c9d3b188a8391494e6f9420e450d3722fa7e8d5c4e6f901fa34f13722bc7e8d5442efc99fa33b907229086e2903f46aca177e50d29afc7e8d0b41c8a5a65665507228c8204513f46a926900b8fd1abc92bc1142efc81fa351932a252984949)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (18, 0xbe75085e4a60592d432c73d1961a71eb1cf455869c6abf18015da7d4adc6052c63959631c9d5977ce5e4a6d55c1b81526660a71bf234bc03)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0xbe22fa5e4a62592d412b3dbb8eaeb7634caeb1a53d0adb178d6b2f12b419152d08a3168e684b1a080694d94565df617929b8aa075854997529c6fc0d2f01d570808b38363)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x16e7d30aed54156e3942bf18055da7d6adc606)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0x191b3d2d217886866c7b47d8ed91d982d0cd87607adeb3fc8519deb8ccd49c966327333193b8e4b3d29e9143392f9432dde7194ede6bf4ae8336a662dbd7046995d034a79e64e4e4ad65e20a9321cc8df282d08a1b23bbe4b47340c7721435f2731b1d8ecd29b1e5503a66302b815265bccda7ba34bc0662b1d8988156589074cc483a7393660a7ae680e4ddf2c254cc61bae0afc9e797e780cc253dd60f1d8ae74fdd81eb0abf3c015f29c72f52cc178321cbc196f5e0cc62edd718d7c9dcba75bd34a6c39540e9c750ab254998c5ce9c70d2f004ff9660b80552)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x1e65b11b495d65e49ee6ef2789e665c559c80a3c061a6c855637793bcf12472d645f66d25741792799b694c4dc5a826c854bb6d2985ac8d70799af73c49859e64d61b495ced8a7ab6c4cc7a10638559c8043c061b6c8547b626635ae23fed645f53b893bb54efc4ea2470d492773a890134e4809a72470751200)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x7286ca1e281b130267ce485bd71c98638b19edc3eb526200cb6f4363b82012dbe8d02df467b3c46ca2601db9bd0e82d705a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x7543b73ac4c31d5267c7a800b7483a33a21680ea0e827506c771c3a339c012dcc0b7a750667)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x3cd048bc45218ee124cd52d426a878fb522499f5a0a0f753f77cfac29b94140d00488f883ce33c26a1860911e8969cda3c017ba9c73d12cc1ed9e8aacd38d7ac547bd12f9de61a7c798de56d1e01bc837e4a4075af1091229011abc22b148a1aa0f0968777c000bb618cc5e0e8cd386c769c3a0bba012c5c0b9eda3c001b002f0bc2f15db0c6aec0634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x84d876427393d541622453d3f550b792a3370617bf389cecc186822cc30023a17bf3e83b9a24e777ca0ee6813775090ab75341dcd2426f4f9077342a3852d4fc0a1a65331a131aa2450d5284ceb54220009fb161f07df988377d7c16ddae086ed7039aec46683e40b178a0225630046fa7fc046bf86bc1077346fd96f17e4956bec10013f02847b802a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (35, 0x4451aae29bacf0f54e987aa68abba605f5a0b8da3c068929eeabf8ec5ed9e8cacd38f7ac55644f7e41e61a8c798e1c6d1e03bc837e1f107a8798f577c4170c451be9b4780912539c88a370bdb385161a716acd38b883ac8c3d52f15dd300840da26d1e02bc837de1c06d6840782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (52, 0x3cd06c3689e85bbc9d879a76c56748db689e79b694c0dc5a863cd6b5a1081f9b44f3ad899894209a5ab3a455aa4e88d4949c69c983b23673da38d691716e16866c9479d7523aba7f1c89bd8b8b71b319385f5a0af1254cc8dbae0bd62a5d91be40f30d3c34009ebe20f4a34091a6183b47c4167beb41f1a38bc51712b18929ff465d631a38c90bf3c046129ce4611b862e2dc4bc19638b0067be20f1c7506c315808d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0659
