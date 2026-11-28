module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0609

private def images : List Nat := [
  0xaba0813640228e021848742556ad9133aa012ca89018674c0259510a3ccc9804b2a20079993009654421351015799891d22f48e6c3a880ac5e91cd87510008bd239b0ea2000243a60234ea8494c202b13392394144055e66247282880a3ccc48c0411a0a44dafac66f48eac3a88000184041e65a460208ce522916cd5261015899c91aa4c202913392300144041e662460208ce5226d8548053242444efa8000228467a591120803494c8d1ed851e79286920004408ca941b57808811a5072ead81802430947aa70331d5011634cdc66526022c69899c2012085524d0118a13a888ccf0419d51026b2320d9204fa008a3b26a20234121e7740cca881349155719931022922a4a011823452eac9b479e0a1a4807b6913c9434900272215011a75480d93cf050d24000861218e82eb38368f3c9434900012888651e78cc0e3326204524549d469e0a1a480aba4d3c14349014749a7828692020ea34f250d24001d269e0a1a48070910a808d3aa481008a71a54644803090a63a74890061218e8566b008c02398a94522410068299493c04408ca83a756808233148a45d37180243092a2a28100ce512936444a200d263a914d5c2440c09288c508c02220e9d5a8855c66cc0458dd09204da008a389440198e856697560813640228e021848531d3a46ad93cf050d24000440190a6464f00806620927aa02400ce512936444e3009462a51480861218e8566b3380243092a2a22700cc4129154a0e1224605144641d2409b401147038488181251180741026c80451c485101091994789c401a08651523390204244551a671002a3112544d02004e6228a9890401a4a751919284881015699ca9008c40a8e342af1220404d6664a0022902a30ce7c8045205461a0fa89102026b331f21220405566640c8102b2229ed93c488101559986831d5011634cc505224023ceca486e8a68c2acc01450ea808d3aa4a6008e40a903484874240334abaa470aae6e2b4c093c045205461a0a88912202ad33a2374d346156601a2e6540259512149c8800cd2aeb31c12ba38ad30283745326156600224548c2ab50e0444662894722541ba698b0ab3000374d3161566001e2440809accc00dd14c9855980242a92011e76459333a8404102538c8102b022a4d8480452054619ca90910202ad33a50121c405566642a2438809accc1510e9808d3aa0e130c09d08a8a64261811a914f48202438809accc,
  0x1d20f4c9855981201194119e95c5b2abcf050d2402804648468a5d48090ea80cd2ae6f3329300965442347a47361d440090e8d40469d5295184041e65a462200cc42a517d61251015799891820a2026f331238008a908cf4b28201992412af541d2ab4f050d2400004540467a592130c02524a7c522200cc42a4f8544c3009492a0f48dd28a68c2acc01ba914c98559802930c07508a8a45261811a914f4cc48750808accc7808a9205461a0f122152026b3319371014899691d22c2024f32d2354d8405226724728a880abccc48e505100fa890d3808a854c29b50e6ca0813e80228f1928807d44869eb07204d9008a3804874c808accc74a0813680228f00115240a8c33942442a404da670880331c8a4950038c2411905d660119925128e4426fa30cb880891800454102930ce8090ea9013599867100262912a4404408d0732935c260228467a5942024c5522879c70a090e019a55cdf53326012ca883e8664c0259510901861522872cb01d1e9930ab30010121c0334ab980727a60c2acc079e556c545408113d1ed9a8a81020640812a114f6d4727a60c2acc0120c02398aa466f1d229930ab301f1332a012ca892206750409ac8c409c60428464d6e809123028a231c640810911546b28674c0259510009860464453d309008a119e965215121c0334ab9b26675402595107cccca804b2a200240c2a4d0f6ac04718549a20d59a001218493d545098404a867452e999941022922952011823452ea008e30a544362b7544881812511825180443991a4cce0090c2424aa09c40190a64655121c60428464d624180473152a440461852a21d15808811a9282daf0110234a0eaadb28008a119e96568c33a6012ca8839868540259512140803214c9d1e0908cc2222b754043090e849ababa156197301123010c2431d0aae62040ce92ea92b66ea30cb880891d5d3619710112310104549f489da074d865c40448c503008e62a9349a0012184a3d53339949808b1a62c728809d04889dcc0114615228921e6854409ac8c9b1440468243cea9008c11a29755e8ac0cd9808b1b612409f40114784848700cd2aea25008c41a9174e08a38cd9808b1b260228c2a3d108344891814511c251804441d3ab608ab8cd9808b18082530c8a4e2f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24360 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x2a33f813549a09aa4c840a250186fc60c37f6061c26040acc01e19b40f0c96060ccb83c32d01833600c19f2060cea82024741012360a094804046f82024f80a1dfc050efd03847301430840611ba000016)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24361 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (59, 0x11c4aec881808420c4021062d910306c88185c440bfb21061f10830fc5877022c3b75161db3100c4485e258c2c1bf917895f8b06fc47c18c03e0c5f1f06110ac31145618882b0c461586238f153a8767072390c161c860a8dc23ac46181a200a990b80280c56d8862b6be356e281913458c56d9c5876fc2c3b70161daf0bc4b145837ec2c1bec1586240ac31245240802625a912adb20956d94461822230c1211860988c304040152a1f0ba90e862086c015030009a170051)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24362 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24363 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x5637321789658b06fe07c18c23e0c231f063314cce9c5876fa2f12da1789648b06fd47c1892552b492a9d0b154ad1ca66786501b07271c05134f6549219bc4e19c4268e118bc4b6c9418482f12ca17895d128303c9219be490cb1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24364 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 3, 1, 0, 0, 0, 3, 2, 1] 8 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x580b9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24365 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 1, 0, 0, 0, 3, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24366 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x5a0cea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24367 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24368 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24369 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (47, 0x2303db5181dce8b0f6d44853c2096460ec4ade7625713b12b921ca3d508b2107a25b0412c889d895b8ec4ae081256d3192d79e896b8fee29c7d81423d12d79e1c538ec4ada740b3c398ff01c00298dc006a6026bb360d449ac2e1cd034fe6026ba30132019ca3d8c8165460263e2e011d18c9ae4c04c7863263d31931f98c98f0c04d7260263d30131f97c08e4b804705c0239)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24370 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x950cea44853da482e49201eda8f00a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24371 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (67, 0x33844019a3fdccb1d6864887227c7d113e3e8ac7300e622a9fae922f584a924b92c775c963cb00b0f5024aec6325b23192d8afdf2c1790296ba48bc31932118c9904f0e314b92c735c963aae4b1d9684050b420275a10132d08095684048b620fe5a0fb6ad07db1683ed6b31a43588fe31cc7eece63f7e731fbe57906c1cc7ef0e63f7a640f10538feba9c7f6d4e3fb2a71fda5684c129c7f554e3fb0a81b31398fdd1902cad560326a81198538feb294517544031aa11f484f8fa1a747d01363e9899018a4c80c4264062d320312970903)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24372 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x6a87a9b484bc93e3e78d1911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24373 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x700b56b805ab9e41436d81a46780b4c3b85a55d801fceb0003740d1bb9828fdd0346ce60a3e720524b606939c625e6d212f4700b5cb7a448dba18eeda1a416d0d20360690cdc000ed6911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24374 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (78, 0x2425ff63c553390999bc41230a3ca8e1172c788b963d45cb1ee1058e90748c1841639441230e2715d5138aef8ea0cdc412306348337172c728c457545cb1d1f642f8fb21797d90bd3ec85d9f642e8fb21717d91b83ec8db5f646dcfb236b8a8d230f1539a20917f0748be88246044e2bc620917cfb21807d90beab423f46e119c3708cb7d90abbec8551f642bafb215a870b574356639fc4af06728da362c9e980990cc04b670b814a7f12bbbf895e61058ed082c75841639c1d22f0c04c826025b182b8c540e052cc04c846025b2803e583f895d8c81e06640f007e0eb43ec7fb9f63fb0fb1fd57c80c9bdc7d15ea0316f50188)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24375 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x9d8fdecec7ef27241b0a721735390bc29c85ed4e42e2a721765390ba29c85e54e42f4a7217c5390b929c85ddf642e4a721705390baa9c85fd4e42faa721805390bf0dc2331f642aafb215b5890a21cc84e8e6427c73213d57911f9cc84ece642793615ba3207814d429794e42aca7215c5390af29c85614e42b2ad097d5390aa29c85694e42aea7215d990f18a9c85554e42b6a721535580e1cac808656403d2b201f9590104c483fa524049292026949012ca4809e524050640f019708723ec7f59ea0312a7236c5391b7a9c8da94e46d2a7236b5391b6a9c8db94e46e0fb21757d90b84b4772d5a11fcfb21535891a81cc8d24e6468e640eff5391b0a9c8d8d4e46c4ad097e7c80e1aac0812563ed32b1f67958fb44ac7daa523ed7291f6c948fb6c9851764a031b2315ba),
      (16, 0x57920b50478c676468d151a4e9f88cc1cc8d0ce646887323453991a34ec84f276427739223f9c920b4ec8d167646893d0a49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24376 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24377 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24378 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x29650674f2572a792b8d3c95be9ab231450b81a5941a9902cb4c64d77480b87a38d44d143db68414f1420a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24379 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x564bc569e4af156598eaa1010d507da6a63483500c77)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24380 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x1612144b091a859428fea6346f621698b08fe357c7d22b825e75a0f53)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24381 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0xac978a0f154f82050554f2579a792bbdb496cee102956f593db69321da8a36aa8404154201faa100f5507daaa83ed1541f67a98d200143c100a1e00050f0302878081c2322ce000e102833a594195bd641c2050654f2570a792b75b496c29ab2236f5908b5147a8143c4420506a050b2d08141a0142cb2da4c7d6a28f60285955142b86965068640b2c2f811d5143b9ed23fc1670035)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24382 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (80, 0xb4909eda484fad24275692347b491a4da48d0eca147d531a36c60b4ada47efad23f7f691fbbc58fa06247d0c0a1e04050eff028788618297ad23f74050b2bac97835f154c8805e0d082c7a84163c41d230afca8e17c5533bd199bde8bfedf642f6fb21787d90b9bec8da9f646defb236cba847edd423faf8a9cb0748bfbe2a733ec85ff0a119b8508cbc2846761423306e119afb2159ba84bebec8579f642b0fb21567d90ae3ec8d8aea12fcfb23637d91b0e0803fb020006402f15a594155f154f8805e29082c7984163bc1d22f6fca9257c553fbd18075d4240cc81e097908c8bb88803ec7f6aea1304fb1fdb7d8fecbec7f5ee63e98f5018a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24383 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24384 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x21058f6fb2369870b56c385ae72a587b3f1b317b8fa23dc7cf11817028c0ae131935d18c99011634ff930b3cc985c9644286f1e25e98f12f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24385 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24386 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24387 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24388 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24389 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 3, 1, 0, 0, 0, 3, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24390 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0xd2864766c7d17363e89a62581d312c0694334b4a1991a50cc7d28646694322f443309a00a86ce8562e6c7ca7363e4f9e1b2fce855c66c7d1f3200b1960904)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24391 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0x69433574a1995a50c90d2864065823832c11e3a237d7d28647e88662f2c123da62136d3109aecc7d73663eb3b31f5bd98fad6cc7e0b60143dad1f8fd712806b47e3b3a156faa212dcc802bea0001b500015960933)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24392 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (39, 0x6fc4adb7e2571bc0c1dde06186f0309b7e2563bc0c11df895aef0300f781835bc0c2dde05fd6f030a378184fbf12b2df895a6f02ff7781827bc0c12db0d51ed02a47681521ba1ef8dd0f7cee05abf702d61b816b1dc0b596e05ad3743df5b816b3cc800c6d86a976c354fb40a92da0549ed02a5368152b990017)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24393 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24394 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0xdf8956ef0307f781863c70c0be38606724303b78184bbf12b3e38607ef030438a182fc008d7e18472700239b4a19a7a50cc9d28646e9431ff801191a50cd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24395 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24396 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x3ae146dd31f42e98fa0f50296ba63e77d10031e7879873029e0ec4ad9cb0a78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24397 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0xeb851af5c288fd64691d70a34f48d1a7985a67ca3e83e6169aeb851175c2883ca3e85e2169af10b4cf682887b41441da0a22ed0511f6828c7c2118fda0a356d0d1a76828d3a814a9de168be88017f6000afb0005fdc0f30ed0512750238fb4146dd80031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24398 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24399 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 3, 4, 4, 3, 1, 0, 0, 0, 3, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x1d70a31f78463f5c2887da2d17e51f3be1852a70c296b8611c7d70a24)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0609
