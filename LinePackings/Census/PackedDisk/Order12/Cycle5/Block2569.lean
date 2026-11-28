module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2569

private def images : List Nat := [
  0x12a6e30094bc5899406b6d6c6011c98a40465a635d5c68a40464ea35ddc6a39634cec401a0d65a06011d348d75009b58190a95de5bca277d1481008c33288100969c54f3324810094bc54f848801228d3beca50a6e200c86de1569ad4408109b88aa8ad3718088288cb8a35718089288ca0276718445410d6dc0244a8f3c54480a96718089288c33aca10090aa593acc8033acb1a62c4c40464ec77d1428ccc0232c91aeae8dc4022a8f3b6488d84022a8f3b648741634d6c401a4d40a778180aa308e10237928867518995080122cd79e2a858801225569dea332c81008eacd516cc06856cb1a5c4332881008eb4d5105a8a2323348cef882f5718445490d882b6718445490d68ad5818089288e69a9240810b388a702b6818445490d90aca200c87559150acc200c8855d312186011527c6961218601150bbe541228c3008ebc152012cc3090a855d31228c3008eb4152952277d9481008c951278d98a1008e332881008e9c5568386b9da8601189332481008eb455440ad58180a9308e88aca200c875593a0aca200c874d91b8a8a200c874d9100a8a200c874d91bbc04552476c102a44c0232c91ae6eb54024424d3bd44bbc48951478b080759420119349e3401a8c5091279637bc44a951874b880121c401a126aeb633248100968bd5484c0675a8b1a58461a8a2004ebc112659020115389df4731020115599e367c86b6d6c601209651020115789df2848801229769dea12ace300928a5944488012a9779e2c3320810094bbd5212184019d0aae7661a8a2004eb4112b3c04552476c10203a4811a15595b713944019959a63613944019969a634052cc22a2f38d33059cc22a7138d3534080122576be8a049c6122176957598a96718088288c902b0408c4659cb90a8a200c875991012b03090a7b6571228c30090bbd528bc0455a876c90280a7671808a288c64cc023ac91aeb085c0244a8d3bd447c448a59479b08041a9250810b388c9c40675a8b1a58412aae30088b459380a7771808a288c95c80342ad58d2e80ad5718089288c8588033a7558d2c81a924080eb308a102f5820866494f101f79208665151102b6820866494f6440455a877c90204d0233acb2b6b004584552e71a66eb8a54718088288cb9a504080ea308a04c46752cb2b608b9a4a2004eab51003c8a956e71a62c04c4885a8d2adc6a9a504080eb308aa8a36718089288c04544652e919df23584022a917b648982b6718445410d04c8c752e919e2a1440665a897c94435c0244a8d7c544054c2442cd2ae6e03c04552476c102054024424d3bd4400a93718088288c01a504080ea308a040801225569dea,
  0x88acc3008e44954b0a8c3008e44152b8a8c3008e4415200a8c3008e44152012b0408ccb4dcb122cc200d0aadd312296718109288cb444022a8f3b648122d5718109288c012b67184a9410d33a4a20056ab510409b7ac240229e7122ca200ceacd911228a200ceb4d91012ae408cab4593012ce408caa45931228a200ce9c5961224a200ceb4594012ce408ca95191012768204aa30ce012968204a930ce012778204aa30ce012d58204a930ce1229251010b38cc85c801224d3be8abc0801224d3be8a8548033acb1a66c6584022a913be489a40475aa35b6069a404756e35b6066c06b9d6c6011c933a8a100969a5913218400952bbe9181ad44080e9b08a9b9634d6c401a0d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0x180bfe180c04180c06190692180c05180c07190693180c02170688161d3a15930806958a149aff121edc051321139ebc121ed811930d109ef20f96880e13030d1ee20c9f440b168d0a1612091ed1081ac90706110692a3040115050d9b04010e01017b0380ce01017801017902817701017a0080eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x280bf92786a62786a72786a82786ad2786ae2786af2786a12786a2261ce2261cdf261ce1261ce01fcf5025a60124d35d1a253f23927e23927f23927d23927c22b5ee1ea62f22b5f01a253c1fcf511ea6312168481a253d2045981ca50e2045971a253a1fcf521ea6301d56391a253e1b47c41ca50d1b47c51a253b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2394e448152148151f33164033163f33163e47c5d547c5d338c65524d3af1a254546921846921723928323928223928145a54145a54445a54045a54345a54240128145a5453e963e3e96514464b843e0ee38c5ea42e73a1a25434012824153af3e963f3e96523f45e73f45e838c5e93f45ea1a25404012833f46553e96403e96533495d43495d53d19e03c406538c5e83be0ee1a25443612173545d334951f3495973a18f93999e038c5e737e4b81a25413612183545d53495213495993315e933166233161c25a31f23991a3316573315fc25a31e2394e7328f6d328f2a328f2931093a3008c20c9f092f957e0c9f082e9d230c9f0a0c9f0c2399192b9ec42d96362c15802c158e2c15870c9f0b2b9ec52a8daf2905e82905e92905ea2905eb),
      (21, 0x33165b33165a3316594815d54815d44815994815973316533316523316513e96593e965a3e965b4014e43315ff3e95fe4014e542e7433e95ff4014e62394e5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] 4 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0x578c4b578c4c578c4d5687535687583495b21c9fc15585985585995405965385905385925017e61ea61952261e3e964e5017e71ea61b51673e3e964f5017e81ca4d220452d3e96504e156d1ea61a4fcf7234956a4e156e1ca4d14de84434956c4b061c4c06634c06614a05db4b061d4a05d9490049)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0x5f0f6b3ea05c3ea05d5e1f522617d83ea0342394fb3ea0513ea05a3ea0523ea05b5e1f505e1f5334a02d5d1f2e34a00e34a0255d1f2f5d1f2d3ea0583ea0595e1f5134a01c5d1f2c2a8db2580dae2a8db1580da82905e4261a3e5b41b723928722bfc25b41b55cc1b35b41b65a41ae34a023580dfe5906503ea04e3ea04f3ea05034a00834a00a580dfb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3ea04b349ffd349fff580e106b63f425a6056b63f51a25551a1ff424d36525a60624d3641a25561a1ff56fbbd06ea4ba6fbbcf1a25526e9fbb6760de1ea6356760dd1a254e1a1ff16d65451ea6372167ed1a254f1a1ff261536d1ca51261536e1a25491c9fdd1d563b1ea6361d563a1a25501a1ff31b47cb1ca5111b47cd1a254a1c9fdc6c464a25a6076c4649654f8a25a6036b63c86ac5fb25a6046ac5fa6912936812aa6812ab654f8b1ea632676123654f8d1ea63466e7406546531ca51061536c3d284f1ea63364be38639388399733399734621e025226225226233e96461ea064621e031ea62651673f3e96471ea066621e041ca4e46152953e96481c9fcc601b911ea6254fcf8c3495441ea065601b921ca4e32167f03495461c9fcb),
      (96, 0x25a2fd25a2ff6812a76ea1f71ea3c11ea3c41ea3f51ea3c31ea3c61ea3f71ca25f1ca2601ca2661ea3c21ea3c51ea3f63999c65a22445a224525a2fb25a2f925a2fa6ea1f61ea3be1ea3c01ca25e1ea3bf5a22471ea3a71ea3a91ca23d1ea3a81ca23c7441e37341d63ea0353ea0365e1f5c5b41c05b41c15e1f595b41bd3ea0535b41be3ea0545e1f5a5e1f5d5b41bf34a00f5d1f335d1f357341d55b41bb5b41bc5e1f575b41b85b41b95e1f585b41ba5d1f323ea0453ea0465e1f5b349ff95d1f340c9f360c9f050c9f370c9f382b9ece0c9f030c9f042b9ebd719f47719f5e719f49719f60729ed6729ed7719f48719f5f701ecc701ecd580dde580dcd2a8ddf5b41c55b41c66fbbda5b41c25b41c35cc1b45b41c45a41b13ea0493ea04a),
      (96, 0x6153516153526153536153541a226a1a25577719a46151f83e963a3d19df64c0623be0bb3be0bc1a226d1a255b7618e484d1f93495106398ed3999c78362ea37e2e6399b641a25587618e382e4cb3495127dca077ccbc48126387fc8117ccbb11a25537fc81024d3981a25546fbbce6fbbcd1a25517fc8148054b61a254b7fc8132166d91a254c7fc81261536b1a25477fc80f7ed46f1a254d1b47ca1b47cc1a25486c46226c46217dc9c87ccbb447c5bf47c5be6912926812a97b53f07952967ae86379529461536a79528f3d285164be3b6393893997357717237824e63e96417717252166e23e96427717246152903e96437613714fc65434953a7613702166e134953c25a35875981325a30025a30125a35925a35a6ea21e25a2fc25a2fe),
      (57, 0x8849f68849f581298d8a95b575981489965c8846e98846e87dca087ccbc58123f8812639771b497ccb983e95f1771b4b2166bf3e95f2771b4a8725f93e95f37dc9c77ccbb37dc9c47ccbb21a226e1a255d47c5d447c5d224d3ad24d3ac1a226f1a255e69128d6812a86fbbd56fbbd46812a41a255c86d99885db5786d99785db561a226b1a25597719a38059963e96384464b72166a78362e02166b51a226c1a255a7719a52166be3e9639)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 0, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0x9d0dab9d0dac9d0dad9d0db39d0db49d0db59e8db59d0db69c9edb9c9eda9c9ed99b12a69a9efe9a9efd991ef1989ef19713c89606209606219606229505e09505e194861e94861f9385de9486209486219385e09486229385e19105a192059a92059b9085939105939105949085a18b07258b07268b07248b07208b07218b071e8b07228b071f8f86b18b069a8b069b8e867f8b06978b06988c86908b06998c868f8f872f8f87308e870e8d87348d87368c87198d87358c87188b07508b07518b074e8b07528b074f8c873d8c86c58b0744)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 7, 7, 6, 4, 1] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 7, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 3, 0, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 0, 7, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 0, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 0, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 3, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 0, 7, 7, 6, 4, 1] 7 110 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 0, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 0, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 7, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xa28649a2864ba2864aa2864ca185bba185bca085b79f8047)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2569
