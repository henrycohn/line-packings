module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2312

private def images : List Nat := [
  0xb5448718109288c0128f1225689dab054048184e6291205448718109288cad8048184e62912bc0049184e62914202d35322675523bc04871812a288cadc48718109288c858049184e62914040049184e62914050048184e6291201046a215283996000048184e62912b01d511a0c9a565b0eb25b6057a0c0b828f22a28934e3b828f1224a89da5b1eae9a5835c080b82932322672d2300886a31567411210146a3092441d6008869291463a160104c9215033a971200a81a4e232972014c92054b38d00104a7199044a97011829d9d4520d03008ea2856641123004ea289244196011c29d99032154100c8a30967415210088a30d2541d60004692890439945090c91814b38905080c9191023a970184492214531d62018a8184eb511201a04a205273156010cc92050759540104c820d2551d6100c89d9cc22a150104ab38d0449940105533a70bb569000725b6057a0c00000f22a28934e301055442ee9ada70000f1224a89da53009712250aadaf5101165a68a3ce310097342a893dab200d312accaa62f011925090685e8f300951220e9aeed1009533ac88366b200573328a93e29308157220a95da511813732aab4525110135322eb5527100d55118eba671008d722250aadaf0009511a0e9a56d5009511a0e9a6ed3081742a4ca45e500093119cc8a6ab008d52220e9aeed1181165a6aa3d25100d122a969a5edabac29b14401911abac65c2440090d9d2e27100c520d06009271a02452eb3101165a6aa3d234ac72bb6057d0c03005583ae464d2b61011b2a68a3ce36ac74bbe458a0c000915232c672e7102c72ab6057a0c0008d722a88935f15100fb5228934e30101162a68a3ce30100f55228934e3308178224aa3da511815442ee9ada530817742a893565028911229699ded30817442aa93da51181583aec9a5651181375aac8a56531013732aab452311013532ceaa62711011552ec9a5e7008d522a48836ef1009552246836ef01153119cc8a6b710093442c672ead0094f01a48895b5052666100e8204a1181343aacb45653081563a6885d651101742a4ca45e712015819ccb4d651281541a0eb4da50189112a969a5ed1290f01a54895b7010d712250aadaf01053619d0b55693024d121f4bacb10089133274bbd2b010d7742a893563010555220eb4da70114f1225489db700953011cc89d353004f921b4bc4ab0119511a0e9a577008d323236aad2f04e865ba040090d011511229699ded838143090ab4da52015165a68a3ce30185722a50ab5e90105532212bbdab2014f1225489db70105752250ab5e70008f1225489dabbce828b1440190f00013119cc8a565,
  0x22810b31c234aa902890408cc75657b466a2bd07ab040801d511a44626eb2380a9b2c61229183ac6610159204a0088e41a0a64ed501a0e10092aad8900894419ca646d32280c952c233a2971ad0200549ad0d40a50200d4bb5cb12a8861017940ce1225051015b38cc92848652e0341e5100d05110c756571224a81817a308e92050552e0339a5819d220056aad0d41a1220056ab54f80917200d4935cb9205055a80339a5019d0200549ad0d0205055240339a500910200d4935cb100ca7119044a97100c86114e84a976100ea2ac2342691008871a0c552570100c92a8233a2910090619ca44ad51225051014b38cc101126114685e8f008cea288885993201964094674e91800d2611c2452eb1424871817a288c1490a81814b308e3225050814b388cbd66c1a5c78a880101548190465a4f41a5420050bb54f80a57200c8a35cb0088e920ca65a1501a122004eaad0d2280ea59823426990a90200c8b35cb500547118644ad11011271a04552ed000d0611c244aab008947198854ad1010ce4095285d954505262ac0341e59585052280339a5010cc40950756d3048c8742a0129a59191050816a388ca205262ac0341e5201ca8185665112a48c8742e0129a52018a71856a491001a0492056731540090a81812a308e001c481854629122014e408d664e1595050522c0339a5001c6610138204a0005052240339a50104cb40c8551d3008c86114e84a970088871a0c5525700886b314e849140104ea2988342d3509888100eb50d250ac87100ca48d02018ea204ab40d20104c819c8552d310106a28928399620186a2856741120004aa38864499100046a308a441d30100a9b9861229130090b284c74914100cab389044994100c8b308e8495410088b38cc54a15000c4920507315471010b298234aa995db41ae057a0c001844bca08531d5008c4a215283996201547184cb49100094c91808a38900008a8184e651122300ea2ac2342692300a9bac6122910100ea2982342692018e408cab4e157100a8184cb5112b100a7184ca49103004492214531d60184c8208eb51520100a7184ca4910059d511a0c9a565a900a8184e6591205e8f22a28934e305e8f1224a89da58100a9184e6591405a932322672d23159487100ca48d00288c92054b38d0700869b2ca12215118086114e84a970184c9209075954118105110c756573004e9220a232d51100a8190e65257100caac10e23257510168184e651120100a8184e65112100c8aba0c22a57011d511a0c9a6ebbd4048184e6291285c049184e62914b54048184e6291248ef0aadc56c8c0202ef55228934e385c4871812a288c,
  0x40a1230096ab54f2018a30916a464f2015230916a3e0d40a5430090bb54f40a8a30092b3d91201543090cb464f0105262a86442ef342ce40813a308a01156408d2a3d91100d422910936cf0114c408d4b45d3752c6610138204a100c822ad09368f008cc41150756d3100d222a90436ef6100e552c234269008d64114e64e91008ce4289285d955091630092a3d915090c30094b45d303ac48185462912940c875aa0129a581a4e10094bad8901844a4a08531d771010532c234aa9940c875a80129a50090a30092a3d9142852652e0341e5500963090e64e910100e532823426933a1220056aad0d12215200d2bb5cb12250200d4bb5cb75a06610159204a008ce51188856d32280ea32c234269008d65118874e9134a0e40815b308a12912200d6a3e0d800d223ac2436ab15a08718159288c0184c94088559d550acc30088a45d371a1510092bad8903086b284e8491450a963008893d91b0154309046464f1214c91814b3890]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0x3332e618e4b20ba3020598a4803dd0015c72a0a0c6e84f848425256603bbea08a53d84249201e3b5c0e846906b087032765c16255c0a04cd04a0ac021579803dd0207d1d80362d98151a00081ab603a70701e555008026c03db4200800c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (51, 0xe1383077e9e4396e811dfa788e5ba00709c223a73991cb6d08e138e04ba7d237c60412e39d0db820c5282da35dbbd1a48a28be350061331033e289104c178c865cc6308d43184691865750c29e805f1aac2f8cf617c6ad8ba02f45b01362c4aea149d418a5479457c6e62a0aaa14a8ec0a116cc4f34f62692ae12e5e1090f05c46256622924410f25508260d03f31ba1e046f0ec2668724830360c581a133d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (49, 0x208b8e25e71c12f38309fa7924d3bea2760b693b068c9d82b02f9d9d17ced71312f089d75064ebab62693839311ce8979c224ac5e62489241224cf458331041cf6f2031b389f301883684c47124420e7a207316d88d178241cf7120da1b1151cc888b77a0f0d4021405d90e2aa88505be2c27a020e7ac101a1284f54fe244bd11215158fe02507d0c581a076d1409050f619945b02cc3c0665)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 6 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x1504d78a326bc54079429c01e94a0044a30f28500011)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0xab2d4e558ad6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x560d94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x1af900ccd3b60669dbd340cc79a99008d331c268199b33a01719a3578cb32de65997532327718f1818c48bec61e4ef30491c97c48e0bc0ab25de2932d06ac171c914b43b3c5bd3e12d0ed21654fa8b08e5657c6bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0xe33aea70ee8137cd8c9b87594dbe7326c1694)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0x108231684117b4346bba14438108231a8310b64148a620633a901229a7f8efe3d08c51e845e8fc1af47500bc3e805d9f402e4f9015e7a118c3d885a9e845f0f216e878914c3bc7879d844d0ea017a7400a6398eb519a3548e61aa2720002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x13a1aaa9c0ae84e86ab2702ba53778229a061a4c8047a6275f1313afc9734364ba7b8a5a6c612d3634951d664a8eafa50ead928a3ce93169c498b4ea497e41231a8c8cbc064831d8a3f4f751c15588d8df8465e03a2d41710e1eae8a538f44a7a32200b851007a8870e1c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (62, 0x1697348a0ce93334e4499a72ad643224b8f209334ecf99a76956ec9e26a6405590cb8ac78fad429afcb662905aafca2d2452ccd1a16668d5950a6c7acf939964ec76a14d9458e8202c21270c8c9c2ade98156748d98793b1574ed8aa27445741e92bc12355d07a86464e656e9f5ab39014c3c9e2ab9971551df8aa415c150bac25de2902d06acaa1758d4fef6c5a3246536d6da95c824b43b3e5a32522d0ed29655504b2a7d6a14dbf50674e2905e95470aa2a2033e50a6e2a833b853e07969ecdc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0xb094febbcb132c28201618fad757834b91a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0xcbecc3334d9d19a6cfd6ec88a6a6408590cc9ac78eed98b9fa668c5a65f7e9b2ada69929c1cc94e3a323272ab74f9159c80861e4f055ccb82a8efbd900a1a5de14461857530c2be188da02c53db563b9e731bc1318a63dac316b86237feb0c5b2584a76ac184126000562ff38cd7d74625850aa2c32372cf33097b0068bc8027)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (75, 0x3d85975ec2c02f59f957b0b0f3d67e49e85ceceeae7079a821bc82f29cb965ceeae7778f418397411de11826f08a7372e5f2bbab9d5dd5cf0efd3fa77573b3b69939d5668cedaade76d56e3b6ab81d9d0e8eb286c7559a43a607e1d303f4e9818d7441583a2094dce04a6e6e920720e3f396a909c83946e32a7471007e3842c39c018c4dfd0006ebaf53793fd5a49c0cde53a06ebafcb43a7bdb8de68d0e9eb686a7936b7011b72108d754326d61f1365ced5aea982d0d4c16c3bd7b4353bdaea9ded5304e6b765ab54c131add162d52a156a6a1fb4e09b1a49c66d13a31686a6ab3c3d519c09becd8787)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (58, 0x223787711bc418806dfc25748212bbf5095b7984adf7c3c3f8e1ddba90d4fca862683c2d16ca1478610a3c348520fe3fb128610a8b70943c18429ecc21516610a7af078e047006a740b2fb205966b0465606926bec1bc96e0bb71302aa4782358f411ac7207e3f702a93b81549e404fa59f9ac22dadbaa7e6b05b6b7019b7210f00f3c56d626836b0f91b2e79aff5d827e6b09bfb778dfbf048fcd60f7efc12bf7e08df9ac1afbced47d787ebe75385f00a04f7c67f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (75, 0x4be21865f10c72f86cc9685104b83c4a5a127ef6143f9644b14aebece549b7729c6ec851fb0c80b40e50774b0a3f6388de1b49e18a24dbb1f166cd892c51b480b4264b153b095bc19271794806b7a47b089202cfc9106a24874d824035ad1f0a687758994773d39e418331dcf0677589dc773d0a3b9edb1dcf568f2ecec737715dd62711db27a8eda1247311fa34d778dadba977589e46c3acddfa72d1a6e1b6dc84536b701634dacadac3e38b368044d769a2cd9b5135e1d77589cc65b3d1dd6e4118e25a8a77acc4d7601dd6e431739968b366cc4d74f9dd62751582d48a77d6c4d7449dd6e3f120295)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2312
