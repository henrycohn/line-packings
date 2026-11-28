module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0658

private def images : List Nat := [
  0x1180e85573495b70184e65a6b2a6341100e5327549e37100c442a969c5ed6100e55a6919e34bada3aa613710061008644af55b5f10118a122513bef562856012133a6af0090651196ace2f3008284af47b56910086522976be330284c012133a6af02da3aa61371006000c412a934c5ed100c484af47b56910086552f26be2900906232d55ce2f0100e5326919e340100c5522919df23004483ab69a56d3004475a748a56d008c822a976be33a1140b322e9a467100c482254bbdab30082742b2bb5691008652256ab5f101140a322e9a4670008271a12ab5690114063a70aa46701810121b5595f3100c4742b2bb5691008654af0ab5e961140b3a70aa46710086442b69adaf0004433a748a56d028941220f3b6f30308e342a91aef260086b3a70aac6960086742b2bac697100c8553338d776101674d3138d7502ac411a134d5af70086b42b26ac69152480118f3c6eb100ca44af48bcad8008674af46ac690100c74d3138d7500086742b26ac690308e11a554aef13081075577695330184e232755a63702052229f769e351100a449f789db510088542b69b4ef0008663a70aac6970086642b2bac6922ac063a70aa4670094623ad56cd310104665a755a62f01048551f769e330114c11a134d6ef12ac801a0f2b6b39de27aa58b7100250914011d13ceed9d523bc58f510065008c122513bef50008a1220f3b6b37008c342a91aef200944342d34d5afa2880b322e9a4670118e11a554aef1041c4309169d1ab03563aa613710064b563bd61371006010c2652f27c52b2028a119d14ceed20154119d14ceed63880b42b25a46702563acdd16100603080a3a705a4670014411a134d5af038048553338d6d65880a3a705a46701142742d26d527201cc122933c6eb73080b42b25a467010c2732d48cd2b2014c11a134d6ef2014263ad0acd270008063a705a46701046552369a5ed0104862a3779e7553080b3a70aa467100c822a976be334d563bcdd161006100ce222555b6f14dd63acdd1610061008a322177b6b301802849b4795690008c11a134aeaf0094801a0f2b6b30114263ad0acd271008a342f27b6a91008833ab76ae7100046232755a62f55080b322e9a467bb563aa61371006040c271194bcd2b500482323779e7500048229f569e33508044523699ded62880b3a70aa46702880a322e9a467010c273292bc52bacd23bc58f51006201cc309148caeb0104653276aa62f001639a5d1610060104a33a768a6ad000805322e9a4670188284af47b56940a540118f3c6eb2300ab523279c692018a122513bef50088685ab34adaf201541220f3b6f32018e342a91aef2,
  0x104663a755a63701048549f569e371008a442af3b67650acc012133a6af008045323349df50004a011d13a66d01046532379a5f512004929f789db501802821b57957300046232335a5f595eb07a8803312300804429f589db3002707a880331230088683ab34adb700906232935c5f701186122555ddf1710106553758cf301844732778a5750008a122513bdb50100e64d3558cf11008884aef3b57501882822577b5750104e65a755a4f120182322177d5735098801a512bef50104c75a713a57520186122555ddf11214091a16ab4af008c4532934c5f70188272216ab57310106232935c5f72018e11a554aef130090122975b5f3100ca232977c533008c442a578bdb500904332977c5730100a6523279c69000c222a556bd3100082322157b573040c0711949a46b30044732d14cd750184c22a514bef50100a1220f3b6b30288c11a134d6ef1180854aed2be340184c22a934c5f71181044aeb2b5f450082a22576bcf1008c462a977c53351016122513bdb500082522556bcf1100c884af47b4ab01046532934c5f7000041220f3b57301882722176d573301c222a976c5330088643ad15cdb50104c552f34c4ef0104a732d13cd350104a652ef3c53301142619d6acd313008e122555ddb13004e232d55cd310118252256abcf1008c442a177d5b31008833ad56cd7100082321d56cd710114271a176d5331298041a56abcb101844732d14cd75019c412a934c5b720142619d6acd312018252256abcf1008c462a56abd310104a332977c53300000119d14acad01046652335a5f712004549f789db501142442b69b4ef30044652377a573100c4442b77b57350082442b69b4ef01882442b77b573010c254af56bd310088675a714adb50114233ad56cd316100eb4d3558cf1008c454af14bdb500904652ef3c5730008233a756ad31000035b60f4180400000229f069c69000001220f3b4ab3004e85ab34acad00082442b35b4ef008c454af56bd312014233ad56cd31200cc12a514bef53008e122555b6f122a80b322e9a4672004a332377a675200cc12a934c5f701186742b2bac69610165522919df20118254af0abce92004c33a778a57511810449b5595f730808849b779575]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x4ce9c03324603325204cee1064e4f032fac05afad04cf2f034d93034dc30299960117a500cdc500cdc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0xa3c110a29060a1a00241268220d52150b1123b753220d50205f200f0d3c21c6b42059cf1f89bd1e5f900f0d461d46ab1c04590e008e1b81431a052d16013d195050184be70f0d3e1709261602440f0d5c150b770f10e314610413d98f12c02e0f0d5e12c02511813b1040280f0d5d0e00900dc9490c115e0b4db70a4b4c09003008cb4e070001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x28d99527b1f6279d9a34c94c3397a4311148328aeb278d54311147205f282911432059e929114630045c2f00ae1950572911441603b42d84512e833b2d8452205f272a11492911492c0c452059e5030d01030d5729114b031da32b5f9f2a39a229114a031ca128d1290c117d0b4dbf27ce9c09003126505c250002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x590441509d4010b780310d603324c4427f444199e011773439a79150b1243999d1e5f930f0cee1e5b843908dd428cee415f9340f2141e5fe50f0ced1e5d3f3fd9e50f0d01205af22059cd3e10443d3d2a1e5f943bcd7e0f0d0b1e5b853bcd863c011b2b5f9c1e5fe63bcd780f0d083ad4d10e007a0f0d54390aeb3891480f0d530f0d57150b780f10d614610513d9903562900f0d59375d6136046e3562930f0d580e008f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x4eb9a14c27a14d0df84c3c074d0df94c3c034b99154a19754a199847460647472849f5bb480363474605464f4545538d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x4e91464c4aeb523bec523be756ca6257da8256ca6e56ca6057da8656ca6d54460155be9854460053917d53ba845153eb5155415276ee4f04045153ea464f4645538f5083ac4f0370)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x5b17895acd945847275945e358504058472b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6816f65b182c803d4c803c1a6aa7066abbe97f8de87e0de468182c7d6fa55e1d9a5e31f67c59956996c45e1d996994587b6ccf5e1d6e57ecd15e3130429d6e57eccf6e1af76fe9545e1d6c6e2d6b79d1297a7386781d9c79ccc65e31e6781c7c5e1da35e324c77f3865e1d9c763d4c7572095e1da55e1d9f74dadb5e32525e324664011b73846e62033e720551710404700d516fd3e15e1da45e1d9e6e0f576202e162033b6d04516c03a66c03ac6202cf6c03a96b9d6a6bb0ec6816f25e3d3f6bbd3e4c16e14c16e369a0d8698e1c6a968769a091698de568182b4b9afa5e1dbb6727ec6669175e1dad65a7a96664035e1dbd5e1db065caf25e32c35e32ad64011c63049a6203366184075c832d600ac55fc5f25e1dbc5e1daf5d89125c8235),
      (2, 0x5e3d2a81d990)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x8817738817a58817898a45e38817a48817888449c9463e9889c60117127717149c8817728817a38792658792758669048563eb83c6bd8449ee844a6e83c6ae82a7ef82999b829999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x8ebc008d805e8c85cf8b0ac38b1685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x8f7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x91f88b90f889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x9945c204ce1398c5c297924f00cdc2961689954dc294124d9398de8b0ad68b16a792005e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x9d8ad69d88ae9d8ac39c924d7f8de69200d99b05cf9a96899a96a79608ae8d80d94c3c009a9685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x9f124f9e18de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xa285bda19685a18ac3a0f889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xb545f2279daf279dbcb2198db4c5f5b391ffb21999b1c028278d5db0998cb09998af198caec605ad45f5ac998dab11ffaa1200a90552a84028030d5da7f243031dafa6c5f2031dbca54605a41998a39999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xc39268c2061bc10090bccbe7c08d3e8ebc01bccb30bfd38ebe0a8fbd8df98ebc03bccb4ebb891252538dba4f45b98235b983adb80de5b71687278d50b70ac5b60001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0xce45eb279c85279ca8cd1209ccb9a3af1963cbe980cae915ac9989c9134bc89307c783c7c68361c5036bc48406a4196ca39997)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xd653e1279d9e279da4d564efb4c5f6cd1239d446bdd36293278d58d2e4eed1c72baf196fcbd3eacae402ac998fc918e1c89238c68559d0c02e030d5ea7f245031db0cf6403031dbda54606a41975a3999b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xd64b4c0332ad0332c304cdc304cd93034f2fde999e0117a300cdc7954d78415fe6428d08954d87dd75bddcc727954db7954dc4d0c025db5d62dacaf2a54728d90336d803cacf3be9d7199d38914ac48407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x310e3010b77eb27eceb1996011772ea996d415fe5428cede975c63c011c389147e8e104e7049a279d99278d53030d5c031dbbe68030e51255e41af0e304001b8142e200cfe1758ae00131df003f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0658
