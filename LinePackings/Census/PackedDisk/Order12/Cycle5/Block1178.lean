module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1178

private def images : List Nat := [
  0x308126c2af2aee90308251a147a257118126a2cb2be91118087aacd2c693118086ca8b2bef1030968d0477c948038955c0c36de487008251a146a2571180e5c2492b6f41180e5d6092b6f250046812934b9966008680a977a152208088a98f3ce967008251ad26a21503094b88d17a912118127a14d2c696118106c90b2be963004453a134b2d5308086ca0f2aeb63004453ad14b293100c4622147aa57259948a80f92046231d69a811a204604096a984d7c90a008c8a28919d98e019d0a88979214c232d48a80f920466100e4da833c64a0118e99855bc10a239954c00bbc8c2232d34b80bac0c2b118aa01d2408d0259934b80bac0c2028569b0874d5d033a0ca9013b28488100c4bac71aeb2100c4831499bad47100c4cec71aeb001a02411d4b299323990a815791848232ce9815581848a090032ad07119391a80142ea611c901a12b888fa214c8008251acf6a255341d75c8056d10200948a188dbca0e7118ab0214408d201852bc08b4d5cc1008682a8d7a2560118eb095581912100867228b6c25630044642495bad4100c4622517aa977100c4d6071aef2100c4729138b2d40100c4ba071aeb28d948151e0349a59c50a132c6011d55de12351a0121e585dd235160121a51200a2566e65cf1bae12351a0121e5a450a132c6011d30104e3559285d2a85e4e332a201149b560e3326201149b4d802094e819144d5c40326612ad1bc50a13286011d3bc58402a861224f4468a132c6011d3018446424abb934b2a347a0456c8c072604032a612ad361276ab8095c0c2bd41233da2444ab859c021a4c509144524a132c6011d195d1033aa20118b95d0a13286011d1659c402a861225183af235160121a59b924032c612a914b26403aa2342eb55a347a0456c8c09aa24032a233ae9a29e405a2233269bd1e8149a0341657da28151a03496522a369b009ab8c2a322402ae61224f4522a132c6011d30095234088a5dcca222a132c6011d365a602094e819140118614a0a452ce710154cecb19e2c10094448d66ae0ea2ad27a0456c0c0611569b809ac0c2011ca1518644ad1b32602094e81914bb2602094e8191484af46a0c57a840030914cec71aeae8aac8151e0349a59a22a132c6011d55c2f2351a0121e53004e2560a626f20185584dcbba584bbab034960121a56008a14a8643ef1ba22a13286011d33005375604626eb7009035e62436ab546d47a0456c8c00185583892ba58ab322402a861224f75aa021a0c5091274d24032c612a919b096ab8095c0c2755240326612ad1742e021a4c5091420056638ca4d6120118a14a86442ef011ca132c644a91200569b0ca4d5d0,
  0xa3e4812ac60119154d8405a261228fb4544051e61224db4d8402a261228fb3e8812a260119300886852ee4c96d008c4831524baf501266809977a15400ae6811534b99401282519d26a216a3512342e2011cb23980142aa41a57302d45c88d1a60e2398ab0214408d271136ac00b6c8c2756c021a0c5091223980142ca41a55625c405a6612a9185dc021a4c50914008c4831524bad51010aab0933ddd0aa5c40326612ad1b4ea02094e8190d600954cecb19e2fb5580209509190f9c6ca132a6011c92018e4d6071aef2bd66021a0c5090f710166552a8cce3100c86d2cb2be33bae5033aa201189b468a13266011c96126ab01d4408d095e903396201189a5a4a13226011c901a42411d1b299501a82411d19a9972004c9bab13a5770118251a147a2570118251a0fa225750816ac5e93ccad0118251a517a2972004a8b2af3cd37011d0a984dbc90a95d6021a8e60911200559b1d13a577232754b80bbc0c201212b984d7d10a8100bba6af68cf3b4e2a132a6011c985ea021a4c5090f200568a98f3cd352004e9d6f13a56d7100baa67768cf110086442f47c9ab1008693af46c1692004c8d6ef3cd2bbd1b234162011c93004453ab19b137100c472a934b237100c472ac99b234508087cead2c4f7100868510b6c9f6011d05c8c36de88100c4832cb4ba740118e4d6071aef22326ab01d4408d00090ab10d3ab1d0011ccb08d1a29121008682a556a1f710086722555c1b73004453a71b3135030934c6cb19df4b51b234162011c9b522a13266011c9bc2a021a4c5090f038954de071adb2018506deaf2ad3312ac02228e81a4db18145be291b4b301190b09559190f008c453ab68b269008089bdb53c4ab711954c00bbc8c2610134c6cb19df42326ea815781848710154cd8b19e3601182519d4922171180d93d1759634030934d5c71aef0610154cecb19e2f011c251a16a224db32a0209509190f55a6020a8e8190da5db234162011c99b0968a80fa204695d7033aa201189611cab0214408d271190a8157918488100eab0479d94812ac0332b2811c9011cc15a68552270120c13aa855a6710086441cda4aeb55a6c13aa601209710169b0478d148100869398bbc2a9a5a2a13266011c9611d69a811a20461228032ad0711930118232ad09228f011c232992a22d1610134d5c71aef001a42551ecb222584ae021a8c5090f6100e4d6071aef210086442af6caeb1008693aad5c2e96100e4c2471aef4610154ba071aef2020546c8c55de0e50044832b24bae724d8ea8157818481100c9a9153c6cf0388cb08d38a9141100a8a2933becd308087cab12b6eb308176c26f2aea9,
  0x8901665662339698398021a56509146266405a2612a8f726a40326612ad175ea021a0c509129a6a40322612acfb3e8402a223326970086142aa44aed030954cecb19e2f83ae021a4c5091481a4013ae851195b228a13226011d36008232ad09228fb222a13266011d5bc1d235160121a58aac4051e61224d9b2c402a261228f30808b49aa8d1e5008c86d2cb2be334bac40326612a918aac40326233aa98b2c402a861224f7d2e812a2601193a2ac4049e61220da32c402a261224f4b26405a2612a8f4baa40326612ad1018526c2af2aee9008c86ca8b2bef130814b21aa8c9e523234b280f9204601046442f47c9ab0104a45a746be270104a45a326d1e7011934c6cb19df40388251a16a224dbd5c021a0c50912011d54de071adb2011954cecb19e2f0184464255bb92bb540e24d2a644e3201954cecb19e2f011934d5c71aef09c50a132a6011d761a74b90117a84871aacb10138a8489a8f17d8456d10033a12b808da204a0104644a0f6d2eb99d4c13aa8012172018e4c2471aef40184c51255bba09201954ba071aef21200a2522e65a671200c22a7075aa701046441d46caeb101169a8913d58e8540615daa449e585c06149aa451e5232caa01d2408d0a454815de0349a5611369b80bac0c261133ab80bbc0c2854c013ac85119385cc013aa851193b450a13266011d50088e9d6f13a56d0104693af46c1690088c8d6ef3cd2b01048959f05d1a7008d06deaf2ad334cd8403aa2342eb042f54b8833cd8ab25840522612a4f025c40326612a919c544032a233ae901048a5a325b5e771135bc00b6c8c212006851aebc9650104693aad5c2e96454405a6233aa9a3d4405a223326901046939945c2e9b4548151e0349a59a5c4032c612a911008c9d9493c68f9a58405a2612a8f100d26a2cb2be91bbd440522233269b45440326233aa91008a8d9133be8da458402ae61224f54584052e61224fa3d4404ae61220db458402a861224f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 2, 0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x211bd010a76202c54b02e5e30211bd410a76607ca0f034ec601a76100d3af00453e902e71c0111ce80d633606b1940358d281ac63008aa8005ce370050eb0074ab008bee6045f7401da2300b151403a57800988f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (31, 0x83c9303ee8821e70170e9c87071a3bc3746821ae77b03e660867c92c31e48417f23f0b62a704d6a9426b54615ecab0a30dc05186e428c36e13438c09a1c504b0a1c2277361026bd07f35383f9a901cc1dc0dbb9f06315802dcee4148516098aee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (21, 0x13438812cdd38b4da54204d7c2cd686166b428adc2a454beb6293e2e14a0268a04ee44b38062813b813d41009ae0204b3130248ae511b119089d2a042c1ec098afc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0xf3c2a454bedc445aa6237664915854054be7a44438d219b4b109dedc6cbeda415a9c20b6729015aa080ad4c3f344d1f5f650f6eb4479e15c3bcb911e78568ef36b074c178398adb1c30da8a9c7386ff08835da9f1b38f90d77120696ea234b75219b07a0cd83cc10a7b632612018ad6f0c3c3f85ea5882e8f4c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (65, 0x6467592d717c1637698d49e4e695de335276c1a5798490bad05056133176a412fb400d1e37e67dd822afc1219f798490bc924844cf32a72319b2aa0ca9d28654e6a3233a998f8db4a0ac1a61cedd316f309873b60c090105fce942f78fc957e08cb9e1ec5ef1fa2ebc3d173c3e4b6e75e5ae2f72ce7a495f3934b39e9658de1d2be73f15f3a60acee2055f8252a6d6f94dc3e4a5f0f45171fa242dd4127b768a0ac1e4f5e612773e793792f09952d84becda25189c927b75c8f0a3a485c0325083f927b7609087c247851e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0xa0ac366fdd6830240697f39a8acee226fdba63c36ed1bf6ea0da789850561737ef249812028f4c6da79f5573bc83d1bf7004f0dbb077907f37ee019b4f148ed1c127576d039317c141433ce9ceb26eaaea39fb4b1c3ce08e4c5ee70f3af375e261bf1338df899e6eaaf038baa81bf0f7ce1e7266fc3e1375e291b50804d93f346b0e09)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (43, 0x249055926bc1e9241a148704da3fa0552482a890e08e48dbaf249067d23a30a90e09e47f1aba27d2b913e9628e6221447715223bbbd1ac5088cee1344fa57a2db58913e96688ee2c451b23a27d31d11dde28777403cfaa6a19dfc10b9eb68477cc38b761a0dd600fe85368276c140b96e9f70c750083a27f429d3f3a9e9f70db0f9e6247bc1c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (50, 0x13cba6c9e5d784a2a4ea8199f928a91c8d61355033442819a2940cd089454a24a2a4c27fc59d3fe2d094549c4ff8b4a5152351ac4e89ff16d4ff8b5261be213fe2d69ff16c4a9a92a51528528a92e9e5d324f2eba27975213bd622945eee46b09a271d3f938e9fe966e8d4a2f82a517be533ead89775734a2f7f26dc81128bdda8d62714d7aa2267d5b930df129775754b3aa6254d4a928be08945ef8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x152e074acde13566f07aa5823552c11ca9609a54b04daa5827556a306a9609e55a8c2aab9a0550d02aa970545431aba9f14a94d9f50a57010523756a47969947ea42a3f52051785628bc29943ea20a1f511)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x6d76b036bb5899eead6d674af653a9e365b84d9cc4f2ce628458f8e6a49dd51b0dde2d7752b6b3a63b56d8f1ab6c8ed1e6846a7746a8bc5b1a9ea98d1e68a687a7fa8bc5ada6eaead2ef886977c4b479a21a1e9fca2f16a67bab728bc5b594ea88ce613567309a33989d19cc4e2cd549866af7cb35525d9abdf0cd54a266af82b3552859abe08ccb525665a9532fb72d94eaa29af55164b6e5b20e3618f71b0b765a6637a90b1bd4816dea3ea84fa859f756b170a75888386c3436c617bf8307df3181eb00bf73125f7a9eaf5997d79ee80bb6e8f5dbaa6aeb9ad49bc5c0b9a55a5c60e8add96ad6ecc68b3df012cfbc7a91babd23cb56b6f5325ab08ba917c056ac230b4611859f757acfbc516487a2b1f1ee587c33abfc22124ee5e59db9152378a2bb0f4523cc68ad057d),
      (4, 0x6e7bcbb61b8b1b7ef68d674b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (33, 0xe7f51073fa88b87c2b1c3e14ce9f21974f90c3a1ca11cfea24e6613e73314428bc5d543ea24e5ee497229c33914e119aa95ecd5f1071fabfb65b925c584f0e1f175702a57b817c41beccf6dd538146b09f37bc865baa70cdef2176ea9bfa358a21bde430dd5384)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (46, 0x1f5efb235e0071e78560ef36bc70c36cf5f5107cbbf80d771297aa19ef8e7597bbb683d98be079e4823bd14a1e79240ef36d470c368f5f513792bc93bb43b1daaa6cf3784c7823758d780e1e8f00ceed0eb76afb4bb1df61e6f0c8f050051af01a8d780dde4af28eecc4676aa9fbc7abcde08dee35dc5177bbffbbb3121dabee2ec77dd75fc263ab38b86bb89a35dc50)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x896077c66782877b9cc3bdfdb8c21eac5dc92e2cbf7aeed6e78ae3ce3bb5b0e29086f1340851dee700ef5d3477ae8912b932776a304231c3dd5aaa511d746776a314231c45d5aaa110c4f91af09e3c95e6e11a03eeadf8a1af1433bb7afdddbce508d01e846849bab7e1dd5bfc310c4ff1af141c3cd3186bc4d0f2579f84651dbab69f46bc3e0eed7e484651d3ab69de18720c35e1ee871e8dc345c060a7c3b0bc3b9871e8d4345c020a7c230c38fb85e1db42b61d1d5c069096e4484b73d3ab712a119876eadc4984661d3ab7112086ca2eed57e776abdc1f0c8e0f86e235e1631af0b0c1859ee0a79f106167a829e79c10d3520520750189a481c79f3fc433e0520730189a38047b13fc4395fe21b0fe916c7ec6923f24551f6231efb11687ec6913f24541f622ecfb1187),
      (4, 0x8e76e48ef5b663675211ab8ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x8f6df2c7b6f91dabf0aed5f8394bb7c4a1e045cbdab72cf468973a364b5e215cbdab92cf46c95fc334abb5cde4af0cf257bd8f6d8d3b554ce50f042f3784d937bf2bd1e009e6f0cb1edb1876afb34a5dbfe50f041276d7379bc3349bdee9e4af0ef257be916cc4bb554fa17b6e70bdbe785ed8d48b670245b5cd22d98a85ed0442f6dc217b6e30bdbe485edf2c2f6c6246903d11dd7292ad79c9182464690392460a292ad81c956c1648c14324609991a41049182224ab59924608791a41142f6efe45b55d0bdbbe90e3a8483207a41904521c74c90e3ad48320724190404059ce202d79c7f6ab880b3624059eb202cf41016c1480b606405acc792e983c975ca3db77eed54c88eb03cc75828a3ac1111d60688eb048c7b6ef9dabe331d606f8eb03c47582663ac1431d6087),
      (36, 0x9ab7ff0f3c91c79e47b34cf7e1e791f11b68248ac40b3362a2219ffdbc759f623af7111d7be76aaa8bc75a0623af6f11d7bd77bbfe4c9e1ce3fb5cced5f8994bb7bca1e0425ce8d531787995fc32bc95e01e4af6f1edbe776aaa74a1e04e60f0fb2bf84d7a3bfecb3d19a5ff0f32cf46a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x252ee273f6dbc9f7948cf7961a78cb0d39de928eb10e4ed7bee74a7df39edbc9c39488f3c2ac8db4984561f7219ffe4dfe11617b73abd50cc9b6fcecdb7c966dbe48bd50d085edae48b668617b6b64058ec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (57, 0x434385ae63f3d6f5d5ab39b5d581822ad239cd6738aab030475817fface6d7d6736b6b0304352ec03abb63b559ca36a2c35f504383aa6ec8d55555ea6bbc154dd90a9ae8054d771aa5d8035161b6a8b0d6d410e0a8b9d8744de5da7c5cc53a43028b9b4b45cd64a26ebed34f9c69984c74bd483a5ef71d2f7a1e97b0db4a3e4da4c797d20447e8f1473468f42a3c51c51a3c568b99bd44dceba1a18950d0c528583734141d610b0798922b868097d6248ae0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 2, 0, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 2, 0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x2bc2d915d6122)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1178
