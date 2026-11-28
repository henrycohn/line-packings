module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1177

private def images : List Nat := [
  0x104e3558b85d330104c3566b75d310088664249bb974011cc9a851bd106ad9c021a125090d5a5d024ae201a8d232754b80bbc0c210094549077ddb001a50bb8834d58a2326ab01d4408d0011d0a984dbc90a129802229781a4f925d02516201acd011d0b094d919141224032ad57119101a42411d1b2995011ccb08d1a2912100ca459858d26e011c232acd92291008c472ac99b23410088552477d9b00080a24e29654ef0104e3315785533a3e56544e023123bbe54544e02312364ea0209578190f0105035eaf93569011934d5c71aef003886142f4449aba4d80209568190fa4660209567190d011d7ac0c35b648b4660209557190d2018e4d6071aef2b4e20219d45090d710166552a8cce37566021a165090dab65682c60239270118251a177a255100c86d2cb2be332400e6552ab4ce330290938834dd8aaa58e242e201a4b2381092d34bb46775a6021a145090d859c021a545090d2381664d2aa44e30104e3566d85d691014644a056d2ee20190748c35de880088674a89bc16d2018eac0c35de483424013ab6511891290033296811d3201ccb08d1a2912849c021a965090da455664ce0239235522020a567190daae1674c6023127b44f4549e0121a501186141d444aeb01186142af44aeba45f654ce023123011c232997922910118614a0f452eb2004c555c79a6f0bc4f4549e0121a500906811559b996451a205a2e22a672004caba074aef2710154cd8b19e36610134c6cb19df410088a4a076aeeebc5f454ce0231239a47665220229e7711954c00bbc8c29180dbbe83596282326ea81578184844ae2051ec22a2750811bbd07995b40118251a0fa22572004ab31c79a6b03004e25613626eb100ca25249646ef232768a80fa20460119071855b490aa3260209568190f5326020a968190f0090451a13b31d59416021a966090f100ca259136468fb3260209558190f2004c356cb7267101182519d7922153004e24e16626ab030934d5c71aef0610154cecb19e2f011c251a16a224d0118613ab2442eb6008a15a7443e2703897ac0c35b6489a47675560341a51224032a96711910118232a978224f610168d1433be4801a42551ecb2225342e013a7451189742a021a565090d0118a15a32451e7011ca1327445a276100e4d6071aef2610154ba071aef21008693aad5c2e96100e4c2471aef4710169b1433c68802052bc0c55d5cc2080a7daad3c669030969b8c35d60824d8ea8157818485c9b6854602392703094b88d17a9129aa36654e023923ac9b682c6023927308176c26f2aea9308126c2af2aee9118126a2cb2be91bc9b582c6023927118086ca8b2bef1,
  0x1046441d46caeb43c4604aec242ab934c20228e22ad18344605aaa23a6993446042ea23aa9611369b80bac0c261133ab80bbc0c2644c4052e812a4f1200a2522e65a672398ab0214408d22020eb30479d148854c2022ec22a4f440c204aec22a8f754c2042ea2224d0104e3518b85a690104c3522b75a6934808151ec55a2512808359f0951a50088664249abaeb44846042ec23aab85cc20224c22a8fab84605a6a23229bc04603aaa23269b404603aaa232697404605aaa23269b38460526a2322954444032b233ae98b2c020955719129b1c02095781914ab8c40326812ad14098604aae241770094464247bb934740c4032a812ad3bc012351aa121e5646c02095571912010ca14a8d43ef185c12351aa121e574cc4032c812a9165a80219d2509107598021a1450912008ca24a09652ef010ca14a8d442ef754c40326812ad1100ca25a8964e2f01196740c35d6487100b826b768cf37d256544e023123bca1453ce0231236008232a97921f1008d2451457de2c3004e256f164d2b70086142f4449ab01850955c55dd2c30808545f5b4cad20808b466b6bcf520808a3e2bbb4f311814bbe295b4b33004453ab19b137100c472a934b237008c8959457d22c1adb78552023a671a67575d60341a50118eac0c35de481008674a895c1b6100c4832cb4ba74011cc9d9433c6889a1e202ab0232e7521e205a70232a7008086c66b2bcf58ddf454ce023123a5df2544e02312310086722555c1b73004453a71b313511816a3e295b4b330808b3db59c4ab030934c6cb19df411814935e9bacb17d2e8149a401a0b038954de071adb2ac25672c6023127bc25572c6023127aba6021a165090d030969d1433c5e8018506deaf2ad3304086959036d1ea12a802225671a0d01a02411d7a2993008c453ab68b269049b582c60239276008a15a32451e71100a64e29bd4ef1100ab45e9acced01a82411d19a9972004c8ceaf3a5778100bba6af68cf37100baa67768cf171015b257199c6d10088b52477b57012ac02225571a0d10088b4a076d16e50816ac5e93ccad0118251a517a29700944642474baf42004a7cead3c5372004a8b2af3cd3758d36855a0349e59c5f6554e02312389e76551e0121a58be9654ce0231238556021a566090f200568a98f3cd352004e9d6f13a56d9369782c602392710086442f47c9ab1008693af46c1692004c8d6ef3cd2b0089575e074adb2201934c6cb19df40104e35ead82d330089565dc79a5701aeb674d2023227008d7855c55a66c01a16ab8834cd8a04082622c79a9f404d80209558190f58ef574d20232271280833e37a34b389ed4549e0121a5,
  0x61017a452a93ce365a60219d45091071a04032a812ad368906042ea23a758b2602095771914b3260219d4509107101664d2aa44e340946042ec23a75819c2022ac22a5771982042aa22257100903491575d6d732a021a1650912819c20224c22a976008613ab2442eb5322020a9671912bb65582c602392701046442f47c9ab8cd802095771914bc0c20224c22a8f011d54de071adb2a4956644e0239230388251a16a224dacd80219d6509104081235dae8556592046042ec23aab6c8c20228e22ad1010ca152cd43e3364dc0209568191464dc0209578191464c4403af434169202ac4ba071aef201242519d56a2166126ab01d4408d03410013ad4511937418021a565091401a02411d7929940124251995821d68190013a565119500a8a410d3b31d0bc55464ce023923754c4032c812a33010ca152cd449f158e17755202326720234559834cdc610292440c55ddcc01146141cd44af50122ca284fbc906302e4642435ba8801ab0b088f9214c00ae89188bac1cc231369b80bac0c20126eb184dac10a01af0ab8834cd8a00ae8928878d18e01a6eb1051a314801a42411d1a299600aeaa10c99b1d0adc0e24d2a644e3b540e24d2a644e30126eb094d8191400ae6811499b9940126cb08cfa29100104e35e6d82ea91a5d685560349a5a45802095671912b458020955719128d15664ce02392371136ac00b6c8c248dd585d60349a548dd685560349a5934c2022ee22a9153c4405a70332a9754c0132d2411512018e4c2471aef4434c204aee22a9182cc204aec2228f7558021a1650912]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0xd1e92068f494347b501a3da90b93b2864f4941ab5de18a7650c9ed48632b181ab5fc174ac609702383bd08c2cc43c15d28a06b64e0517b0027a1fe12e05b08f5b303bd09421d7c60f3641077a23035b27818ec0e0bf6340567cd823c3b0139eb408f0e003b761019d59c06852c05f0bb02f85e00b0c3008839c03429700f85f80b0d9003e18000c1b5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (89, 0x44d28a1fba1190daf8c7ee84a426b661cb0238e5816c70a1fe415ec020764e0cf887881d93c3f74461f5b208f74a0c7ba5083dd2811ee9410d375dc69bae63b776317b8b40cb9a0865cd0c22680117b9cf0f1db4876eec83aef9111319c8bdc5ac5edc5e34dd351a6e988e5818c72c0c83960701cb0388e581cc70a26e3960741c289c8dc6a8c6ca8b836545d1b2f5b0d97adc65ccfa2268031afaf18898d0069ba9434dd4719f10d0cf887465cd0032e6851134030bdce7c62ec5c307528175a8d0898d145ee2de2eb52016e14b0b70a5c58836a25430c15a7ad0abbb0853e17829f0bb1478760a3c3804fec0e2675671278600950d9049e17e2376341127cd88707384191841f6fff0f3752875230839dffe1beea5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x23717191b8b388bc5c645e2ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (60, 0x337915995b728c991a861e493306f7b18d6418c5e11461e49230775317f92508dc69445e34a2f75b817bb064ba8b565d45ac2e7abf16d19e8b69f6a5af1ac2cb7201630934a6a6cc52610c2bfab5159ded4aaeec454757b29a9b39498434a3eaa45062e827ba3793bd2e89ee8ea4ef4bd26e05c933b8d89b72264cee3025ec231178ce88bc67c45e33c0a2a3712184c88bc67045e33922f19e9178cec97b08a4a718524b74a125ba4028bd9648626f23baa291dd5308eea9e47754a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (63, 0x22fb6cd14a1ea8938d6445c6b99323290fc74862f0894321c9983bbe8c5e10e62f08842ace9a11e0f9070a665eeb684171df9fcd8e903ea1e80f6cd3f9b229f86a0c9ee8f24ef4cd3ecee7933bc04f6a6a67c70f03da9aa1e9e074f3ccc65254693cf3309d7ce90a4bd8a75f1ae3c12ab9dd7544eccce252546a3afc041d3c7a0e6f07a72f0ef38bb959c36e6cdee3646ef31c36f31d9b0f95ca4bd8c6b3a4017b7871a815dcd08cde674668349a921a119c0ce8cd2684fab33a7d19a4d4a4d09f58674fa4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (67, 0x109adc084d832426b681dbbb10bdb8d93c8172a3f7b54d3a5ea67d1d545c5d036610c1b3086a85d5a934e97499f46f503aa919d4d98cea6ce9ff57b17b718278e44d3bc77e15f6cd17b780a70773d36ea1e9a74cd4cfa3ca626a0d2f6c7497b64523719f1d7ba508dc67a92754f23719d259c6148dc67292754c4ab09925589bd29b08c94d84523719c249d51526a8dc935ecb23719e1d7ba408dc67692754a29a33414d3e8ca68cd2534fa42da33796d3eacb68ce05b4fac48da92246d4a521db948ff22b09e87aa39b6cd1a71ae8cb8d6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (88, 0x67f5ceb454da59b879ecfeb946a21268a7c6b1a7dc80d2757e68a33d3453ed5a08b56d045ac67f631b3b07199b7d54cc65f265a153329d4d193eef4b465e7647b1f2c797c98fea68c6c2a6561f553150719897caec3f1e8613b95b07bc39817480bf731c5f331d9f1c3bd7af07a7666633cf3389bdce90ebe364775b9b3b33309bde02178f03a72f0f0386ea89bdc6b9770aeeba54695d2a352e97b1574bd8cb953545ca9a9ae2955d6f83a8a6e5935b7c342d5dee568cb26b465cc5372e62cfdee565eee2b1d90602f845079ba983a91a8b0e4935872490797bd95fc928ae536956b5ceab5ae5158879eabf83e5571d2017c2200be10e05f08954ece9879bbe95187261d48ca53c299a9b979d4aeef4a4763e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (10, 0x1b08dead945d96c29d9b6b283db08de8d945d76c29d8b5dd625ad8a96d5cbc6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x6ef25bb739a9db6b546db5aa5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (10, 0x1ca809ae54085727172b8fc2b9c59722e1f7f9707c2237f6a7dbcb54cde5a9c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (21, 0xe99e5774cf3139a59d1cd2ce0e89d5f744eaeb9a59cdd13ab6ea970a74cedb3a676d5cf3ad2e6967773cec9b9a5a69cd2d3ae89d8173cecab9a5a7dcf3b22e69699)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x3eb1ed5e68d1ef209e56c236b3eb1eedf39086f9c8477c7acdbcd1a39e413c8f1210d7779ecb613f9deeed2adaf6d5767234bb38f89d697ecf65d2f79a3513c82aa5b08daaf5736e7671f3bd12ac899e254f346a17905543c4847de023b0ef73d37779ed3613f91db35324cedfb267896bb391add9c7cceb4bf4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (71, 0x427589204a469048fd4802386427589e10aecf075626842bdd40948ce021faf005014842ba54215eee10ae810857b483ab3fbd95dfe04a479048fd3802385b95dce1fde355065ae882baff40fcf7204a4770252268247ec4043f1e00a0250050177bbb48b95dcdcbdd43b03f3de7f785cbfbc6a4bdd43cfef1a57eadf0bf56fa48ba4a502522e8087e94011c288ba4a245d25422e92991dc64204a45b010fd180280891dc6488ee322ff6d537f78d13f56f71f97a44fbc1557e5e90bef054df97b4cfbc1a07e5ed2bf2f665f7833cfbc1927e5ea93ef05a9f97aa2fbc168)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (9, 0x10e23c37eaf1843561ae17c98a64c79185f26243392d217c98d0a6e4c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (36, 0x6c29e9c21de0649ee34d853d191e3c213dd1f09de9584dc0b7267702b614f3e45de35219854900d48c7dad1a3ed6991e64048ef9e746b91023996251b63bb8d7222c67a47633c811184e2f8c2719c5ef6d62b9a5d164ab38ae6979d999de29c76113efd38977664479486207b670f6418)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x95e92acb199ba54aaac45e80122f4014af495c8edd272a5f8e23b74691dba50eca3b129c6809422d9c9f579a4d82b1256e81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (18, 0x210aeb12f78362f751111dc6d4eca197085d12842ebfc217600eca19512efad8977adcbbb3ce25deb32eecf43b28669174d8225deab2d62f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (10, 0x265d43931f0eb98787943561c617c5d064c7a585f173c338b8617c5d30a6e8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (23, 0x4f7cbea78db34fbc1787eaf2a3dd43adf7811cfef0db7eaf064ef949666bc87335e2f9aeb72cef948e749daf39d6d39c341ccdd7bae6c8c07335df89aec424d7de1a69cbeb335e31)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 0, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (21, 0x13f25369f9292d26ed5a91ca453ee41ba3a2ff501398a8e8bf946eec5a2f15750139728614b7414738a22557d0c29468555f341504ea025f1cfc94727dca3f3ee514)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 6, 2, 0, 2, 0, 1] 8 191 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x14ce32aa0a39d52d181282a7d34ace38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 2, 0, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1177
