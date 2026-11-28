module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0500

private def images : List Nat := [
  0x50a4801187744805304889df340a0e0114764c06009cc2262b0090e01147644041198a43e51000cc0090553c0069dea2a04001048530ce944cc1024e44165409d0019a55ce4f69e2a2a040101443224f834023010e64565008883314f944061018e44165009443324f8a4022010a645e7508804499179c0e1188a43651228406491079c480115033a6d3384064112594041198a4424f120808299279c043094c74e293008e1220b6cc40220ce9b5711220071993595840495148cef2004c33a514acce8300458d33308088364f2ac4603a0b9a4ad008c822a4d7c4c020a0893dab100864426b6bcc01120e9a56d0118a122277cc02401c66456500940419d16940252006795b10100c545233bc002184882daf30044732514ac403110a945ed80900719935940020986745690180e1220b2b400110cc83d2b02890121e76cd4020a0874da7600867411258dc68018454d23008ca2324f8a58404dc989c6b019c222a4d8a404608c893e0b141c80114764c02401447458703986009055445043806695733081072e4d2a4061388c9ad310205022a4d3bc440290f944ed6c9f02a04032c0020948745a70104663a6b4c4480120a93ced0104853e6d3c5f269e291ac800008a121e76c4003300458d2f018027220d2ac024380669571000462322b4be2d79e691ac800080442a0f3b40069de91ac802300a9450f38c0221a0e9a56d20150121e76cc80638d048d7212a48019e56c4045304672613009062326b8bc046184882e4f6100e9a60b19dc40418992c6771a0c011634cc024280461dd10398030951414402221279dab1220e019a55cc067300458d31018828224f6ac041399382d27301c222a4d8a4404188c9ae2f201823224f82d4262006895f32014c119c984c04131d389d2b201861220b93cc02404892daf100ca2324f8a4003104a8a5ed12140819d36944a6010684de5008c4532698bc806284889df3019c412a698b406209c884dab0088643a515b50283806695730114261a1372440228c8945ed3005023a4d5a4046094884de7008c442a517b402410cc93e2b0100a6450f38c003088a835e9000823220f6ac0e30184545232014261a13724806094884de7,
  0x110284dcb69c044095074da70120a121e76cd84301d044963011cc341235c902301d36456564cce0090554440611519a4ef8a5e79b0aa1022b48e6e3b080121500118774c0b48e2e3b0800188e129898cc00611c989c6b010ce1220b6cc027188c9ad31301028364f2ac04128d043db300a0822a4d3bc405110f944ed41840741526940c011c61220b010c06391058c485480461dd133992011634c4482014c74e27030ce00905544062019153d23730048184892c809299143ce3019422324f8a5c62024c54523818807315348dc62019354523128c0441d369592011c61220b018807315148df169e6a2a0402020a121e76cc80730d048d726c5e79a8a8100025200461dd18288093d0d38c023388a6263303d238acad300cc74c0241551930808290f38e2958e6d2bcc071990011634cc4801a4a2322f730d00090554c04309d38356900048230cb8bd502024f434e3619d3009055453158e6d2bcc0011426464f3a480128d043db303da78a8a810002220cc53e33000462290d7c40a2020f434e36a5639bcb13026958e2d2bcc0010c263a135a62f48e6b2b4c0025638b4af3000a1208e3367101046549106bc02228ce64533530809450f38c041214c33a7101046629127c40048deb2b4c00008053d0d38c483020e64d65010c2649cb8a4482024a645e70110254a0d79c4820152645e7331d200905545c610250435650118a119c984c4a44006795b310106549a57c4026188a9a62f9bda78a8a8101c230213625651014444a277b5061021253da561a6e011634c44c011483424f0388c30951448023011072da5320028388c9ac02228ce62633018407410d594005104889ded018404414f694023020e62565008c07458959448740066957364c047184882c027188c82e690110233a0d9ae4f8354241804702066490558d4220212625e70408a1198974c101208c32e6f139100114764d86201d354523028c223a0d9a402610ce8a66b0198e011634c44a0111033a6d340027308a9a40040950695e7008805418979c480120e32e6d71a0c0090554c8054046625d32018a119c984e2d79e6a2a040000462290d83c0673002415510008a11989744020110e32e2d,
  0x10464426b6bc80120ce9b5710104643a2b9b4020188a8a5ed120062326b8bc041190e9456d838480114764c4a010ce8a66d935e78a46b20004120ce9b571008c06454f495422019174d27120043324f8ac043099174d69009c4342695b4ce10208549a52018e54d233c4809b15148cef3020e1224b2b4cc101d0449650098433a514ac48301d36456533840449516940440a5072da7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20000 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (17, 0x71a080607c00607c206c9a00607d0058bd0052b6a04abad044bdc038a6f034a7a02f33302731401b30e0172fd008bd3004be2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20001 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (27, 0xfa3c40ccb330ccb3c0f2a510eda480e09ba0d9aba0d25d70cc2e50c6a500bda9f058bd70b63ed0aea1f044be0038bf20349c00a347209d3740802f0096d0e080b4408aa1d080b49079a3b008bda004be6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20002 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20003 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (27, 0x12968d080fbe080fc217db7817db77081b84174c3d168947165d66139d0c15a0741542d8139d3214af04145a9b139d35139d3709d36c1324751296b8079a9e12725011b2ff0894a5110c3c1083a510329e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20004 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20005 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (26, 0x80565168116080fbf1d8be11d088e1ccbd415a0731542d31c6ea41bb1b41083a41296ce10329d0ccb2f0cc2e00802ec080b451b30b40607c10607cf1ab2fc1a317b19b1be196ea718b19a1870d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20006 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20007 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x268944259c7c26498d259c802103a925597424d4aa245cbc23dab9231ab622c3ac036f0622326421f2a12107d320102d2085222014841fc8901f0bd31eeeb51e71bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20008 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (39, 0x31c89131c88f32da3132099f31c89004508a045c57045084311c3f30d08630cbe23016d728c8c729d0332f94882f453c28c8c6291c662eca862e2b88154b2d148a782ddc6a2d6baf2c8b402c719d2bf4240a33122b337f2ab3452a731b29ca19200a14200eb829050228c8c528319a27f2fd2771bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20009 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20010 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20011 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20012 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20013 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20014 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (6, 0x35ef13354bf634852a3449cf338bf63309cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20015 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (14, 0x3b00953a87c33a87d53a2ea3399ac03971c338c2073830ed368b07368af837c2a53731d0368af536547f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20016 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x3b8bed3449cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20017 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (26, 0x42cfbf42cb4544488e43d6ce42c56543411642c2ec422ea73a2ea441f1be41729d40f1b440719a3ec3a43fe0733f02d33f02e03f0b2f3ec7cf3ec7c13e72fc3df17b3b8bd43d4be13cf0b43c30d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20018 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20019 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x4d03ac4c9cbc4c1ab94baf064b2eb54a997436502d4a098d49c94449089048c3a948c7d3485c80485c7c4794aa475ab646b2a1464bd345c52236548445726444b1bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20020 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (42, 0x5a4abd5a4c073b00945989a0590acd58d0e9580a7a57d67757d67957016656c2db56206455e37554aea055027750e32d54aea1531a54544a13544a12544a14539e44539e3a48c7cb531a22529686526a4b3a2ea2519d6446b2924f32354f3334517434464bd050e3a43654835059fb4fb1094f33334eb3144e71e44df1be)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20021 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20022 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (41, 0x3a87ae3a87bc65411264d66a3a87cc64606d63de4463de4763de48631c5e3a16863a168762b29262429261f2426170f56170f36170f65cc2e06060735cc2d35f43a460e5d75cc2e5606074519d0c5cc2d85f43a55f9c665f43a95ef37f5cc2e85e136f5cc2ed5dc9df5d5c605cc2dc5c0c3c5bcc3d5b70955af094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20023 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (25, 0x42cfb842cb3a4349414216cd42c56443411542c2e44216ce3a168f61f1e441729b40f1b365b19d3ec3a23a168e3f02d43f02e13f0b303ec7cd3ec7be62b2993df17a5c0c343c30b33c30b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20024 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20025 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (75, 0x3f0fb46d168c3ec7b06d168d65411065410c1681106541116c89456c5d366c5d353a167b3a167f4d039e56c2d73a167654967454967754967969569a56129a6b96d73a167c6b96d63a167d3a167e62b2916b724f5e136c54967846b28a5cc5646ac1155f439e6ac10d5cc5656ac1166a016669f11e6170f45cc2e46956765cc2d74d03a168606568c0eb5f43a16860665f43a75f43ae5cc2ec6860645cc2db5f43ac5cc2e152968e5cc2d45f43a260e5d25cc2e760606c519d0d5cc2da5f43a36796a65f43a846b29a5cc2e95e13745cc2f067149660606b5cc2df66d6ca661c6a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20026 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20027 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20028 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (18, 0x4d07d7715b8571a534715b8770e3e6715b8670e3e1705a316fe3ed6f5a3a485a9f485a9b6ed4aa6e1c3f6df31b464be345c52636547d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20029 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x4d03ae4c9cbd71a4e8732f89582f06365c0236502b57d69449c94349089148c3a848c7d2485e03519d346ed4b04c9cbe46b2a2464bda45c52336548172f2a0727312)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20030 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (6, 0x7452a26fe4036f5a9e7396966fe3ee6f5a3b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20031 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (70, 0x7396747e89427ddd337e2f347396687ddd327d6f047cd68f7ceea47396957c2a4e7c2a5057d6744d03a75620667bafb87b2f5d781c0150e37557eea0365c0136502a57d69549c94249088f7ae06648c3a77ae93748c7d152968f526a4e486f34519d3346b29f7a347e464bd750e3c236548079a9c272747272f29f79734557d6684d07d156293777a37573aea078102a78148077a3c278e9c250e3fc73ae9f78147c77a3df771c5d76c88f760bd7760bdd52aea4526a5075af04519d3275334574b472464bdd50e3df36547c5d5c5d74b470)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20032 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20033 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (39, 0x5a4afe841c024c9cc084ea535a4c436eea253b009682027884ea518149ba809a48841c014c9cbf831cbd83a4e8820277831cbc809ab95a4cd3814a785a4a8682d97481d08481cbe05f8bf26eea1f3b009782027b81cbde814994809a475909dd7314ae5809c08049dd7fc99f33899f7f49c0580995)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20034 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20035 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20036 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (16, 0x89850b814ecc660a8b8940a688c7d5885ac087eea34eb1c387020786f0ed861ac8861ac081450b66024485c23485008b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20037 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (12, 0x8bc2445f47d58bca8b5b709c8b022d8ac08b5802347fc2077fc22d8a30ed5980a6580140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20038 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20039 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0500
