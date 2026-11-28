module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0123

private def images : List Nat := [
  0x1880645e91adcc01206449632024a645e71a4065088c7c53371880932291ae06201cc9a46b7188064e291ac4a301109b4af648047191058c06201cc8a46b7c5a79a90201080540483b66e2020a120ed9b880730d01ae486c5e79a90201002520043ba2d8288093da71a4023388a4c66d03d238ada6010cc74c022aa2993080829e71a62958e6d7980471990010699a84801a4a645e5730d0008aa9a404309d36ad31000482317179d502024f69c69619d3008aa8a53158e6d7980401142645e74cc80128d07b66903da78a90201002220cc7c66b00046229af8a40a2020f69c696a5639be260126958e2d79804010c263a6b4c62f48e6b69804025638b5e60100a1208e6ce270104654a0d7a402228ce8a66d53080945e71a4041214c74e270104662a4f8a40048deb698040008053da71a4483020e9acad010c2649714bc482024a8bced01102549af3c448201528bced331d2008aa8a5c6102506aca90118a119309bc4a440062b66e10106548af8b0026188a4c5f29bda78a902011c2302134acad10144448ef6c106102127b4ab61a6e010698a84c01148849e70388c30a2892c02301105b4af320028399359402228ce4c66d01840741ab2a400510483bdb001840441ed2ac023020e4acad008c07452b2b448740062ae6c64c047191058c027188c5cd3101102339b35c64f835423008970206648ab1a542202124bced0408a1192e9b4101208c5cde713910010ec9ad86201d38a46b028c2239b34c402610ce4cd700198e010698a84a0111074da7340027315349400409502bcec008805412f3b4480120e5cda771a0c008aa9a480540464ba6d2018a119309be2d79e6a4080400046229b07a406730022aa290008a1192e8b4020110e5c5a750a48010ee8b480530483be7040a0e010ec9ac06009cc4c5650090e010ec8ac041198a7ca29000cc008aa7a40069dea4080401048531d289ccc1024e82ca9409d0018ab9b24f69e2a4080410144321f06cc023010e8acad00888331f28ac061018e82ca900944331f14cc022010a8bced5088044a2f3b40e1188a6ca292284064a0f3a4480115074da7338406424b2a4041198a849e91208082a4f3b4043094c9c52f,
  0x9008c50a0879d82010d07cd6913080549313bc440190a8c9ed0308a119309bcc2012087c9ab01848231738bcd0730022aa69008ce229b28a608101d23b4ab31002839335b40a230483be7030804741b35a4c01220e64d6501006129317b446011105cdaf0008c50a0879c06010485c1af00804339b15a40a120043ba2d02840440ef2b4003384a4c5a502040740ed2ac04009903bd2b320407424d2ac081188a6c9f111006441f36ac4a201128bced01002331f14ac44019c8941ab100ce82152694c20118e84d6931002732514ac4e301109acad1180443a335b4d01010a9bcad708c0932292ac061010a8bcad408c083a6b2b404128c87b671718408224d2ac06101c8834ab008c0732292ac04838d21ada8010c2741ab4cd422024c8a4ef9362f51c69201422018e9a4f100880532293bd02540043ba6d7c9238ada601000228483b62e01046521af8cc00120062adec5080441a6d7c4c01208a6be337c5239ada601080128c87b671000462216d7c404119489b5f100806512297b44a011069c1af9b5e78a56400806102087b4ab120065126c8bd52010464c1af03046221727c5422024c4c4ef0308a120ef9c050019049a9ed010c2639734c40a010464c1af01046521b27c400010464b96d00046221706bc04119489c1af200c2532714bc04119105b5f220048339ab8c8041190e5cdb0008062292f6c0480188c5c5f20104643a2b6ce0e120043b26b12804339336c24d79e295900201048339ab8c802301917a4ab50880646693bc48010cc7c573010c26466b4bc02710d04adb2338408224d2ac806395319e282026c544677a0c083848595b3330407424b2a402610ce8a573120c074e2b2b4ce101128b4ab011029416d3bc0440a135b4ef011025426d3bc04828483b66e610c07424b1a404730d01ae48408c074e2b2b593338022aa2910184545277ca2f49e6b690028ad239b98401848540043ba6d02d238b984018062384a4c66d00184724e35c004338485b671009c6231698c8c040a0d795730104a341ed9a4028208a69df31014443e276cd06101d0934ab030047191058c043018e82c6912152010ee8b4ce648041a62a12080532713bc0c338022aa29,
  0x31002732334ac12510483bdb06008e50a4889dc2010c88c9ab32040849ed2ac50301125b4af31002649f14ac4e302134acad]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4920 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4921 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4922 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4923 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4924 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4925 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (6, 0x2ef13024bf601852a0149cf008bf60009cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4926 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (14, 0x800950787c30787d5072ea3069ac00671c305c2070530ed038b07038af804c2a50431d0038af503547f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4927 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x88bed0149cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4928 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (26, 0xfcfbf0fcb4511488e10d6ce0fc5651041160fc2ec0f2ea7072ea40ef1be0e729d0df1b40d719a0bc3a40ce0730c02d30c02e00c0b2f0bc7cf0bc7c10b72fc0af17b088bd40a4be109f0b40930d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4929 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4930 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x1a03ac199cbc191ab918af06182eb517997403502d17098d16c94416089015c3a915c7d3155c80155c7c1494aa145ab613b2a1134bd312c52203548412726411b1bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4931 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (42, 0x274abd274c070800942689a0260acd25d0e9250a7a24d67724d67924016623c2db23206422e37521aea02202771de32d21aea1201a54214a13214a12214a14209e44209e3a15c7cb201a221f96861f6a4b072ea21e9d6413b2921c32351c33341e7434134bd01de3a40354831d59fb1cb1091c33331bb3141b71e41af1be)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4932 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4933 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (41, 0x787ae0787bc32411231d66a0787cc31606d30de4430de4730de48301c5e0716860716872fb2922f42922ef2422e70f52e70f32e70f629c2e02d607329c2d32c43a42de5d729c2e52d60741e9d0c29c2d82c43a52c9c662c43a92bf37f29c2e82b136f29c2ed2ac9df2a5c6029c2dc290c3c28cc3d28709527f094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4934 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (25, 0xfcfb80fcb3a1049410f16cd0fc5641041150fc2e40f16ce07168f2ef1e40e729b0df1b332b19d0bc3a207168e0c02d40c02e10c0b300bc7cd0bc7be2fb2990af17a290c340930b30930b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4935 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4936 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (75, 0xc0fb43a968c0bc7b03a968d32411032410c3a0110324111398945395d36395d3507167b07167f1a039e23c2d707167621967421967721967936569a23129a3896d707167c3896d607167d07167e2fb29138724f2b136c21967813b28a29c56437c1152c439e37c10d29c56537c11637016636f11e2e70f429c2e436567629c2d71a03a135606535c0eb2c43a13560662c43a72c43ae29c2ec35606429c2db2c43ac29c2e11f968e29c2d42c43a22de5d229c2e72d606c1e9d0d29c2da2c43a33496a62c43a813b29a29c2e92b137429c2f03414962d606b29c2df33d6ca331c6a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4937 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4938 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4939 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (18, 0x1a07d73edb853f25343edb873e63e63edb863e63e13dda313d63ed3cda3a155a9f155a9b3c54aa3b9c3f3b731b134be312c52603547d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4940 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x1a03ae199cbd3f24e840af89252f06035c0203502b24d69416c94316089115c3a815c7d2155e031e9d343c54b0199cbe13b2a2134bda12c5230354814072a03ff312)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4941 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (6, 0x41d2a23d64033cda9e4116963d63ee3cda3b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4942 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (70, 0x4116744c09424b5d334baf344116684b5d324aef044a568f4a6ea441169549aa4e49aa5024d6741a03a7232066496fb848af5d459c011de37524eea0035c0103502a24d69516c94216088f48606615c3a748693715c7d11f968f1f6a4e156f341e9d3313b29f47b47e134bd71de3c20354804729c23ff47240729f46f34524d6681a07d1232937452375412ea045902a4594804523c24669c21de3fc412e9f45947c4523df449c5d44488f438bd7438bdd1faea41f6a50432f041e9d3242b345423472134bdd1de3df03547c2a5c5d423470)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4943 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4944 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (39, 0x274afe519c02199cc0526a53274c433c6a250800964f8278526a514ec9ba4e1a48519c01199cbf509cbd5124e84f8277509cbc4e1ab9274cd34eca78274a865059744f50844f4be02c8bf23c6a1f0800974f827b4f4bde4ec9944e1a472609dd4094ae2509c04dc9dd4d499f00899f4cc9c0250995)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4945 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4946 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4947 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (16, 0x57050b4ececc330a8b56c0a65647d555dac0556ea31bb1c35482075470ed539ac8539ac04ec50b33024453423452808b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4948 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (12, 0x5942442c47d5594a8b28709c58822d58408b2502344d42074d422d57b0ed2680a6250140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4949 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4950 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4951 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (44, 0x518eb65c8ae22602924091994085d34dc292615e485fa3fc60ee9f209e486032425c73361e74511b72425e1c5e51947c5fa3df5e1c5d5f5b863c63e15ec27b5e1c605d82dc27453751947d5d05265c73375c829d5c72385bc2ad0c02e85bcaf35b70945a40d200822d0082074cc2345af0ed0000c651947f04311500830e5a40d55980d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4952 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (44, 0xc0fbb3a96733a011167529b66c7b3395d6707166a2196682fb28a6630f423206d2c47cc3569372c47d12c47d72c47cd2c47ce65d4d72c47d213b29936f17a33d6ba65c3790c02e90c0b3f65309562419964e29e31693963c7ca0787ca63c7b430de3a645a2263c7cb631a0062f1092c47cf2c47d0624a192c47d361b2fc36f17b28709d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4953 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4954 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (35, 0x4116786a648e68239b4a5687682b75615e475194805fa3c23de9c25f5b873c63e65ec27841e06b5d82df27454f5194815d05235c73356985ca5c7236691a005194835fa3a46919fb5f5b793e63dd3c63dd68eec1682385682b6a2c85025194845d052267b30e2c8222)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4955 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (52, 0x518eb751902b526a552750df6e2bae51902a5f5b8551253469918f518eb851902d4f4bdc2c8a6f6e2bad4090e94dcacd4cca7a4116774116796b8a124b5d64556ea24a56866dc1666b8a1349aa4b615e445fa37560eea05ec2774860645d82db6031e45c73346d34344072925c7235615e3a6cda221a07cb5fa32d60eea16cda544594834523a46c19fb6b8a14438bd06b31be5c73330673146af109)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4956 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4957 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4958 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (17, 0x6fca8b738ecc73450b7280a67202a57202be7202af7085427009c871f1d06ec0c67100d47085437009d06fc9d06f45436ec0d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4959 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (48, 0x83d18f831b8582e534822a55816bae8190df7f0bdc816bad80ca6f80502a80502b80502d804eb7804eb87fdc3f7e9c577f0be27e90847e908a7e90867e1c6a734a787990337dcb407d2baf7c8a867bceb87c56d77bca147b08c67b08c77b08c5785c667aeb887a0b2d798a1970853c79548878b31b78450277f34577731276b1bf76737f75b4247532fd74b19d74719a)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0123
