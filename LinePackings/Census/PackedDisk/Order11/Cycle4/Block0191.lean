module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0191

private def images : List Nat := [
  0xce2327058d20208ca63a154ce12719020308aa0044519949452e041c64080c22a557404c3010454eb3709860208a8d26e130c041151756026180822a73ab84c301045440e809860208a9826e130c04115100090121cd9acc020a0a44aad3bc001388884da75526e02cc22220d5c1c091844451b21019033aa92ac0c2484883eab34172138c04119514a0e01989aa8801019033a692ac0e60206111125818281112abcea02e0271808232755c04e3010464d7570206111126aeb0034c22224f855c059844449b59b80b3088883413701661111068082830ceaad337558081844449749b00e3088882eb3601c6111105808c708d05d6485d5a28180823a60141c0331335120b70246111146d56e040c22224daada28180823a605b810308889364b801a6111147c96d140c0411d5ac1c059844449b3ab00e3088882eae60206111125826c038c22220b00180718444416403146121f2ac080628c244a1574e23aa5ec59804981843090a855c003086121509b9c0610c242a5584dcc310028228a1301433a714957588e697b166012331d52f62cc0202239a5ec598049ae8071844441b35d44e301046440b989c60208c88173038c22220d008123322f4956b9d00e3088883404154d09b56974e34030c2221cba464061844439755cc0e3088883400881661110e6ceb1030c2221cb0022061844439748cc4c3010453e71a89860208a78233130c04114f0105443a7169d401189162912abe156bc4891d4400082a99d35a62c001627180823233ac40e308886ac489400672eac2566b138c04119182ea09184443db55cc10308887b410981661110f6900a909106d5c67566081844435609c40e308886ac0e982061110d5d271038c2221ab0114e11a13ab510acc0b308887b5d4982061110d588c0ac1cb495b2011521220dab8c011a44451af8a80234088955af5026b138c041191100d422a4f6c10b85412308887b572a81a6111117808c909107d566a4d62718082323582c4e3010464e15589c60208c9820b138c0411939d5627180823233a440b308887b6b0981661110f6ce91038c2221aba3a6081844435749440e308886aeae982061110d5ba93130c041151008d02224dabd5474c4c301045466ea89860208a8bab3130c04115103a626180822a349c44c3010453e74709860208a8800e130c0411510000261808229ee9d04c3010454651a89860208a780808090e6cd66,
  0x8053102351d380006700486c144001027180a23220038c81018454080540c2455d362050518049328e2014c119d3a410402a46122b06b84801254532277900ca08ce8cd682018e11a13aad002090c5524f3c40412154941a779802411d09556c12a48200d07518201a04522b27b00453102351d38080641152855eca4d6c838c400902019c4442756a840228c884aad7000451848941ae019cc10091549000118233a335a008819420388c900023118e84d2a33a0820052551825490401a0eab0ce92080151516091071006ab26a0118e408d482e4203a844426d3a9d281975600891a8402228c74cf1a41c65cd8022460119ca232934c4404408a955e76094881006aba6c850c09204453dae01a046564b1a448928c025191709d04180492a8c1015232214795a2821460128c9b8c88384025593542a8138c051193301d0122556954e35600121b251050012b2429e76a052800ce6d564040c09204453da2400d4941cb2b44a01a88941a57a050a80ce6cd6470a150198b9a4801118833a935c006740024364a2004e980cc5c52400910019cd9ac80141c03317349010409c60288c980068118e92c69]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7640 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 3, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7641 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 0, 3, 1, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7642 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7643 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7644 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7645 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 3, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7646 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7647 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7648 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7649 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 0, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7650 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7651 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 4, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7652 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 4, 3, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7653 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 4, 3, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7654 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 4, 3, 0, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7655 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 4, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x190c4b0c862686431282a18820f00540b85d4854313c2a18980d0927098635844318c1a1250110c6407802b04431882a189c0d092609863503c01542217da110bee078023834231416186409911c03c88581430840611ba000016)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7656 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 1, 0, 0, 4, 3, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (67, 0x11c4b285637f62b1be6158dfd0ac6f745637bc441b922109608b470285a38182d1c0e168e088b4703c5a38122d1c0b168e068b4704082370c2d1be11a0f408b46ff47c20362d1c1e168e0d0f44a385a383a2d1c191480b70a405b07a37001a12cc0d09678684b3834259a3b0bab0d096e09c67644e33b03901451b05b28b4704c5a38242d1be21a0f410c87c785a38022d1bff138cda8c061685e33482d1c21168e0009c66d05637f82d1c20158def8a405b44e32fc221b93120bc78886e503425a61a12d210064e8784b003819021a12dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7657 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 4, 3, 0, 3, 1, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (42, 0xb233c2541c2b30093017e44a4b819c22b1c04158e03164679c56380e5919e8158e018ac7014b233cc2b1be0178ce689c67f456382e5a1bfe2c8cef8ac705472029e2b1c16158e0c16467785637ca2719fc1c80a70ac6f8c5637c839013f2a0e141507090ac3d00541c2a2900b5940403c9c25a04e12d124064e1300178940190480cdd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7658 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 4, 3, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7659 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 4, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7660 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 4, 3, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0xca1768631f9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7661 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 3, 0, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7662 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (31, 0x2186a110a3490861a83428d221f06bbcf836047c1ad74180ae2000574f015e67f000c3e0d781f06c0cf835b07a13023c057a1d82a88b23642741b8a3a0db71d06d88e52248700bc137488d9b42bf4d616b86b0b5d3585ad9ac2928d2007a6708e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7663 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7664 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x9c15604d07c2a647ce1323e72991f2f4c8f9824855212c1dd08f0c424a00112500275242a8e914bd3478620a347c91163e62890187)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7665 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7666 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7667 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7668 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 2, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (51, 0xac6ee456377659184c158dde1646134b230a42b1bb8158ddd164612c56372ab91578580e492c0728160391eb71f07178c0509c61e872024a2b1bd4158de416460fc4e30f2ac01331c80922d00375603898b01c7b580e3eabc7c59643d36b21e8f590f46ac87a616038f0b01c49580e3cabc7c555802e0ac0172550f8faa47c7d4c372a5f91282fc89394047d9481bd2a40deb500039a884f1140010a9e9120)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7669 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7670 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5f0b0caf040e59a3b02cd1d08668e85ac07601603b02cd1c7b668e2633471f5c03014bc10375e081d33465159a3c1ccd1e12668f09b2865119a3288cd1e0d668f08b34723dbc3d40dd15e7650f333207c55603a16b01d086d0bf0334799d643da6b21ed1580e7f3647a81ac2bcecd1e6667809e33c05f59e02fcac017a6780b933c05c18c3774c61bb8620c25b1061e59e0266c201246a806ea8850d574228aba11415d08a32f858517c2c20bc1035510a672e849e9a401bca000ab500056b445f819e02f4cd1e27650f14b3478a19a3c52cd1e35650ca2b287839943c26ca1e12668e493347281943ccec81f16630dde3186eed8c3772c4184d620c2631061498830f4c20125600abc2e84509742290ba11475f0b0c2f858557c2c22bc10385e081b2f040ed7424f6a000ac),
      (18, 0x19a3b00d91ed16c8f69b3473f9b23dbecd1d7f668ec13647a61b23d1ad91e8f6c8f4db3471259a38f0cd1c79630de43186f5188307ebe1616)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7671 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 3 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (42, 0x1de2c22ef161578881b3bc5861e22070f1103b778b083bc5851e2206aef13c47988a13cc451de62290f514357988a0bcc4515e6228cf30de97986f5bc440e9e2206eed127b7480563bc5865de2c2cf11039778a673b449e9d601bce900ab748056ba40215ca23ece9007304c89014047a4161dfa0b0efe730008b9447a5c60022099122)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7672 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7673 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7674 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7675 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7676 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7677 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7678 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xb9056fdc82e02e274096f2af2b60d815a4e46ed24e5b6a1e1bb49c8cda49caece5b99673c1eb28f3dd8c4a52c1073f5e5a6faeafcad6c3c5eb2b4d3568e8eaa8756d496652a002bb4e02d6a681d6d3409ba94103d4802eca3c1e4d1e0f2a88b51743853c982f4acc17f068023353f15399832904cd602a5cbc873d098189bbb94ee3a5270eb773357fc9bc746cd168fa66afdd215d5b89bceccb157d2607f012c55f7972f2247e087e58ae112283dc95ad4b4a444524cd1812540119143c648575723f040b1d259c8e92c7c74966a3427c718815387104e442053a1c40b710814687104f42c09021003190801aa8b032fc5476b626efc30e209a8840b1c3881661ab3610b02598400d44181f9e08037903065b8182f940014b5fc0a36fe051d7e0b1d3e8c0edf21c9af602d3),
      (1, 0x1711a7c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7679 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x5ecaa86f61f5a9a0fa84d154e5e644eaef22ff749148)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0191
