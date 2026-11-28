module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1666

private def images : List Nat := [
  0x3008283acbaa66c1008642a4fbc68c100c45224fbb6b00118a11a17aa66e0090084aa569dea0094044aa579e2c000c41220daae6e0100e50911a36460100c5090f956060008612a8f8a66c30044742cbab648100c4442cdaae6e90900852e569dea0008264aa989dea0181012a8f9a5840004433a8b9b6086008675a634c68a0308e1229789e6a008ca23ac99b6b06101671a0bac902019c2232c99aeb00118233acb9a63415248019d7595b00100c71a0bac90230810732c99d1440184e22a91bb64850082952e77a62c1100a442cdacdc6b4693718081288c0008254aa77a62c0104662a91bbe480104853291bcdc61008a419d3b468c0008a119d59a62c50acc01a5579628008045224fab6060004a01a13695e80104654acfab60812004942cdaadc60180283a8b9a5840008c1225579e2a0004622a4fab6089da91718081288c008044428d9adc600251718081288c2300ab3a634d606008868224dbbe8a20154119d79a62c2018e309179468a12ac8011d599e2c0114c1225779e340090622a4fbb6b00118612a8f8a6766100eb2a878c9027101062ac79d10201844742cbab6480008a11a0daa66e0100e62a878c90210088819cbacecc0118e1229789e6a0188283acbaa66c0104e62a878de482018233acb9a6345098801217a9e6e0104c71a0bade482018612a8f8a67612140952e579e2c008c45224fbb6b001882752eb9a62c1010622a4fbb6b02018e1229789e6a3009012acf9a6ac100ca23ac99b6b0008c4442cdaae6e0090433acb9b6b00100a63a634d606000c2232898ae6e0008233a8b9a62c040c074aa3595a8300447220bab6f20184c22217aae6e0100a119d59a62c0288c1225779e341180851191a4ece0184c2224fbaeb0118104114fa4ecc3004e822456de8a50082a32c78a66e008c463ac99aeb0100ca442a56cece5101611a0daa66e00082532878a66e100c883aa55cecc010465224fbb6b000004119cb9a62c01882732cb9a634301c2232c99aeb00088642a0dabef20104c522477d6d00104a71a09ab6f22014c1225779e340104a619c99d6d001142652e989df23008e12a8d8a6763004e22a898b6f201182552e78a66e008c443acd9ae34100883328b8bef2000823328b8a5f201142732c999e3412980452e589e6e018447220bab6f22018a11a17aa66e019c41224dbaeb020142652e989df220182552e78a66e008c4652e98ae6e0104a33ac99b6b0000001220569dea0104642a4fbc68c010c262a4fbd60812080542cdacdc63100263acb9d608138c08224dbd144100ce442a55cecc30804732898de4a118047220dade4a1100643acb9c68c,
  0x5104044ae77c68c0184043a655c68c008c063a655d6085088064ae77d608120c0742a56de4a010c2732898de4a1200433acb9b6b0010c264ae97d60a009c43224dbc68a202cc5090f956062018e50911a5e4600984342cbabe48011cc309179468a75ab3818081288c55848011d599e2c708c0b42a55b648101845224fbd6060188c12217aae6e1215401a17695f201840442a56ae6eb5271718081288c408c084ae56be8a009c622a91bb6483010283acbacd840104a33ad59a62c7184085aa55a66c10144442cdacdc601840752655a62c008c0442a56be4a008c0742a55b6480120e3090da4eca71880b42a35b6481215601a15695f212006552f1795b250880a4ae77b6080194223ac99b6b0b46b3718081288c50880652e78be488188074ae35b6880088054aa77b608010c2652e98be4a201cc309179468a0080652291795b212804452ef89e6caa563bcdc023227acd23bc580229e712004952ed79e2a02563acdc023227010c2732c99c68a01046532d19a6ae000041224d79e2a50804452ef89e6c4d563bcdc0232279d523bc580229e740a540119789dea65880a3a634ae060114263ac99d60630048232d19aeae100ce22a91bb6482004a33ad59a62c0004622a8f8a66c01048652f389dea63880b42a34ae4601046552ef8a66c0088a33ad3ab6080080654ab1795a803080a3a634ae060008063a634ae0612080942e76aeae1208054ae77b6b00110292a877c6cc1280444aed79e34018482328f8ae761014441a0dacece0184083aa55a66c028041224d79e34008c042a457c68c008c0822456be8a1200654af1795b5558041224d79e34128c044ae57c68c0304622a8f8a67650880a22477b6f00308a11a17aa66e120c084ae56be8a1400644aef69575010c262a898bef200880522477b6b02014c11a17aa66e010465328f8a676000041220b69df20110254ae77c68c0004622a4d7a634010c254ae97b6b03384085aa55a66c00880442a76ae6e1208085aa76ae6e0104654aed7a634200c254ae97b6b00104662a4fbd60812004542cdacdc60114244ae77c68c3004463acb9d608100c443acb9c68c5008244ae77c68c0188243acb9c68c010c2532898cece008867220dade4a01142332898bef2008c45220dacece00904619cb9d6d000082332898be4a000035a5c02322700000232234adc600000119c55a62c0008242a477c68c008c4532898cece20142332898bef212240852e569dea3008e12a978a66c2004a33ad3ab608610165090f956062004c342cbabe481181042a8fbcd8402894119d79a62c3080883acbacd841180e8224dbd144008c8232d19aeae,
  0x11541221769df231002532898cece100cc22217aae6e3080443acb9c68c1180463acb9d608110065220dacece3204075a655c68c130c0b3a655d608110065224fbb6b0118048224dbbe8a5008c1225779e343080483acbaa66c11006442cdaae6e30804752eb9a62c1100654acfab60862880b3a634d60611804742cbab6483100263ac99aeb03204083aa55cecc008cc22a577a63430804732cb9a6340008a1221569df21100643acd9ae340104833291bbe4a00080532234cdc62004833291bbe4a0104642a0dabef2008062220daae6e010c262a497d6d012080542a76cece1200622a4fbb6b001046442cdabe4a0110282a477de8c128043220dabef2]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0xb24a2048de90186f48084944030c68000634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0x2218d40e0c68060bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x5c2de82a5a1415158609f889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x8117c8373b5e1b9dbc0e8cc687f17d43d23fe1d19990e601406e35743533181a99980c8cc606318142e8bea16998d0a88ff8504800260aa41240280786ae847c90c1e3b5e10c5f2078ede03918141a33300c9999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x6124d02f061b1700480a32f9c5b1a7c29bc011465980b34e3856151e2a8df914de018a32d384f122426538d12a7a289208d449075a230de5110b4386e354044158a210001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (17, 0x3b45eb0dce4286e72a074241239b9a30c8cb18e3a6006fd22a1699891b09a58d64c1c69078e3383611901b58c610181a32d80c9997)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x10d4f84373b3c1b9da421327787f17d87424724146bd20314986e35607fc9dc3ec72b0c8cb78e34fa86fc80416998f1b0c708d648e0670ab23dc02e0786af047c9141e3b603c6403078ede83918181a32ea0c999b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x10d2d301e655a0f32c32966e194b364c1e9e5e51999e280bd193f371c949af04e5fe626c684129361c98eb7a4bc7272526db92937107b804a495d622465790391ca08e066c4603ca1e1df49146674892294318407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x1e21c6500b773093f61846658a02ee460996d272ff293633b4beeb8c5e011c2248a39778410b809341b9d990dc6a983c35701e3b765b80302d092a9646bc0b008005781422b0067957d628a8026253803f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0xcb24ca6f4a7032c93a9bd29fcdd2288664ae736ddf39b32984d78d706a46ae34c8af0d7d6ec49065a6883a932c9569989e74ce1bee663c0532c92b19065b0c7eb1e6280d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x226645432321c88c6001ac90121e49582d4fde16cb130b53d5a1929b50b4fda859997426cc7a0c60aceb4f52823c0240c6f21ce6be8e892988093583fb4aa13675b09826167ec9493eb48b9f076b4f702767a849c3c81b19e01148ee074e7683703acb789985b88e840fc740da239cd7c9c804c4e3080c7080d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x29bc0046402f22e173d1415868a1685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x8d7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x11ff1168ef889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x4b22e114b384d2b8b8494924f27e6e124c5a24949b8492124d48cc6f2282b59142d4e90005e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (13, 0x9a8ad64d445726a2b0d33249a818de648006ca60173d2f2d129796a74984572320364cc7800979685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x138249e9b18de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x55d048aa4521976124cba2d425d078fae6249971a0a0b153f75bfac2ad941416a0488b483ce59c26a2ca09115a969ca13c0158a9c72b52cc1619e8aafd38d574547ab52f9d581a7cab8de5509e01aa837e550075aa9091254011aa9a2b154e1aa0a6968752c000a7a18cd3e0e8ca486c75243a0a8e012d440b9ea13c0050002f27c2f153d0c6a9d0634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x67587633b393ca01622a73d3f280b7935b3705a9bf38d3ecc16a822c9780239a9bf3ec1b9a269f77cb06e681a57508d1b75360dcd233af4f9837342d0852d5ec0a1b3d33199d1aa2a70d52674eb5336000981161eccdf9865f7d7b2addad926ed6c89aec63e83e31b17898a2562c446fa61c046b086bc1837346c096f15fc956af810017b0284bc802a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (35, 0x3751aadc3baceda54e96d2a68b67a60571a0b8a13c066f29eeb838ec5619e8cafd38f57455637f7e41581a8cab8e1c509e03aa837e16907a8ab8f575a4170b751be9427808de539c6ea370ac33851b9a716afd38b6dfac8b6952f1b3d300d70da2509e02aa837ddb006d6d70782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (52, 0x55d06c2849e85efc9d8aba76c57f48da849e79ec94c0f55a8655d6b5b5c81f9424f3af499896b89a5abfa455744e88b9949c524983bb7673dd58d68e616e179e6c93cbd751e2ba7ef089bd730b71bbd938571a0aede54cc773ae0aba2a5ddbbe40ac0d3c5a809ead20f49d8091ab283b45a4167ae341f1d58bc4e612b16f29ff3afd631d58c90e93c047429ce39d1b85cc2dc4e51963720067ad20f1dc706c2e2808d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x8186ca3ee81b1f4267d0285bd80c98640319edffeb52fe00cb7cc363bf6012df88d02fc467b7dc6ca3e81db9f30e82f805a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x443b74284c3011267d09800b8403a341e1682080e830406c780c3a3418012e0a0b7b040667)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x21e32250f14588d8904c6a17d63295531927068b148344abeb1955f5b18a7f48b0d0045f3a4e253913129cab894e50c5ec79a2538f90e861a8b1e08c32023e1900f51507828742fac504956268bd7129c85894e544462c3e21290d0f209187430dc3449a21901210b05a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x4862c4a41244f1a86198f830cc78489e3b0c671c0633)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1666
