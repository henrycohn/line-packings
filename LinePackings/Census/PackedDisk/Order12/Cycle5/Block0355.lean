module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0355

private def images : List Nat := [
  0x58e69bd1d1610065088065a2eacd2784848019c465aab1200622accace2f8be67ad949610020104644aebab5f10104644af0aadafbad239d5d161006008d072ead2a676b288073270aa467009146da2579e6a8a88065a6eaa46782d23addd361006aad239d9d161006008d071156626741008a449f489db72018eb4d3558cf1740806552ab4ce36c8d000904552ef1200622a8cb4e2f201d0b313558cf301848511d66467585848019c46526b2018ab3a7489c69040ce0090454aad0104644aeb6d5f1add238cd8f5100612806232ceacd3101142a5e326bce93004853eed2c675008ce856f34acada3e279d9496100201048332ce5d6710088853eed3c6750080622a8c4ce2f755239d99151006b4d238d18f510069d5238d98f510066c84801a0475aab9d804119c8855ab1280434910bd1af82e5530088132ce8180223aec9d52ba288065a2e9a46701848530969bab0936abb40ce200486288075a70aa4670388c508d444af0040d212888a32cea8206bb66f2ac6904c8c508d4442ee0504833890b326a140062224aa5ded854ce0090454aed0088e62ad54ccf112004342ee9d56d0104833ad06d5730088a646ef3cd35008062328e5cd317d2279d94961002ab9239d99151006bb9239d59151006ad9238cd8f510069d9238d18f510063400223aacb4d2b43c4a01a4485aad7540411a0895dab934d000904552ef9344801a0475aab0114263a14b4ce9b3292511c201a09120043424eb556db518e22a60122275308075a70aa46794048019c465aab01142a31d2b44e9920d000944652ef4484a01a0475aad5308083ab2ba4675588073270aa467848ce00904552ed01142651d2bc4e9bd25051182019c90184a44a14bbcad5508065a2e9a4670114295190bbce9100c894095b396c008ce84916aacad12004342aeb4d6d010483328eb4d71340041224aa5ded008043224e8556d128062328eb4d310104642a9095daf0088c52256a44ef1200622a4ca5e2f0088a61a1674d350080622a4ca452f028806522e9a46704048019c46526b0204a01a047526d0288073270aa4673380265a6455229010c275a70ab569010c273270b5569338408556895da5010c26522eb4d69548041220675aad12080549eca5e2744257100ca2328e3010275a70ab4ab3018475a748a46b89eefac94d40804754d00118255a69a0e29bc98f51006058d0128889328eab6d38204e3008a0104a342c87d5b37a8041224685aad7c84801146652f165257200ca1220ea4dd66114600911758d001182552698a6d3a308e3004a02804122067526d5104095de8855a773004342a244aeb928041220675aad,
  0x40a40242cc33975201424329033a779d9d48980961142009002428c339735081661a54444af0104c7229654cf1009402224e341b52014234ace441b52018232a90449f70104aa19d66453301a0013a8a231330008232a4e441b50004462254544ef12816411d4644f310104519d26523600044519d464533001d289809611420104a62256a44ef0104c51a1674d352004a62256a44ef0000251a1243cad0115211988752f1bc523ac98f51006030c2a5e2e9aca932040a49aa8dde531002551927da29a89100114664aef140c0b4dae4d565038c2b56706aca93100253232a5de96008a119c885eb33080444af48bdabb19d4009045426d819d60090454aad11006731574d67111006655574ce2f999d600904542ad11006755975cd3130804442b27ddab74d23bd19151006a4523bc98f5100604523ac98f510069c523bd18f510061180463a14b4d2b11804651d2bc52b300482328a95df180912019c465aab6008a119c885ab311804722568556d3100263a6aa5e29310026522a95de9138c08556cb4d253080485aa893dab5008c12246856ef53080a5e2e9a46753080b522e9a4675008c1224685aaf1180475a6ca452b3080475a68855ab100ce44ae45522d11006442aa95ded010c2942f47b5692024ab55f069c6965004119c885a6b48eabbcdcd81804010c283ab26dd6985448019c465a6b34002232aa7de69338022326aa5e2901046442aeb4d6d12804342ae9a6ed600c275a70aaca9101c6b4eb14acad3010285eb27b4ab30184a5e327a46b408c085dae9d565ac0ce0090454aed71802232aa8de6941840551ec9de25908c0855ae4dd6504c8c508d4442ce128043410eacaed138062220a95aad1200433aac8de6b3200223aac8de6b1400622a8c4ceef018022326a7d6297a04a01a4485aad9b004119c885aab338041220a95aad51040449f0b55a7858ce0090454aad940ce00904552ed128043410eb4aada5e5051182019c9408c0855aeb4d6581840449aaa5de5808c07556cb4d25718022326aa5e2910144a221693ced408c0849aeb5565018022322a955e903004119c88526b008c0821ae9556548e71bd18f51006]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x14924a198df7183be7160df7173c0517279d1492ad160dfa15125013196c1492561318df09995d12f58f014a611175bb10c6ae0818ea0f76e0014a950f76e10eca950d75c30cd2a80b75c30a52a809995e0818ed014a690092660775c3014a6706f62105ca8c014a7000926504f58f0380d002f5d1014a7f009275)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5058984fd6534fd6514e52ac4d4b244c3ace4b0ceb4a47594a4756493f7a1c811a470f3748ccc4472d5246d17446b70f4504d91d03982047663d401844cc6244cc63202245431bfd421e1c431be8421e1a421e19431be7431be6421e18421e17431be5431bef421e1b4013ad4117384013a54117374117364013a43fe4de2b4a653d401b3ef0f03d370d305a4d3c55863c55853bbd742368652b49e93ae0f43976d03659a12353c02b49d02b4a0f38ca0034d30037f69636599f2368cd2b49e5359d7234d31e33755032e62531622b305a292ac57c2f50f028bf5c2ed29c2d75892c54b92353a82b49cf2b4a0e2ac56829730128bc2c27c94926130b256954248370236917229358211dad20494c1f9d6c1e03631d03a71c813b1b849c1a0452),
      (60, 0x44cc8366a16e421dd1431b636517b75a150e421dd0431b62431b61431b643c56743c56723bbd7c6468b52b49ea63c6dc62f3b361be1a59bd6e60cc644a488d60cc4160cc4360cc4560cc4260cc4460cc4860cc4960cc475f095e5e8c5b5d02685c1c675c1c5b5b13fb5c1c105c1c665c1c0f5a17685b13f45a176759bd6f5826e655efda5449784a488e4a488c57da9956f7f9516cbd5159d955f2515449704a765b53f4ec516cbc5159d75277ff5159c050589a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7c303a4a47576c4c453d40167bdc1b3c564b7aa187798a8f2b29102b295d783e493d36d03c56813c567e3bbd8864689a2b4b3e4a475a4a47532b4b553fe4dd2b4b8a3d40193ef0ef3d370b305b9e3c564c3c56493bbd802368762b4b3d23538e2b4b302b4b4e734112743707783df85427ca73411174370c743704770fe77643b7542a5774374e74374f74374c723d1a723d18723d191d023773412374370675c0a2542a5674370b743703734124723d495427b5713c24700d3e1d02356d5673544b0b6f4980515abb6d567f544bf6515ae65058994fd6464a475b4a47584a475448ce9a48b1f36eeccb1d03ae6d564a544bf5515aae5059bd4fd6452569e9515ae0544afa6c4a6c6b6b186ada1269996668dadd32e43a670371544be71d03ad),
      (1, 0x3c5680)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x200da220207ea496f11716e2a38635359af96d567d9026f486a6ec9c47509ef5bc9dd4d486995d90195d91f0e96d56489026f286a6f28d473e8c50b9a2cf4589d38d883c01a10916a109129c4751883c03878de56d56719026f386a6e9a096eb9f463a9ef5939dd40e9c474f9026e79bb6c04a488b97ca959a70c49bc0014a765a9a70b099d79199d78f4fd6528f6886984b2197a67c9608ac1c80d895890294e89c93264a46d12a92822b86995e90195f91f0ea84d56b9026f686a6f58f637f84d3d8883bfb8ef5e584d45886a7a87d9b0e32e38584deb484d7d78d48788c50ef8bca8c89d34a883bf98a758889d1ef883c02878de486a7a985182b84d98f8380d0820131818406180ac37d935b7d96c78019607f64b17e507f7d9afa150634),
      (13, 0xab449da6932fa5b044aa923ca5b041a496eea918dba8bd626c0df9181685a7327fa6932ea5b043)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x130bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0xb79997b7a7edb69251b58de9b227edb227abb227efb41997b3ca6db24b13b0cb13b14a6db0a7efb0a7abaf8634ae1251ad0de9ac0634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0xb12727b2271dca250cb12709b22708ba946eb22742b126c9b226c4ca2504b12702c4453cb24aabba946fc91ca5c84533b24aa4c7473fc643fdc532ebba9470be13e7be13e6be13f1be13e5be13f0b24956c4453bc4453ac368a8b2494eba9473ba9471c2149dbe167dc11ad9c11ad8c11ad2c11ab1c11ab2be167ec012e6c012e5c012e4bf00d2be13a2be139dbe139cbd8c3dbc8715bb9202ba9915b9190eb8c600)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0xd105bdd03b04cfa4fbce759ecdd331ba9472cc08b3cb9256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 8 190 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xd3120ec012e1c012e0c01304d212dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 3, 1, 0, 3, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 3, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0xe89af0e7196ddf9772e6758ae58131e46104e31147e2849ae19255d690e3e0a7ece09996df8b77de8400dd80cfdc0142dbdfe5daf5c6d70cedd9811cd8003fd68d5cd71d99d69dbbd50d53d40030)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0355
