module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0322

private def images : List Nat := [
  0x40230c95ba00010467216d8480221993725758000c22a207a0469d22a201e2434edabe481440451eb06c9027808a38004119c89b60a008c4441557c980309949922f521af8d1029808a3d6715100f121a7935f440a20228f56be481440451e938a8807890d3804622a8c8a66e035f240a20228e09c54403c4869c80509103566e60002019848bd48836b2409e0228e03088a922ad838040091034d6e6364fa20510114720142339156c2402094ca22277c8001008a3452c70000229e06a0460184822a517d5a0200c2441ed9aead8224f12880300c24115093ead01006121d06cd6ea88c0231519a4805204683a75680023008c53e29a49e454409618424388033171a484871006532928008a408ce646758d1e454c096184244144048cca3c0453d02a9a136808a8205533a6d008ca2220e9b6a22024853e913b602410065328f9564f22a204b0c25008811a0e9b6a23025072ea92b65479191025661180273093545350184c742ab2a67001102339935d6a0220467322b9be9122a604b0c26008e30aa882e6fa448c9812b30a440514c8a4677c848200ca645f47009030aa86ae71011c61550d5cc024100662e2f94aaf22a204b0c2951e4544096184093c8a8812c3095489193025c612848200cc74e349a4748b1c4019627540661271520488180462a54719941008854a0e13a6033091a2910121c60548c9ac488008a34a8c70954011869a5d0a890e302646457201102341cb6d586710025225488048200ca645f2955e4644095984201a082554f6ce557a20d115660024f232204acc2331c20110a8d2423029282dc92b64023d02a9a0b6be7122aa04b0c234a00120947a99201208154ce5b40024102999cb6804692895441af11015921ea89daf01248154d05b6a024102999cb6be71232a04acc281015929e919da2548c023131a38cca0804429f283c486101432e717890a2028664e2a9c48ca812e30a91791530258611a0e009049514c8a474931c401962a38066123252054880cc23e4a40a93019848bd48151c0330938a902a480451a2963a4243080a19717998e100885525014100338959b142438c023152a464024102a996d7c848510143322f33984009489522274080329899d004530c2a21d38b27123aa04acc2122060118a7d26a12184050ce9c44a4180473233a804692895435f1a45e464c0959840229c61510d9c402430809197178048510123322f,
  0xc02091253e346004833ab0595b212980348954c1ca1200471aad848046091253cf1a558e22a608a0466d2487c44a200c2010d0ab9699b0803095443db28008c5091479e33300824414d7ca82010ce9b1698d00472848644f3abe54835664900201a025510f2b644009cca992b84880132933256e810023326e4aeb04524a7c44c200cc9508a881e811846041cb915b444255435e251006100ca231117d2401200671271628023111253e3460250435e2510063004e232095d650ac9cd599240080613a152266c5280411a086be54008c44414d7ca860088a8b133a38002091032e6e6080622a486d60e1180eaae056c900010d0989af428023225523e2a655c96101312a270308aa444f920ce6508a9822811844031d351e34408806522a3be4864e845440f408c25200471aad848c0141d592cad44a151008851ded12240230d55ba13aa5840444a79d957115304502300482328a89df2031c454c11408c6102486c0ababa4fa41ab3248011802732b04957202882448cdac1c6101126c0abab84604a0d415f4500c2752644c58a3081092dc54d58c011c6855634cc440299141df490880551e83b650008c45498f4c68201148931e78d04022215534ef9180283aa8595b201182448d55c1c01280681269730134b0808894f380c22322a4be923080e82e854cd822010a7c8edac0004b0808894f3808233a6c4c68a0104893d478d1846028a8cce34b8043091253e346519322a207a046008867560b6c90403154889f241804509103566e6008c34262abd0a12900340959b9828480451aa96380403a0960cf3502501008851ded01182341157c9401188c9aa2fa200c9915103d023008e342a26c90a2380c54ea71a6003088c9b92bac04c500d2255307014223a6c49e34018825510f6ca149350f889440198ea9153045023100a122466d60e7552c20262544e2550068126973040329142466c7008a119c8ab612100ca954914b1d59a5840444a79c023115443db28080444aa66ae0e00082448cd5c1c01188c8a92fa49d59c080499ab1814411a086be54a4e2e201266ac60710c2441abacc02219d542db09100c12246aae0e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12880 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x60c560f87fe87a3f0a3613ab1b09d70d84ea86c26d036136b1b09b38e09b84702ef23826e31c0bbd8e09b80702ef03826e51c0bbe8d84db86c27623613b81d1a918306358704dc838177c1b09b60d84ebc6a3b36351da10e84790d4765c6a3b34330ff91987fe0cc3fec661ff4120a401987fb8cc3fe0661fec00001c038ba181c5d100e2e8407173e038ba081c5d000e2e7e120a42088f7f03c26f4223e00111eff00000f0c4bd306257c40c1c690c06eb0b88b9c581e682a0a7c1407c58985584301bae250df5110b6d8603564301b6c202c2c0f1cfd8742a0c1884641b35420d8c0b8307114301bb41728ee09058a00002080e4ca0140ff803932781c99280e4c9a07264c0393258482bf02292100f0f9006211602cfda0121a9007264e0206548080938040210000069),
      (1, 0xc1894)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12881 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12882 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xc04fb8cc3fd4661fe6330ff41987f881c5d1c0e2e8a071746088f80958cda81886e20c1cf90c087c06048a4aa3b4807265803932c81c995c0e4caa07265608a4848310da48a285653130926884611452a09a24023615741b0ab90603ed46c2a5436152821876691456508a2b22430f4d1b0add0d46488a626203519200c04fc0602680a22bb45115d92989879445758822f1c41178d279b8b134439c183ab41810f92687879049be8824df24126f803932881c99500e4ca607265220937e1049bec8a29ec4514f5228a7991453d08a29e44d101221870f92c0234921652461584228a84114541c8a2a08451506228a8190c398c223df8111efd08a4838310ee00e2e7407173d038b9e01c5cec0e4c8c07264903932401c991c822f1841178b20937b9049bd8000042000097),
      (7, 0x30dbcc1832243613e81b0a3e8d852c46a3b2c0c1a08)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12883 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12884 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12885 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x421cb89946be51016c07b4226431e42a109f08c653806329bc319cf5210e5c0f035d8781b4d3f86f89fc37c8f638787b1c503d8e191685f98b42fc85a17e52d0bf18742384b430605a182b2d0c1716860bcb430545a18292d0c1696860a0b430588200fd408699a0434c1021a5c810d2f3f86b79fc35c0fe1ae27d00772f8b6097c5afcbe2d805c0eb62d0c371686170b430da0f099d2c80800c4bd2cda7ce27b61733195f99b4e750f036e0632c1c38140e9d8d304c657dc6e0fb73a0ae39cc2b10e050426e0b983196169b4e710d61f0e691ca231961219ce504ca35f0202c112d1a88968d448c658241d0a672b19ac0e8ab1cb46aa45a35532d1aa8168d53cc65810632c012d1aa89800100be4b885f25c22f92e19703b10b46b605a359c2d1ad783c3bdcb2048c590244),
      (32, 0x43250918ca73cc673e4781b424405e418ca75cc673ee7b42623194e398ce7b4f0366e7f0df73d8e371ec7170c653b06329cc3194ea98ca714f638fc8a3c83451e421946afcca357a651abe421cb7a10e5b10872da8427c74213e22109f15084f866329d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12886 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12887 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (55, 0x238a6acc653828e39db4f8d2f2882c1cfe1bda7b1c3b3f86f61ec70c4b430085a18022d0c019686004b43000810d2c3f86b59fc35b1421a685f16c54d8b65a6c5b30b430cc5a18642d0c32a6c5b3cb430c65a18624c9827a38ae78b46a5c632c0c2d1a96a7c6a413a37025f25d32f92e3a6c9731364b9a9930514715ce168d6952c3ba05a35a42d1ad1a542c712a1636950b1f49852f1ec6334f63188911378468bb6238aea8f66d608d26d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12888 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 6 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0x5c0abe2d0c2b1686150b430aa5a18534c96baa38ae94b46b225a359053852ea9c2989482b84a415c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12889 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12890 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (35, 0x2c828ed641466b20a265b86fb2d05a31621466b10a2658851dac82b69641504b10a825905332c42b695625c0ac09965604dd2b026ad5e1fd4ac0983558975ab02641581368ac0e705487afaa43b81581ed4ac0f8454872caa4384d521e7aac0eaf5607962a439b55625f0a90f80)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12891 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12892 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 4, 2, 1, 0, 0, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12893 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 4, 2, 1, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12894 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12895 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12896 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12897 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12898 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12899 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12900 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12901 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12902 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12903 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 4, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12904 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 3, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12905 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 4, 2, 1, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12906 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12907 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12908 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12909 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0xc31fb36305d63100325863f52c00b3b5f0052af44ee9762410b99121)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12910 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12911 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x6b11873502ce5a40146d0252f678902b3052ad97223cc8910d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12912 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (38, 0x1e8479af423ce7a11e4bdc8455e84798f21fa9788052bbc2cedc847a0e423cb719088b8c847dd83678e623e771908a3a89501cc47d0e9212b74909638c8449c64226de02156f010937406f9bc0426dd01bf6e80e03988f99cc47b4e623d97211e7b8c8441c236d6de02146f0108b7406f5b42410d89121)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12913 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12914 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0x368444640c7331f8b128e385bc6ddeee3223a71770f18ac0d2448472a20cbe10e047f87032441a0b7618b2c30a8b2d84a6acc1a0b7a08b901035a9e679687b3c49c2002b290032e57fc8c2bf40b55f624ccf89164)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12915 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0x14d616897bc26456073e2b03a13e7761a23321d2d7ca288cc6544662fa416ecd20b762449bb547410691129351211728908a7422b7fa0ae774f9df626e3ac934609d8fc59042535fe2b039d3d15da9d03b8ce00dc2448b3f3743c99a2078c8893a26405e33162f097c2c54b61066551b21094dc794427041171fa4d07dd22459c9122cdc954286449bb3224dd7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12916 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12917 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x1502cdca7998cd404906a72336f89151a78aea3fe45aaa05f634f2fdd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12918 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (64, 0xb631816662c7f0b0397968460c2c0e661607371c5bad944dcdca26e65b18c672518db908405c84204638b75f1aefa3764d81c5bb27620d9e6bc3a8b8762b1af21d95798a9dc25f7f1f8b1d8c9666e00be4f0b03815e32deae03a156c1fcb048b3ae13ff9c122c7c64ade3005e477e0483bf02415f808baf8ec69764527bb3214dea2a22f23ba376638dba38acdcd3cfae09731704b99b70dc15b18c92d49e69682fc8b417ee59ca14ecb0903192cf4b19768585c3eabc65ad5c073dad83f7560a2c6ac35995432a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12919 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 1] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (69, 0x11912318c88844644943a2c34bd16198f1b8c47852e9396f0ad1f8b19e338d2779f2ea2b0375db65daeebbadc7e2c7b8ce4571c70a68ac0e376d973b0ecc09d84dd8ec22cf75d4283a88079d25b02e8b0cdf3d64a39850ffcb7858e44547f19c68f8a9e55c32f7ee197c0704b422f89d37a96428dfc306dcddfcf528a4dbc2dabdc9b0bee4d863763c7da96442d4a2bf6e4d85b6cef674211d8da00c36cc477f6206ddaf4c36d4b1f2eb1f90f549b73a963ebd4a283bf402eb4e16a754156ed2944fe7c6d9b4405b1a00b56ba25d767c6da73a0bbb9b1ad2)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0322
