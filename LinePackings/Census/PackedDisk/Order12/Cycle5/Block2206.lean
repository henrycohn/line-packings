module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2206

private def images : List Nat := [
  0x1844821caa32d301046a298883ad300944920ccb3a150080a819046524f0104c9214675a9120142bd188819d320182bd1468224f0104a819c8a32d3a4ad05204d71804b4a905204d718040104a71988952d1000447198892a9100002611468224f000086284f818040000c510117184841a4f00951bd18482c696de4401a8f01a4f409558119675a69610158184a91a0d0090fbd14412a57200d5821ccb30804d66a7c4e3532b371016408d0011d3628578191401a17409537119412a97200cd9220e55a7161014408ce71a1510093b3148732d3510158184812a91200d7921ccb2a91011834cdc662ad3011c34d606012156284f91916452f16284f918045091630093ab1d0b45ea3cea023123952ef5204d8180412ad3200cda220e652f15101371848b556e1a66023227add6e1a660232271008a71a176a255baa91011834cdc604584acd3679c6b320406ca8a8dde5040c2add727b4a9b8912200cbac1cc30048b38919a99530048838979a9953224f00951bd1843425710089ab98a8bcad9d90600955aa46b9ddc6011913228f009519d984342d5100899b98a81802bca8f2b56902046b524b2b5f13d9f49c542011893c5f49d942011893d1f28d9420118930804bc9117d1ab6c2eba48ce200481cd358d9860114f30804849167d1ab30804bc1147c9ab11804bc1d34d56da0912200cbbc1cc34a0d0090fbd1441490d01a0bad9c401848742455deacbc1aba48ce2004814a8d01a0b4ddc403a15511833cec88008c918577a914b38809d5306ac6781a572004fa214c01156839871a6b21225730091a298e142ab019c99d98400912200cbac1cc1291630093ab1d00288c309117da928ddea3cea023123008d22290f8d2cc12a97300934b1d0041d711a4b2b688320406d2ca9c5e50514495e2919ded040c2addb279569bd56e1a66023227130808daae5a667b008c408d55ba12310029b1547da29038c28daad2ae6902046a4a0b2b6ef3de6a7c680121a53c66a7de80121a530804bc9117b68b0308a75a671a6b001848b3a0d2aeb330804849167b68b30804bc1147b64b11804bc1d34aeada2ad1011834cdc65008c408d5bba125d6ee1a660232270288ca5a2919df233a1510093b314850914200cdbca0e1224d01a0bad9c401a17509057ca8c12a97300899b1d0011d3129878da8833ad5100938b14850912200d7ac1cc0599122a833be4833ad310091a3148032d3119c55d60802a91011834cdc6b4aab740cd40804011543090dbca0eacaeb740cd408045008e408d76c254008ce511176c25455a91011834cdc65ddb01a6a023a67532d3011c34d6060556e1a66023227,
  0x381511a0b2b6481200e91a0b2b6f40189412a4f6de08201d3532c78d1022019155a877c902010d01224d7de8a01050619cb4ced43020d122457de8a00891332895cece2018974ea35de06011521220dad9c610091532877de480094c011c99d2063004d822455d6ce0118e11a0bada48008d1232897de4a0090f22a478de8c052486284f81804011541224f6de06201c9656633c6caa5d8e51013818481298e01209ada46a598e51013818480180c811c91aeb220153732a71a6f0a5a486284f8180412250019cbad9842015165a671a6ae0185222a8f4c6cc010523220d5d6ce00951232874cecea5a505204d718040080e511893c692052505204d71804201521220dad9c6010525228f3c6cc000921220d5d5c61281041a4d2bef4b32925204f81804b3a886285191804b518e51013818480094c011d34d6060518e5101381848010505224d3bef4000502224d3be8a0000e11a0b2b648002505204d718045008265a868224f02896408d49b1d03081223a085d6cc15948200d46ca0e0288c408d6aba1211812229107d2cc7008665a0244aab1180822a907cacc018564114c7d2503004e442c46526b0184c4114e8da92118102224e6de8a1100a3224c7d2d065a8e510138184852056300949b1d0100ca8490465a8f8008663ac244aab50082732c692291952c8740cd5080403a049184cb29145100c3090e8da9281a40ad9c25118983ac0ac8c45090d956c8740cd50804100ca82244652ef510163090c7d250100905224675aad0100a3090c7d250759905101591848008c4732c892a9195e905204d718040008262a868224f056505204d71804100c874244552ed100c8742c454aad1200434a8c7aad020154408d79b1d0b328e51013818480118ea2856819123008c50916aba12022926284f8180400952200d56a20e00948200d46ca0e0008a408d49b1d0100ce61156822541008a619d4922160328e5101381848000464114e8b29250914300979b1d0452d26284f8180401046429909bad440a54300978a98e20194309177aa50732d05101591848952d05204d718040104642a8e8b2d2010c283988a2ad3010ce409568b29200048300928a98e0018e510138184801882b31ca922152018ea285681912010c2b398892a9130202b3888a2993008869290cb3a15010ce409509b2d401142bd188819d31008ab38cc9221530050b28889399501182bd1468224f008c4b390c92a1500904b40caa31d304aa8740cd5080401142b31c891a15201cc81856a291212980bd10481a4fa22d26284f818042014e408ccbc254a4ae8740cd5080412240bd146711912014c408d6aba12,
  0x13153011c9ada06981c261146a22d188a80b21467119313813511893c6d4048971220d5d5c613156011d34d606b8a40a214671191040572224d3be8ab381511a0b2b6488381711a4b2b68800a0471988a2ad3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x36af205f3a7c3b3ad206d5e6036af281b578c2f5f1c17b1f90e0d9386cd9ec2d9dc616ce9d0b669e85ec958344d0816b2540b58fb866b2d0319c3c151db30bd95805abf442a397a144027046ae7023573c1a9e540d32aa01e6bb823574411aba408d5d4046aea823575c11aba008d5d309a25183538d81677cc12539d06a70480f38bc079c0611d4c00869cf02357581ea97e0a8a7207201301b581c0dac0c06d60506a76e83536141a64840c0a1f01e76a00f3c8c0dac2206d60f036b0801b58380dac1006d60b036b0501b58240dac2606d612036b0681b58300b89a0070df9059df382a37dc13079408d5cb046ae6023573411ab94070a75036b0a81b58500dac3206d617036b0c01b58580dac3606d61a02e23c012288c07646e03b2a101623a80b13380389400082af),
      (8, 0x10cb8505acab84329b820beaf0fdf5805eb6b03c6cf017cd3f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (13, 0x29421f1424028633d242d5fa624af0a0c59fd09cf4d04d5dfa2536a31257560887c44473022221f09)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0xbe6a480773b82f9d501d9c331a7334109b4f826b9dc41aef70bd90287070cc806c1016ceed0b675405b35242f64c23f25ed0b593085ac8147d5dee18ce1f1ea71085abf102d5fb23cc02d1dac0d8e5b4e81a9e500d32a701e6bf817748403bb06396d3b02eefd8e5b4f074abca135de409a25103538d01677dc12539906a70380f38d0079c0e11d4be0869cc8e5b4e41ea97c0a8a74072016817735c70bb3c356d3b06a76c83535fc1a647c0c0a2601e76c80f3ca00bbad201de621baed380777906ada7405de4a1b36830d5b4f069da8e33d5e509af3104d760c0b89a2328df6059df80c437d86007982fdd9e172ec70b5b41859bb4e070a74016e6b8af606c05bb8202de4a156ec700b77ec05bad202dd2102e23d012289807647c03b2a701623d00b13440389440082b1),
      (7, 0x11ecaf82d656216afc3231b04114d5d0884bda433574)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0xee7685f3a783b3b2634e68d09b6a384d73b42f5f1a17b1f80e0ec993efae82d9dc816ce9e0b669f05ec9542d5b5616b2550b58fc05abe347a9c44151db60bd95785abf482a39923cc02f1dac0e13bc6fc1a9e4e0d32a601e6be817748003bb044d725b02eefd131e09074ac26135de309a25083538cc1677d61253a006a70300f38cc079c0c11d4c10869d012fdebc1ea9820a8a73072017817735870bb3a4af25b06a76c03535f41a647a0c0a2001e76c00f3c9c0bbad001de611baed3007778c92e37e05de491b3680121e09069da9033d61309af3084d76080b899e070df8059df602a37e06007962fdd9d172ec78b5b40059bb4c070a73016e6b0af607005bb7c02de49156ec780b77e805bad002dd2002e23b012288007647a03b2a601623b00b133c0389420082b0),
      (8, 0x23cedb05acabc8f399220beba0fdf5e05eb6aca17d7817cd3e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (9, 0x3d4e230b57ea054caf82f656217afc31ea7100f5387c2d5f9c17afc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (20, 0x149f6614534b0319e9616afcd125784862cff0ab9a4e26aefe2a638389aba98a675a4514d2b0c67a508ea774495e1618b3fb2908229484118a29a5e24aeab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 6 38 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (87, 0x1b300b8e1e48a6e62933123031b793b8658e560b16a730e6bf183758cc1bac25fe29037bbdb1b98a40b4d3026de4e12d29f59b7939865a08032ca7f2eee7e971b404dcc2885a53e436f2728cb42a8b1626458ae702bd9a31589938d980586aecf234ae7f1ad176cca9c2432c6fe058b549873600c1bac86759a92ff0a21abb404d2b9fa6668c832a6f41994ed4ca9c1c654e3a19650d9a352f4b8da0e6754bd3329cd1953834ca9c7258b1482c574395ecd34ac4cbe6440282f392198f00a0c48c0a59998c2ccccc02c5a14c39af060dd622da01297f8a4cbce48a5b402e2d34c0166658cb4a7d459996f2cccba96665b0bbb9fc5c6cf22da0161694f8cb332dc5999742c5898962b9bcaf668a56264b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 0, 6, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0xe4f11671f889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x9445f449f22124b1af8f6367291d3e04849271ec6cf8f17a628f4e363acb799d65c311c331c8d64014629f1a2e65b914246e8998e044427fa1d00ad0c998e85f20b4237e920f73f905d9e481402c4067091ff176cfc8dfc7de4ac3e02089ec3164f433347999743ac5901ce00bcf161cc773a303b1b4c9d62c40e90102738026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x4f1e9fa02f4f9592de280b0ec404eb52645bc95a6ed6ac8b0f4046a8aae6bb13eddf2aad07c4fb660aa71789500a5aa7040053022ca9602353773429bb9a0524956a8c4ac5450286a281425080472837e7d41bf30a0df9c4fb7d7a7835493b6ea69bb9a44ddcd12706bc13773469a376b4c8588a6337052e8df4864cc6406727a5a0008ee750895802a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (78, 0x1a1980ed0aa80671fabb432dbd7dd9a6bbd5cc67c533338f0899c7eb0cd5f8f6646a2b2f6f0d7dde86c7bba16532abb274f7d8c1556c8062662c6f631eee8d8735bac39ad461d68130eb3ed875a0ec60a6a62c6f5ac89f3988a0b4c3ad175fedfcaff0f3182b6f4bfdb81616f0daef5729828786c15bf15b993caf1126d6e6844bfdc0b60358aaff0fa573d624b74f055fedd82fbb3517ab968bc5ddf5deae6aef572d74bcd4b74f555cf6e82dd3db15e1fdcb74f4d5c29c92dd3d056a05c0b68c165a81e9ad2e655646e3cb2371d591b8e2ce2539646262b2313759189b2c8c4d5646268b2313358c12e2c008e15e1c56ae0db7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (88, 0x7f5b8fbfadc71b5df5ad943e97ea2f035ef701f8ba24d943cc7da707b5ef79df58dd8d7be237c8d6b3e46b51f1a6c0e02a807bc9203de4909b97a6edcbd367b67a4b5ef4d1a92dccd496e57a8b783d45bb9e8c956e9bd6279c1f4b560cdde4a7aee02a4478cd603c66af9e02498f0124a77cc6cbbe636ddc0978de0245769e9e3b4f4e9d89782ebbd947579afba6f58db5bf3ad943ca6c39ba35ef7a5d10a78d5833973edae380a915ccceb2e02a47729ba9380a919c9976ce027b671e2ef3809eddc48de8e0275f70f254b809eb5be07e6de02466e85873742c31b961d0dcb0e76e6726b5ef6ddb60116db00896d6fcd3650ef5b0e6e2d7bde86b422d3560ce1a91606d48b0269c042b4e0211a5004ed10026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (19, 0x42b49fe10829309e0893b193dc27822a10829507548a3b193ec1827860c13bf05daac821e8740e268207133f02ac9580dcaf3fe0a3a011a0cff828d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2206
