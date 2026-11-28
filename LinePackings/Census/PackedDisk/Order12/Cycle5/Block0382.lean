module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0382

private def images : List Nat := [
  0xa4902b29e023227bc902a29e0232278a9950105771a484cc80b3222551e74d4809b222559e7bb80481a4a1228dbd080929e2441a7b0eb3625d15100653ed30105561a08545950105771a48b468d1200b919c4b3d530105561a08b3c4820150332b353c48202d0332b3b440440a8e3496d544482019233af575993010d450910552d101053619c8559930105571a08bca276514971002321d61024c22a3591aab8580971182322161014e2327485c0491a8a121ed6c96385cc9ab880bc28d3480f40944902ef120878aa8ca2848202ce33271b38d02018812a9395d42a322023927b28482019033ab353c48202503329753c0440a4c342d55480440a0c33ad5548482019033ad4a81848da6a79c6998ea97598b818045565701051619c8808c0b3aa464d2b540482024e3329774d96010d45091081840922e4551ed940482014e332d45300440a4e342b79280440a0c33ab793ed51200b81984a3e571200b81984bbe551200b819847d048201503327653e970105361a08546971200d919c4545960105571a48a3d560105361a08bbc0440a4c3417553c48202903327793c0440acc34175a3c482015033276544482019233ab6a3c0440a4c341775440440a8e349b720191a59477c902a322995c877a8409d1237598b81804010d05098f44af41010d950c55c2ceb3a553400d40944010ce50a4d442f48aaef954456a0c074195010d65091243440acae4544ef7540481a4a121b79b2f1550457a0c0754d02018812ad3aba573400d40944a8ad34400b719840584a81ab243cadb02ad340457a24a758d02018812a9392a9701051619c8a2a571200d819c4b38c08d2646246b019d61209582a4c100cea490d8594401196338558224a339961020a22255011d6119558224c019d623051a2a48122162014e33292038d02018812a9301154309d2442cc54a9701051619c800914611d355a0602a5501051619c8029940105371a0850a5701114619d07580481a4a121b5a4d84b392034163730d0202c812a93928482028e3323720254128d7821ae20194128d7921f001142b518893cf1ab993010d650910008cea491682cad838d22018812ad55500440a4e341b71215201214619d633a150099241156638d0202c812a93548482028e33237822ad95c477a880028482024e3323563ad3010d45091001848611d2552360104a71992442b60188c409d2542b60114c309d2442b6011cc119568225410104950cab41ae03993010d450910009c623110b2a74028482019033a744095201214619d6719961020a22255201941195672212229941024e3221740a162014e33292201523099043ad4,
  0x10487198b85a743400440a4c551f70088c3390bac2f29d9237558b818041014f450c56cad00104a321cd942b60088a730c9ac2f20104861a8b75a320088a33209abaf281ab37580961142551960105371a08010d25098f452361010d950c55c2ee934c0ac2e47246b010d050a8d449f683ab73480d409440088c33a49bc174011d71194d8225493440a22e4544ef75402612e8544f3754cc1020a222572300271ac88557343c40a2ae464cf175402612c8544f39bad53400d409449bab73400d40944aba173480d4094414006412cc549f5140064124c551f7012975484d821c6b38483028a23233ab848302ca232331540471aea645331540471aca64533012f55484d821c69d402612e853cf1a4c02612e853cf1122b38580b7198400ad3338898b28a00aef448878aa8c04c02612a853cf104c026128853cf1758483028a2323340a9255811611c6120065128e65a3285848301ca232752018e55851a2246010469228e85daa40a5755011611c6201965504f9220685cc09baa46246b4080491a8e85daa008d063893b2a88100ce9410dbd144100d04494fbd18401848229d4b32705008eb3051a224683ad53480d40944008d023953b32881008a9220da59c60080481a4c75568b4040922a453ced95502b41a03396583848302ca23275820ce1024c22a97b38cc1020a22255740cc1024a222971200481a4c7557785840922a453ced008ce94116aacad6caeb854c34b8800184a92216a3cad34002712ca64d3544840a2ae4644ef94048301ca232b701142659c8a44f3848ce1010c22ad4920d01014e232d44484a3020c23ab7100d274095b312a008d044956ab4af201d634055921aa129940111671a1234112009d45119601848229d2a323650046b2092a322e742abb4cc34b080019d023053b2a8874048302ca23275440ce1024c22a97038483028a23233020ce1020c22a55758cc1020a22255038cc1020a22255010486195075a741280441a8e849b700888628d4b3a70120065124e6523710144450ccb49f00088a33114b3a70008065110e6523204048301ca23275040ce1010c22a920204a3020c23a75ac0c09bae46246b848c0abae46246b011941195672212008ce23116a2a3200912228d7a322e040c09baa46246b544482019233ad553c4820290332d3a3c0440a4c342ebbc480a29e2449a7548482028e332d1740d22018812ad5550482019033ad37aad30105561a088da8d1200b919c47d9530105561a0873297010d25091083996010d45091285e8d3480f409444b880ab26255a274b0809da22551e705aad340457a24aa2880b49e2441a7a2880bc9e2441a7,
  0xb3a153480d40944754d00099241156201c9b4d833c68a20189b46833be4a20195726071aef210116a364f2ae06a495601051619c8b4c026128853cf1b4c40822a453cedbca151200b7198495d5401051619c8ab802612e8544f3acc04309ca441b7ab802612c8544f383448302ca23a7574c0430aca441b5434d01024e22a9782cce1024c22297b4cce009904115475593010d650910348027120a65537a3d02bc9a03416544840b2a84644ef7540430a0a449b7934d01010e22ad443c4a3024c242b774ed53400d4094474eb73400d40944934483020a23ab7756173480d40944acdd73400d40944010c2742c86d57310112a36eb2bcf181ad375009611421200481a4c75d74550482019033a76201d3659478d10283a573500d409440104871a8b85a6c3400440acc549f50188c12a0fa22563020d95c457a28a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 3, 0, 4, 1, 0, 1, 0] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 4, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0xb31be040dfa01c92800bd7440231be001250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (37, 0x21f5c310254607dd8843d94d21eca670e893306d4aa0388a8e1b52b60d64b88652efc31812e17da590bed2c05af03c2b32d812125609e53f84849d4291bee0aa79d055e028484ab42794e012126508fac784003401e94c20ec6ae06a35c031d6ec1677ce0acae70488af0200ea40e228806032d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x48492865940816bbfc18c9250c0eff05feb1e2ef5bb09e5308b64578598d702b0df7155df38a51ab81e94fe28196c07a538098f0144f075226279d13257389649d44b24ac25926512c95689245104701a022832d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (35, 0x3d29a476b4b237cbbf21a4b8896499860781e4275c320695403d299c76b4b041f62120695b0fd025c7d95183dc5471e3b700e52a5478edc21eca9507a54a8e52a6076b5323a76e11ca54b0e1dff86f977617da991b654a8db2a5c6d952c36ca981abae18d14aa067a55033d2a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x9232ba471a2023200c91300349231d44a98f022cce291667109232bc4898ed238d0f11900688b338e44c000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x13a65789980344b9a1e290c76944671c9a80005218ea288ce21446714a031e04f1a6f274cae93500349980324b9a20)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (19, 0x172da849d33165cb6a02c092396e7590b73abc599b1c2d49229666c842794d65812372c09008cb28086593fe574a192b265795449d8a977de53926e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x300c6b97e6408bf32ca5f99572c090016048e0b024045e92022a893b97a48e0ba77e2539277)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 4, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (57, 0x7219c5398d361c10184e080a47219df38e0311c1021c1e94d43b5a5a1be5e01bd27f8dd25726dbc213669541b34aa41e94d06cd2be36695b1b34adc7e81306cd29c1ee2a61addb84d0b5326a77fe0f654b03d2a5876b5303b5a9b34bbff1a16a6ccef10037cbbe0bed4d99b6a64cdb53466da9b0bed4c197d88468a56c33d2b619e95b9894aa0c4a5386252b60f653507b29a0c825726252a90e22a61894adcc793fc194bc00c604c05f6968c4a57c613c21)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x1de677cea80c476c0873bcce29db0148ea80c2749a6c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (47, 0x245003d2031e08f9a6c47cd35a3a2bfd1d15fc13ca6c4689338cb2800ae94308cda5b459e0822a670d1280be889a6941e54aa136a6427953087486c432c3d20f2a5909b536574a15426d4c20f31050bb52485da9341e533a1369610794d082d2be40c4811f83cdcfc1ef08089043f079c1fc436cfc1ef27dc0503de5dd9f32854f7977c7a4bbc3cc3bc9e61de0f0812e784098)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 3, 0, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 3, 0, 4, 1, 0, 1, 0] 9 510 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 4, 1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 6, 3, 0, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 6, 3, 0, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 6, 3, 0, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 3, 0, 4, 1, 0, 1, 0] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 6, 3, 0, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 3, 0, 4, 1, 0, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 3, 0, 4, 1, 0, 1, 0] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (84, 0x5e6533ad993717632b2b4da0e0f7afb2e1683d6fd3cac1f6655b32163025b817e8d66bf4fc75fa4bfafd3f0d7e92f4be09bc5e869a2f434bd7994d01b52c35d8cad06b274c329742babc385a6d0cae5dc4570b420b7e9e60db3b1ad990b56b3b561aca405a6d34acd468964eaaeb1e629581faeabfc5615dc8e415996353cb712b793854f2dc6acd3fe5669ce02af0113ca0f811f58c55e370a9e4ac54c8bc4a646484eace7aab74fd52eba8a84d9253cb70a991ad136078ea580cf5201b0a8c26f544011aa10a97506a6627e34f13ca0ae9d5f204e7ae0a6c0b3d3607a49a813d4c81da26212342b31b497c8574b6866a5649052835ae9396e84941c3a4a0e200b31bc03924f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x352f79dab2484d4bdc05184da34cbea9a69b18d2998159a7823456d45a112b8cfbd526713d933720859b9040cdc81f66765932767145deb24a6497b5327e232c3401951fd2c9daeb16635aab34e745577ccc8ce0909fafc31d6e0c528d5ea200890401d1a640ecd8dafa82649b9629e9731031718704ccc2166f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x7585443fc8621794cfafe69525074e8be6d4c1fbc6fafcf6277db8e93e990a963c772f9bf797c08cfb1b4371ef351ef6522e7b29153cb5ee9e5af78f2d7bd1da8b83cb5ee5e5af76f2d79d21a45bbcb5e79e5af3ef2d79c7ade073d35949e5af22f2d78f5669293cb5e05e5af06f2d7857a6b453cb5e49e5af0cf340be796bc83cb5e09e5af08f1c7887868763bf031dda79dced3cef769e733ba9ec1da79d2bcca9574b8623b300057eecb4e970b05fa445bac2a157998823b5a8e7460022f32a59d2e18ae8c0070ca5cd0652a85d4ecb6e970b158f2e0acd3bfdcf90d8e6c87574600339f21b9cd90eee5d0e772045638c2dd9c424a4e0935a53cd953864cc54f364ce0935952c06c26a0511bf1204de89046e891eb72a845b74d86da18d66c8b73b626b4daf0456d6822c),
      (33, 0x108521b84290e29918b824eb36a6469c758544c1ec0d1fcd3c83b516169bb2bc19db5563c88eb1e3ba59a60a41567294c8d34eb0a8a21a4bac15678a0ab3ce43496d636beb31b5f5609c0150321715e533e409a21a029642acd3fd093acb29918be01b13ca6469e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x93ab36c991e023f24bf25f3dd8ca9114603f0e2c946525f3df8878ca4456c6e1f91e30cd11d24baed465489e301f97164a2b66fb29c43c63a22b627180fc88b251cc456c518dafd704e01392205548e4ad1e5af51164a8e796bd4bcb5e9de5aee7164a93796bba43b24759b9074cdc83d66e41db3720f2344eaf12376a8d13ab448dda6344f4912378d6dd38bc8a9c69b74e2d22a7199089744844ba61792432012238fc91147adb02344dcf178ddc8e5b61c72db1e246dcf1d27fd8e5b63448db962bccc04975de89b32cb086abe3777ed1953598d13d2c6548fe30205d18102d8bc6f04592d962c96d1164a9d8af330c53da9226ccb4c21ab086e01cc36f78a22b66510f1ae891bc74456cc221e30e9e487087e44c43b231a1b80710cd10286688242f232e148ee709bf81),
      (32, 0x8af33846ef02232a6af180fce8bc6d8459289a2bcce30dc04486df054456c5621e364d347f4892021c13804653afdb2392a424baee46548d6511f99164a2c233b90c43c66222b62f288fd18b251d4456c618dafdd04e01588ae5148e4ad6301f7f164a3d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0382
