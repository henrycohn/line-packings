module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0582

private def images : List Nat := [
  0x32200129f2611ea14e08200cd610119390232c4a618048cd2e32240129f1611e2540c09308990091409cc51c4d880ce5cd248a84f92080334ce908044c58a33242011f052260335427410512a66011f14b012698488bcab1b1cb9c00641582410067ca0b04d24745633b18241006941cb04de2534f12a1e40464c408cb839834cc0451cec53e3200905339820127152186710029c10a1a5cb9c406695840424a71848341c201133629c40498a818489a84e61228019c99808c3c54281904009f25322a13080920ce14264019697306e82d33019a5136603416971202538c0930891ba055cc0869e240498a71848332420122f520cd900487c544790109298612240335427410512a6601229638126984879570045e4548676a0d0910026bd0a5c1c34cc0461d4c9808e1a60671a04009b242a4f8808a1a5867c660228696180f8808a1a5866a0519b88032ccd800487c9441220033973611a814e0e200cb6b8d28208012a4a13080820ce122040197373006828482be4c7a04d9c08032db033e482004a1298601133741e813650200cb011868386b92004619d21ae0813a440193162850710064cd8a03262338ab82011988cc2adc812206011f253004518487ca0d0118811a3272e6e60d3101147008ca232507244e910065c5898204d9b88032c081360e200cb039834c40451c0a8808c1a5c66284e20248341ea61e330112314946011f14b053810065a5cc8804d929c6415d0330809204a34582011f2520d3710026c10a149040197073052518044c58e14dc4019316295213080820ce141c401973625519808c1a5c6331c400a70429e7536700090533a04009b2429919008a3bd02941e02286961a4a8808c1a5c69adc34c40461d528808c1a5c6945834bc0451e3360d2f01147434519b88032d4f14e08200cd0188812a2e6490d14e0e200cb1290401a7073048518048c98e33982012325208a0464c408ce22813639023418e9008a3c50243c4d9408032d5113080920ce935477c40448ded51e3301123941476bc0448e2a9808c1a5c671a00121b25124c8008a3bd02921868386b2026b61a0e1a4800308e30a4a4404e418049c14c14106011f253011230c29290e,
  0x1c0240c2629129808e3098a44000238c2629101214601233639101366e200cb939834c40451d121360e200cb8be6022869618ec53e5000905]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23280 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23281 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23282 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23283 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 4, 0, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0xa11780c39b0187320508b8061cd0000d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23284 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 4, 0, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x1818403030406060c0c0c28181810303260606440c0c9018194)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23285 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 4, 0, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x52dd20a5ba014b768296eb0c3c04222fcc7852f8f0a611e14c01878042c3750586ef0b0dd2161bb82c3768586e80b0dd8161bac2838b0507920b0e98161d442c3a58587500b0e9e161d282c3a705874d1d80fe3b01f8722770e44ed1b8bd03513dc6e2f38d44f61b8bcc3513d0661da8cc3b4188794310f24621e40bc8760791522922645b4ac0aa0d914913026684830f1c895a761114e6222fd4404700309490da62a1c513038a250808df052dc61b4c5c14b720296e20f0f341c2d34385a5870fc30e1f8e1c3f143698b0296e7052dcc0a5bb014b75061e360b0cc01619942c32f8586640b0cc61619782c3310586610a0d0012180824302848601090c0812180c2228a83c8c60612900a5b94103d60207ad),
      (18, 0x864da90573820ae6e415ce444539088bf40612960c252838a2487144d0e28961c2d28385a7070b4c0e1f881c3f20387e30fd4a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23286 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 4, 0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23287 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23288 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 4, 0, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (29, 0x15d8632c1f885761888a6d0914d9d1117c8222f9844845121ab622b97c45730090d5d156a012ad738522744a24e7139a3f22b9844d68a094121121ac412b744253f500615e1150a622a14e46197c8a6c6018241)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23289 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x446c0115cb62f55ea5c7e008a84e95d88522a154521ff0aec0995d8142d8cca4536908a6ca914d91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23290 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 1, 0, 0, 4, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23291 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 4, 0, 5, 4, 1] 5 29 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0xc0c301804b03008c0606540c108818062)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23292 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 1, 0, 0, 4, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23293 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 4, 0, 5, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23294 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 1, 0, 0, 4, 0, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x22893845124c8a24ba6c32a4d86504512388a2469144892289109b0cb88a2481b443a3688766d10e4da21c1b44372288da4511c48a2349144702288d04511b08a2319144622288ca63c4ccc78991871314e82fa9d05f13a0bc26c33d4d867899c42133883a5c7d84aa694911fdd24c98088be51121129264d1223fb23a8ec4634963f30ec7e57921d27e22ba608a6f008ae94a1d27d22ba56814a0d13069115d2522ba5c8982f10e93fa0e3da40a50a84b2fcab51920eb9f2f47ec814a10fec629f58023d042a780e48ee0b81dc16f3b82da7502ecea05d1cc129380996256e4ce071a1b4d273390346f24acda6931a8c493390426818d0ce400118678229b9e453744ce3ff914dcb229b9a65c620c78fe9871fc),
      (96, 0x64cad8c6c0f4bd5a517a35e4f9b5ec49b3180d4aa7d32661da08c06a4956e5528e20151c3cea387994710028e1e54fa64aa3877180d48a9515822a2a845454c8a8ab91514a22a292a356e546adc11514d51ab6e9d06ed3a0d82741af4e837445166c8a2ca114593228b344516308a2c591458f57b19445758d7c7e491515e5cbe72bc86e5750db2e5f3750c3eaa187cd72f9c2db0292f46bab57cdd470faa8e1f4592046b150f15ec662b589d57b196ad62715684a2a13eb5302e0a605bd4c0b7294def229be64537b08a6f9114deb229bdc4537988a6f2914de1229bc0a354f142aa0a8d53b50aa804537a142a9d28553e4f9b6e113bf82277d26c3214d86369b0c713618ca6c31a4d86404512608a24e914494),
      (21, 0x2c8bae58a76ac995adab39cb492112f46bed1228d9cf87301a9352998445756c8aead115d5e22baa4457545430fe2861fb22baaaa187e59af8632ad9a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23295 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x2f4470a1879d430f32861e47acad8f2c0f4bd11ba8e1fc51c3f6a387e942adca855b850ab6c91228de0f873c1f0d40a64aa18771430eda0532677da085e8a41026d79726cc2f4522b22111a494b915d4774b152eca4edd2c5628e20a74b1544544b48a8963a87da112500d82295d2c543608a674b156e71999c83d63447f7713260e264bd3e942b82cbf603bfa9f4a0dbd069301dfc688fecdca3b180f1aa7d2846d318ada63108a6fe114dfb229bee4537d946aa0a8d54551aa80a355108a6ff28d53f50aa869f369c2277f844efb4d86569b0ca48a2531144a5228942451281361979144a82288f84511ec8a23b1144752288fc87360c8a6ebb608c3229ba88136dd026d3b5cefe6b9dfe453765ae77e35cefd),
      (86, 0x1a244ec06729603be44575008ae9fa861ee50c3da45750d430f5a7cda1624d94c077d53e98d30ed03603be2a3881947102a8e1ee51c3daa38811470f627d31851c3c0c077c08a89a11513351ab7ea356f88a89ba855bd1c9a443934847268fa741a14e83404515e88a2bca741a3228afa6d1140da2271b444f4b90f2954b6d2244ebfe729111afe5e8a5d2244e3f6959603c58fa4b688ae8ba0531850c3c0457469430efbe92d9655a02814c69df68197aaee2f452c9f368189364b01e2f40a632efb40980f15a1cd7b7cbf00813684b93651726cb2f4532813680b9364b01e2a369a746d34e0da6911b4d21369a726d3481eb2b5bde739)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23296 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23297 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 1, 0, 0, 4, 0, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (93, 0x88bda1f98684574e08ae9a061e0385ba163934747268e0dd26a1ba4d23749a07e85711512222a23c9d05353a0a58e44241c884637177c8a2b90dc5de228ae03717748a2b641c4198388306d10c8da2189b443036888a6d1110da221a741794e82ea222f643c3cc115d2a22ba4c1878dc4ad820808fb839a306d3548da6a89b4d50369a626d34c0da697888be31f98784574dc30d4d861a9f0c354a39346c7268d0e4d191ba4ca3749906e9318fd0bf22a2424544753a0a28e441e4e82989d05287220e8e441c1b8bb44515c46e2ec91456f1b8bb04515ae0e20a41c4138388246d10acda2151b44294e82cb091f9a123f2c1cd1682901c6d3530da6a584442f8184a811353c22214044d4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23298 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 0, 5, 4, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23299 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23300 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23301 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 4, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23302 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 1, 0, 4, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23303 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 1, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23304 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 1, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23305 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 4, 0, 5, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23306 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 1, 0, 4, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23307 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23308 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 4, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23309 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 0, 5, 4, 1] 5 20 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x2201b744037288071f100dda201b7c4036c8806db100dc6201bc4382be8705730e0abe201bac382ab8806e9100de61c156c4039087048f0e091a1c120c33115)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23310 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 4, 0, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23311 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 4, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23312 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 4, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23313 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23314 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 2, 2, 0, 4, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23315 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 2, 0, 4, 0, 5, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23316 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 2, 0, 4, 0, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23317 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 2, 0, 4, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23318 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 2, 0, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23319 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 2, 0, 4, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0582
