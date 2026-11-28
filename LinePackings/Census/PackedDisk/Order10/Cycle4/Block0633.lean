module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0633

private def images : List Nat := [
  0x122c3095243804930c25410e138c02290d94453618044414f149860111053c485100674d911208033a6d5c404408cc93e2b33840229898ce0600912595af69e2f928a8101e78cdaa2a040718402326b4c5237c66b2b4c0201cc54d1138c8062a5143ce364d44008d043c4a200d043db364944008d043e6c0115148cef644699b88032d911ae6e200c86184022a698bc4a200ce4367174e08100cc22a0d7c94241804129840191074d423008c93e2914806645654bd426100684dc9011861221372c4a3008c93d3132002549a57c5f21a62c200cb4c46b9b880335f13b64a20048102082299279c0f1a62c200cb0088033a0d5a50281804649cb618801220b93c02200cc72e2964804545233bd42200ce836690010233991594043090e8366b83a6c3004a2240600910595af001845450f38c003091053da50088884dcb69c4a0119179d333304022a297ccce00910595b269e4f8a46b201b0920403388a338801220b6cc809298e3412379db38a46b2004a3008e645332014c740d248c4e200cc9ad311380664d654c453019915952f34002449656be027180454989718801290d9440e2326982c679b144008d043cce1008c9ad317026c2284889c483008a935f1120c02314f8cc4a3008c93e291208033a0d5cc0c510023410f3390201191549930115148cef03004545233bc005118e341239440453d233b4ce4080464d51010c2449517b40482046649cb12004549a77c44a0119279e29120c022a0d93c483008c53e5148e717b0ea200cc1008a9a62f1400674da55a5065080474d91819020119353e08928403388c9ba08100cc228cc2004872e1312080331cb9c44e618044495103a08100cc22848718045499101102339919ac48200ce8366b83a48100cc22a0e00912595a7011c61215283406408046454f200c24424f6ac001a5ec200cb40804549a77c4801221379dab01046649e98ac803090e8366b008c022a0d7a448200cc9ae2f0110233a515b404119917a57350804645e74cc4a200ce836696457371802414043090e9b57100806645654be0e4080464d471200674da55c4483008c93e2b0104674e295b4061008a8a5ed8bc699b08032c043091093dab,
  0x1218401a1372c047204654991409ae8480451c487b080940cb011f24094c340487a880940cc012704094c3384892880838cc10270410cc53c008b8c22290d009840191072ded3c64a2a04040a703014c238025100643991049845450f38e209b8c22290d048c24414f696408b8c22290d902081188c72dc09c0c22290d509840191074e42510064399144002549a579cc82004a8364f61944009d044a029b8c04288c719719300448e065cdcc01123148803322b4bdc26ce08011476194400a1243c026ba08011470440453d233b450200ce9356901944009d043606920407308a138803320b9a40e00910595a70122e30952435e293080440cb009ec2011032c523008a835e912186011d054850200ce4366b930698b88032cce510029410d8b06b9b8803204a7180484989331020125153c4e5100684d898b0699b88032c53200ce8356914880331cb8a5428b080448ce33102011d3544d02004872e4d121860121253d8e1a670200cb129c601112645d0019934156350a4c2011033a710114f48ced6386b9c080321d300910595a7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25320 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 3, 0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (19, 0x1c08c83610406c22e0c811807090c28d6485dac10a358212bad82005283b0f00611920a143c12287824ecd03951404c70404464800a8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25321 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0xa82431461461c04fc4e11909020812045c2302944004607f0f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25322 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25323 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25324 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x420322820a3d04141a0828240015e8002b88c6001ee9d83b985a462a74f75be1dcc2f3f98007f2ffcfe54e9fca9c3eb80e48a76c8c5ff9ee9d73b9858462a70f0eb49dcc2e32185a6430b0c8617990c2e3a53b074a75ce95be1cdd6938856a710a20de2e89bd19736b9ca6d737cda8761b50cf3312f26a15007a0701a71e01c8a18663a106e5739910a732214c2cc6c4c591d9831da2f135a2e2a1c72286970ead1b960a371558b466a964a761715122cc6f4ae0cb15c1872b82ae46300caae2490887f2315485541d48444014c0cc29815251141c9c3ea130aaa26154e4a3af49475e1290342453d6463008894a990887e2093303e02f07a0750eb19b1c8a1e393b346e5450d050f1911923123245c5450b31c1),
      (26, 0x8c5ff265ab43b98569626652c4cb25498049ad200a68309c1d5a412fd2317fa7ba758ee61523c9ae3218628c1598c8618190c29321850642e4118178a2d6dc45ad9e898f590c2ea210192)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25325 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x7a1478f42821e85063d0a107a14b9dd0a54825d6774290ee8539dd0a650e3629fc768d391da731d32b83e6422185360fd0eb194)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25326 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x2bcaa94b132e0a686d5e5532f08825e1102c1681d0414babcaaa3e9d7a7f3008fa81a2fe9eb57954e7d3af17843f2ea953388178962661040752d319b388418b963816c0fd2d31945962805708d55e5559f4ebb2981084c2aa0fa8192c6b8d579550acc3c132d61a54978053434a8728d545c0a263cf410508a87395508762a1cdf54219e6f15012a4bca080e03163c0000a8d4f8e995c21251b1be5541f14805628d8e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25327 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x962669784422f08855e1106c16825080c9b180a23f98067f2a917843faf0880623892c441d4e211f2e58df6220f8c2028578430b080a42981124c2aac9475db080a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25328 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25329 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (89, 0x3d01967a02aef4061de81093d01f32c842e5908bde8102bd022b7a046a5908b8b21043d02320e01981c02a5ca3ea3c8507788158f1033c380448700847881183e0ad47c1441a9197350ba2370a8c6e15e0f823e1f041837090c14286254e840015ce230284824ccba16dc6f9852df30c5dc4d73b4bfe7697faea5a40824cb3a16cf6f9850df30c1c22b3360c2b6c1854d64bf594d5a39a9d61cb418e50eadc62ea3842f1331300dc8f59be5c8329ac364b946396868cc4bc3723cf6d9702d84295b08523592eb6a3002d4600194d63b25e25209334d068259c441b38885671108d22aa5a45530e5a1b20932ed0681d9c440b38882653582ccbad994d64b25ac1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25330 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 8 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x1f60c93ec1917d8326f902bdf20573dc0a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25331 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 0, 3, 5, 5, 4, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25332 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 0, 0, 3, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25333 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25334 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 3, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25335 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 0, 0, 3, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x21e11d43c23b87847d0c4dde1686240986185a18b08637e0c83e3f80e17f01c4fc028608604c098628090c2fe039dfc0743f00a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25336 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 0, 0, 3, 5, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x4689069311a326234a4c469c988d59311a91a23864a4d548973b912e79225cea3c4b9c0488480910b01220e42d04c7899a8e02a91c0612380c9c689078c0a0916028a2458a448f3f82181b043032189bc4512038130bb1447de04c2dc5120489171b123fc20243fc048808338930641d622601c44aa4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25337 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 0, 3, 5, 5, 4, 1] 5 11 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x4c813c4001cb30211a5d8c94b40bb95810f2b0226244f9448eaf891557283aedfc074bf00a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25338 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 0, 0, 0, 3, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25339 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 0, 0, 0, 3, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25340 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 0, 0, 0, 3, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25341 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 4, 0, 0, 0, 3, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (47, 0x14919ae9631ad2467aa48cf34919ed080ca51807340016e8002ed0005d5108463f93a87f2fe8fe54cc788d9a21030643288c864f50cc4732192d433122868771c42a9a198946d439e1e05847892ba210351a349e3469350cc49a063253ec71e778e24789719e0a910f02c6778e294c0d19681ca6d154c98556ce0d2d8f13313603aa1e05e4d719b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25342 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 4, 0, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25343 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 4, 0, 0, 0, 3, 5, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (72, 0xa794411e2360c864dd3c9e9a793d54f27ce3c495468d24a793d65e27d4bc4fb468cf9912ee9225dd644bb9c78970912edf4f27b69e4f853caac80910501220642d03c789971a34374f2a9a9e554990ca08d1a4b3c17026c14b9fca98b196c5603a8ebc55bd70e8bad8a6d5b14d6a805d5500b9aa01774f27d29e758448b1232221064442e9e4f653ceab8215d06452ce04c4cc098988917155850d204c4953c9eea79d594f27c69e75753caad3f9a5b56154ea8072c0487ea9d2a711300a9a81a5469eba7954f4d3af29e555534ebd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25344 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 0, 0, 0, 3, 5, 5, 4, 1] 6 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x2000b9b012c76cc6eabc29ac3c2098784150f0830c8a58c0989b8431c16e080adc100db81fa9f638d6cc8866b8ca5ab13eb5627f6ac500e21c614c235a793e54f3abe9e555d34ebb9581032b0212244f7d61433b431234f27be24554535032b3d71b4f2aa2c98775930f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25345 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25346 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 0, 0, 3, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (65, 0x3d00c87a01257a214af441b9644fbbd0fad7e1419e80503d00ca7a01a37a1f52fc283bd00a97a01997d02aafa055df40acbe819b7d033afa067bd00877a0112f40205e80425f408abe8119740d02f442f5e03fcba0661740cfae8198dd033fba068370055ee00c3dc0196bb86f7770df2e81c55d038bb80425740df6e81bf5c01f3bb8729770e56e610bddc399ba070f740e5aee1cddd0388ba072f7308bee0102dc022bba07197008d6ee1cd5d0389ba07317308bae61045c0232)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25347 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 0, 3, 5, 5, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25348 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 5, 5, 4, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25349 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 0, 3, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25350 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25351 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25352 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 0, 0, 3, 5, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25353 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 3, 5, 5, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25354 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 3, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25355 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 0, 3, 5, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25356 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 3, 5, 5, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25357 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 3, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25358 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 5, 5, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25359 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 2, 0, 0, 3, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0633
