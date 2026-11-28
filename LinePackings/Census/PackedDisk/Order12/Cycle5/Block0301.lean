module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0301

private def images : List Nat := [
  0x1008c519d2442b62398a042a234ae93004881152732b6011c6132c8552330091221a0a63ad51008a4199283ab6000d0111c85329301194501c811a13100c85121463a76bc90d7d0478a880100d0411d2532960008e3099042a54232ca03a62342a910216410d25328e10212410d4532ce0184a2410c74af4612d37015030914711958015230916b11937015030914019d620a0c52255101544189283acc01a0e20a4c52297000d07105362a88011937015030914800d27105562ac8ab1c99d8878a84050804b20cca49f09d923ab98b81804008d02290e652f21280645892a322e00048510d463a70010ce60a145225610206222cc549f5000c223a0a64d351020821aca63a75000ce20a0c522552018a13ac8342b3010d0131c8552f3010483315075a742019670950322540088e3299044af40088c519d2442b67118a042a234ae9612ca03a62342a9102062224c551f7200483315075a74011d6608d4522503004a2410c74af4100ce2220c54af55080643094b3a7095e0b6d0c57a0400184881152732b612804620ceb5232201c6132c8552330104a61916742b20118a03a62342a930212111c8532d5009443228e849b7612ce02a86122510118e02a86122510088c3214e84af41014c2190e84af4101483119283ab6010466290eb5232000483115073274010465510cb49f0010c263a0ab4d350080653088a3a7001048638cab42b20008e1298644ab112804b20cca49f001048530d4b3a700088a4199283ab6000462290e652320008c119ca442b320048530d4b3a70200466290eb52321008aa20cd942cebc5840566e5a467b2040246933bdaba2040246f33bdab20048928d48b2ce1008aa20d26c2ceb518404e2e5a467b1804740556a24a15e0604dae4d565a0804520d26c2ce90048a10ca63ad0055c615e706aca932040252568bdab138c024ef14d56d11006731534c6f49808cb09ca41a1513880355975cd3154d840562eba46760804520d4942ee32040252167c9ab3204024a147ddab02046836857caca11006731498d2f2655c405e705a467b4d840562e5a4670288c8d84fa224630804522146caee1180463a155de488d58405e6e5a46702046848977aa8c11006629147caf001848838959b2ca30804521d26c2f504d840562e5a46700804520d26c2ae32880151927da299808eb098642a9115a0604dae4d565059c6156706aca913080355574ce2f9808cb19c2442ab5598404e2eaa467ada691b1d1510068d9840566e5a46702046850927aacc9d9840562e5a46730804541c86deb3008d0b11c853293a598404e2e5a467bd18404e2e5a4670518404e2e5a467,
  0x10d073053b2a8801048a28d2b322e6008e50a1441a560008c509d241a1403090129c6452f3040c223a4a655370104673110b2a7400804628cea2232301d0112c853293101103124e62a971200695090b29ec102163110e62a92612d4501c811a1312004a48cab41ae0118a13ac8342b3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0xfa5030ee7de0dd32f0c091d092a39094bde0b32ea09287f092901094b490a686f094b29083cfa07373807373d06af00052a62052a6104250c022737022738022739038e9f02272701271d00023d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x92a72202847261d3d0b32e80b32ee202857212ab9212abb0928b4212ab0212ab2202841212abe0928bd212ac1212ac30928fe25a0f0242010214c21214c23094b482364d6214c1b2268aa214c1d20285d20284d1f180e1e15b71b43d21b43ce1b43d01b43cf1b43d11b43d3083cfb083cfc083cfe1b43d41b43d5083cfd1dbb761c24f21638d31638cf1638d01638d40737290737351638cd1638ce0737281638d20737341a2a651a2a631a2a641a2a660227290227301638d71638d807373a1638da07373f1b43d61a2a6b1b43d71a2a6c083d8b02273f1b43d81a2a6d083d8c0227401938c61638d1182b0d07373307373217a6971638d51638d60737391638d907373e15ad2e158f0514087a1225ca1315c312203b110264110265100201),
      (1, 0x20283a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xfa5cc0fa5f60fa5b02364980dd32e2be7f92ad3342924b328bade27095a27095b0c091a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0] 8 190 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x31371b31371a052a5a052a5d052a5e32266d313742313741052a67052a6801273a3034752f34622e95a5052a69052a6a2d25aa2c27222c273d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 0, 1, 0, 1, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 1, 0, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 6 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 1, 0, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 1, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 1, 0, 1, 0, 1, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 1, 0, 1, 0] 7 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 0, 1, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (59, 0x555d61555d634c5541544d7e544d8f544d94544dbf544dc5531a795164e150e9814f2744524a7f5250405164e650d3eb4f3bf14ee2904df7b64c53eb4b62904ae4e649d0404803cb45ce9c40324645cee147dadb46bc1a45ce93389c8937191243a76c4483d24483d443997142f209389d9f371971417209401d9f3f05703e17a53dcdc53b914b3c85513bb9a43a849c333252395f94388d0b37763b36033e349cab35048d349da5348d59330d59331da5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x5b64f149e3eb58e4ec5acb135963eb58e4f157e91b57e405566405)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x604b1349ca70544dc75f196d49ca7f5e83ca45cf2f404d935d999646bc025c03ad3dcdc4334dc3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (77, 0x402fac86caa9851486439912401c89824e9384afad401cab38afac47ce4f83199638cd93824f2f824ee1824e9c38b246812fad38cdc338b2528064ec7f691b7e5d67734d92734dc175ad4275a7447d69817ce4e16a4e4f7b94867a276c7803ce7983ad7803d47803d277d4e976f5d4758f1f7484d474848d6fcd866edd65734d866fcdc16fcd926edd6772996d6fcdc7594a70719a796fcdc56fcd946fcdbf6fcd8f70d5416fcd7e6edd636edd616dcd2d6c4aa96b3c026b3c1a6a5adb6903ca6883cb675d63675d6262db85675d656677a3655b8564f5d46354e943f63b62df94400d0b61833e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x8839a48e4dc48e4dc58d97a58c72458c724389dd628b049c6677b68af24589dd6388114b870551)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0301
