module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0021

private def images : List Nat := [
  0xab5c7849440090040a00229f261804028488366e3524c3ba0a200480090e200cc94146a398201152820ce8304022a9240144a08cc8cdc830812742ab4b086009d2855656a00a2304674eb0408c0929147c58465246200487c540309845522f9227160dd54acc0200c27288c9c688008d4611514cdc01194e23269ac04032a48a3cad82902a008c8cdc61410a3008c9d5c28390601153ab0d04384023292509105180464eae742a09b08a38d3474c11611471a404648c24417574255138c02256d44a8650804645ea20282449ed818081480453e2c301025008c8cdc6100c884a8d2add0ac8c81008a7b410919020114f688048225569dea201503090ea498402a4233234720805304674eb0401ed3c24a200480008a119919b902441c401994928806484853eb033e0d3ca8a200487d5a7849440090000900229f161944040c243a74649b53ba0a200480184c41150acdc020146121d38b0c20408c7553350a8a4100674e2c12150200ce9d182821c401994928460208a955f1600c26208a93eb011814221d36c142301c4442ad928c20388ca4d315088051910ab66e838d20090da289040aa0339736122999d947a840245f41b26959804100ca8224f2b6ac2028233a6b8200e3304022a50408048291269df40100c119d35c1020190e849a55d5f469e1251002400823214ca45f2000483008a7c59091a80121af5100433102549f584a02a00ce5a5840104c419d35d600019820114f8200078d914acc020002800ce5a58400127645ea10080030c40090f8a8480488aa3cf1640ce4100254eac9c527651ea1008812a04019d3a323378d954acc02080a3308e9a63410106511948be402094673269ac0805310233a7580082519948a66e01186a28487c666011ca1220dac8025208033a7160048710066464a3004e511934c6820190c22a4f8d0402218674d71a00404115279e2c04527649ea1008010204449a77a942430c023a75846693b28f5080440a0a3008c9d5c99c46eaada601142030c8a44af900c22220eaadb22018a30910acdc03408812a8f6c802428c023233700826215489df20185422a4f6c10020242441ab71a54881c6121a559002a19914ae6e0008e11a0b6c90011a04449afa280a24848836ae33a93040c2434aba4a20718486956030a846452f928c2055d059533655d3040c2434ab201521220dab8c0229c2342ad92013881c6121a5581d3040c2434ab,
  0x118e11a0bac9149b811611471a542a300472670309488100674e8c60954011c99c0ceac013611471a6ae98e095b4c02304a700904d646ab92764e2a1008402a06121d3a31c6ab04022a5044a8f1b229598042018e11a0bac90255104019d38b0023490453db580806911547a62c3005023aab4cd8e2020caa4679a84034088935f45008c3284893e34100923220d5d5c601202449afa29c68304022a92400ce6080454a080100a732671a60201904551f19b1cca9880122335080441a126aeae03266200487c54201206755699b0023394462635926911ba6b698049d2237256d3008a00a84644e99ba7549d917a840240ce900486d144a09d3019898a88e142a033133512024540672e6c2564f1b229598040088e41a0b6d650149c0331355108093102339758284c410068566e010cc12a917c9004c46e9ada60101178d934acc02000e1308a89d33009c83008a8cd84029c2342ad92080728c2449b58100c3514243e33a49a640804545ec754c4009119a9028388032e7464d311baab6980450a88200cd9c5ca13104019f59c08061942449f1a0806828886beb2aca0d121e751014941a243cea200402418672d33a02506890f3a880300905090d7d640121c401971930403218453e33a0804438d06ae74201503090d9d1d1a3c6c9a56601140248c243db583804a08d05b64871a0c100899d14093c6c8a566012b349d917a84022880818486ce8eabe47541a81008030988229f59c004028c24367171840911d05a6ac15148200cd9c5c242a04019b3a380a2310233a75808c0411547c66c018524114f6d6003098822a2fac8c013910aacad93a06608044ce8aaca0d339634900a20246121edac008128c02323370080518487b6707d627549a810080208c8532717d0041390a64cf1a5670699cb1a48040950200cd9d1d2ac1a672c69200404194464e2fa090051a54795b001186aa8487c66012904019b38b800231023397384a90699cb1a48004e0d3396349015849a672c6920080628c243eb3800d02204a9bdb4838cc100899d1402198812a2fac88072a06121b598006608044be0a0000753da810086101ca232698d04603944441b590102710065c64c100c8a3a0d2ae602099242a277d404129c664533a000c8808a3bd02820520114fa30ca202a2441b37194404848836ae30144908cc8d1c8ab60793d440090030984549f58228d71e125100243db03ca8a20048,
  0x1028480453e8c3100c509127d606201551220d9b8c6755820115282004550466466e4008a608ce9d6086100ea4d233c54ca4cc40090f8aa6c88dd54acc0200467288c9c6885090c011d3ac0ca1228023233719402504893db034804a09106adc613aa83008a8cd8e012668556d40800248488356e3008ca08ce5ce08]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 0, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 2, 0, 0, 1, 0, 0, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 1, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (21, 0x102e20040b87c102e210689e5c192873020b8981700f70542f9c122d8e020b8d00e2798040b88c102e220389e640c28570286b4c082e320184aa005165e0080a080002f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (3, 0x102df70782da41c00c2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (40, 0x16d1b805987ac15a071c543f7312ca9b44b2a9714c9bd82033071420ff44e2eec080cc644d4dbf12c3e944b0f80124b354492cdc11d866845590f10816a84000970f966082d82ce0f4a1a03a28450e4199c3607e90d403c83371d60983f183081920bcff0c2d82be0a9f384262ab30a5c5e8262ab5091c59423058808057042015d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (11, 0x6d44681a966ec68447014c9bdc6759db192450863913d18245a85e919b12449045d9151)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (37, 0xa20ad42847c8c9e0a5f27000dc9a305d2616c608281b02597e58940eab204991c8a289e20a07089359522403c608f0a622342d588a289f2216670873ef02049918843a1320a05e07d2b4b20499208126491d076387d2b4c1f9c54c7d2b4a1e80eac7915bd1dc0b60741b661cc7ea04b0f541c056586f911b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (21, 0x2f1a822d82b44b60b7629c7e64b50b902d42e20b3120829c7e6cac0eda29c7e68b101912bc0108a91fa62b03d64aa13482a47e94731f9c12c3d98260fc529c7e5ca59121)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (93, 0x10a0ee54283da50a0f8343c3e3d0f0ef64283ef10c0f7e42849410a110842848c4ff1f2e4242ce8ff1f2a41c7ea5040b3b40c7cc0ff1f2c4047eb9031f2f4047eb5011fac3fc7cacff1f2d3f40290fd009d3e80294f91f203d80190f22e9e3d09f44f22e9f3c8f7acf10b4f334d640ee4c363b53a6ceb11d83a5decce72dab390477c1e0b533658bb0985b193659104965f9a2503ca0e349073658b58d9638b3659098e063e437cb5d4dd4db9369dfccc443df36515f4963f612590ee0d943de3650ff4d9452233cec44c4450731115f8c445263118bbcd283863457a90d758fe34a0e1cd512793457f40d2875d344ff10cf3b10334d644ca2ba53118facc46442325f90cc463e531a1834c4642830c02e4c3009f07002e8c101862f878f8bc36162f0d860bc36172e80db8b9156e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (2, 0x2d82dccb50b74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (9, 0x11c28b546c2ca51802344586a291432c544cb2d514158444c487510915b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (1, 0x11e910d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (39, 0x1424f364f1f895407e114f925104b2a0112ca82c5326fb080bf293c7e244e8bbb4202fdd4e13cf44b0e7912c39b4492fae124bec53763b611564093406814cc02343e59624c1f88c3d28660e8a0f12e07b50cdbe192a13074b1f9bd2a2e550a5c7312a2e5a4a1c6d92657a04916915225c0714c9bf0675aa448245d463913f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (37, 0x1680c875987fe1640ab95880165604f28579a3814e7e49571a4b95b0e382049949534bac539f9195971c1550426d560abe5506b49534bae35d5fc950573820499454c3d89539f9214c5d1f204994c8126541d076454c5cfa1f9c5514c5cf552c0e3c7915d15201774741b6951883a04b0e6851059d46f9118)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (66, 0x61cda519225654e8bce059828316609a85681ca4f925704b29f314c9be99182e014210013a2fa462e114d8e68dc631eac04b0e1312c39645681a215a06598b662f62d98c987369661cda5d890d48614dd558103785f0093987369e61cda7d873695614dd398537546040ddd8212006040dc137639e5fdc3313406845f004202d82c10b60b497b2f685e12e783607ed0bc66cd6e56e35b95b88336f585d832a575264e5c92b383081a30c2065c2f37f95b957903081884a8b9657162934a1ca1d2871b70bd60016e54ec5b409196a81d04a973b8170648)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (2, 0x65493a1952526)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (51, 0x19182e11661eac5681c9150fe444b2a4414c9be19182df142100d3a2fbc62e1171ab2b3c6a1ca4c4b0f3d6997c35a65f2811d83dd7f70c310816984000690b60b002d82d05ecbd8d784b9d694201c3607ec68c0991a1066c0cdc1b4260fba0c206542f3fc10b60afc2d82cf0bd0f38262aad0c2061824716308c15f19f00aa5d49b4d9d63996698bc06d33c96658411225bf514c9be59182d118e44f860918565942845d9164)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (87, 0x2f1a977b02bf1ea273b7a8e48cb32b7f7a49719e732e50c2062de45ae25d4992cac0eaf0b60b302d82d873581a83081995d49b5d7526d57883b11e159616fe0b75de84197721629db11ca7358275d966430b60b54d159be5d49b51d65a9e7560fb9ba81cf6e4fbd1b93ef25d49929b93a1e0c20631b23fa40c2066975264c5d49935d23c21748f07dd23c220b60b35b23fa20b60b657143940c20629b23fa0091c7add0026f5d49b617526d95d49b596d024405c11fdcf077172d166dcb459c73503c5cb4dd77210419c702f17104999b125c36c49709ba81a4709c3c43081915d4993dc182ba0c206417526dc6fe0b79bd84e06ea0739b92c516d82a45b40ff76c97ec9b40ff85d49941b40ff56c97ec1b125c46bd97c1ac15da)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (61, 0x223121088c3e422310be88c3bde1e0fa301849c00611d388075922043c9878aa54062d0f8709fc61b0ada8644446166168854b762152dd98358069e45afa84d2420ac0f2c835802e0d5f027f4d6721077bb83ddf620f776183500ce0d3f68834ff560d40087d4ec560a4d59829371e0a4d7f820ae6a055c7f34564660710347d4ec52055c8081571f9dc784c72d167dcb4dd972d376a0202d58043d35ff15947f4d6bdfd35b07edc2ddee8b127de1cb1f8422c7de1c9df7872a7d4ec69f38b2d7c63641ee8b20)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0021
