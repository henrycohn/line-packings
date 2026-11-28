module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0084

private def images : List Nat := [
  0x30212b0915695ea10152a1917795b095a020510453ced010c243152a3e3601046831d6aad3302844751969a4f1151003288e64e3614a003208c559f4800d6911d558d2c231c03285245236019c460953b468895e88136003396500944619d69a6b0500549119789d2e0388615a08935750088672216aadb210112a1a176956e000d0911d558d2c0490205144644ef00894919978a56e942e24180a232ae2380c54ed489c690388614248a35770088e61a16aa57210148a1a57795b0922e68080e2328a042424180a232ae022468080e2328a922868080e232ca0088ca19d79a5702280e832b748cf32280c75a7548cf15004ca11d799d3044a825180c23af0008c4729969a6340004a9119589d2e8a472bb28f510065101793eac8a4675a4759bad16100698086155c885dab724749b2d1510069a4748b2cf51006b24728b28f5100651014646ee9a46754ae02204c33a905a4749bad1610069101453eec8a4676a0460560475a6b9284403e8665a29b308604dc2442ab7a8440468665a6904af569a0558d2e742e69100812a8c60094546f279c697d00a246cc9a467a480a23eec8a467a480a23ecc8a467434c205e445522f43c4605e448556d7588605602449ab83ae69100812a8ca3d402204c342f2a0d2e9d9903008ab0d2e9d1903008a82c754bad36100602c734ba9161006aac734bad1610068bcf69aa896100205882540d4449ed902b76890579e2a9029769a0558d2e7540c2266ab44e30584454dd4644e99500a23ecc8a467bc80a23e8c8a46758d2eade0c200d2b38c404d8255229ab980240ca1225789df2baa8d4080460095946ea79c697009464eea89c69951402204c33ad092aa24101033acca2a424101033acc546824101233acc102d241a146956e012a68284d43ef2012c672850436b21028891a176956e012aeb88cb836485328241012342ee658c404682549e9a5cc404582549e9758c404d8255229a49402204c33af015de89009155186121b2a00cb85dc493cf68aa89610020118eb08d582e489ac748bac961006b2c728ba896100692a802204c33ad08aa824101233acca29802204e342f2012ae608d782e48ab4735c2c9710061228a9180c23ad002a424101033a8c5328241012342ce0328451852442ce6444404ec67556975580240ca1225764c44055c685d697d1402204c342f2bc9402204c33ab0049402204c33ab095d402204c33ab03426eb080c22a88121b2b80cb855c4740c40558255a69201d3b299548cf148e6cb55ca200d054aa24101033acc48e6caddca200d0201ccb2a7548cf1552424101033acc54a802204c33ad0951402204c33af0,
  0x50980220d095df45d4734d9cc200d0018825411493db740a90900cb759842014cb08d3756080104e332d0aad334d4738d98a200ce301c241152a5e2c1010671195b4e2a228166523348cef201825191285eae81ae89004f5518481a48a004f559840104aa399789d3340a50b80cb75584010ce832b758d330104a9329779d3101142430d075676100d0b1115935eaaac734ddcc200d0aa4738dd8a200ce91a08a004f5598412900330907567640952b80cd855c414240238ca6553790910b80cb7558400940220ce855b201a089004f5518400910900cb7558400910a80cb74d8404a020510453ced30050911d7aad2c011823291095df49c4f54d98e2004a008c462156a45f2122403288e65a340090451994b466e1008891a17ab56e009003288e64e34000c241152a3e2c00046811d59ad2c0100c72a7548cf1100ca41194b466e9a4768d58a200ce0101462a3348cef02c734d5cc200d0000825191493db0100ca91197a452e6101672a7548cf1100c891157a3e2c024738d58a200ce12140248ce855b701142438d2836b6201ccb095599e282280e8599548cf3011c682852436f4858c01388a64d3520194b095389de89590205144644ef14900240cc7557703882440d49357715140220ce85db21018aa1917895f222810931d748cf534a002204c559f4740045559699c69]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 1, 0, 1, 1, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2499e24c5d528c65524c5d322d3af27254526b2471164df104da30f7259256cc424c5da104e3223c5c122d3b422d3ae1a92f42196531a939d022801208c3d208c3c0a3b040a3b050a3aff1f43fd1f43fe1c453b1ee3111dab2208df701c45621c453c024bdd024ad51c453a024b2802499c019318052709022a380227831b4533024bc90192f10526c90527271a93e702287a0096511936bb18bcf4024b470228fc0a3b0317b30f166748024bdc024b27022a3702287916674c15d2ab12090614022e135aa71208b61164ed104db60f725a0e9d2b0e9d300e9d260e9d320098090d95a10098080d95a50c81140b95950a3b010a3b0209422308df720722f50642200549430443f6024ad602499d032b250193170227820227840192f0009652),
      (19, 0x104e351a92e32d27242d272301948d0194282c28762b36ef16674f135ab82a33500249f71164cb29d1f815d1f91666be1359960a3b261666b8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 4, 1, 0, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 1, 0, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x33c6f60192f30227d42e9599324dbe2f8e5d0a3b00313b19313b18313b16313b1a313b170193160227850192ef30870f0227d62f8e9e2e9597)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1, 0, 1, 1, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x47164048151f47163f47163e3515164676ec38cd8e104d7c45f809104d6238cd7c43eb5c38cd8121963a24f5bf38ce10104e054476f2104df838ce0543eb2938ce08219640429b76418c452b36f0408c3a00963b022800009638208c3a0a3b150a3b111f43fc3d4ad41dab263d499b024ad33d4bdb3d4ad33d499a02277f022a363d4bc802287800963e3f36ba18bcf03f36f00228fb3d27813d277e3d27803d2a363d277f3d2a350228773d27d33d27d51209053e022d3d28001208b53ceb5a3b54d03af6d738cd8d104d7a3976dd38cd7a37d4d00e9d0235152b0e9cfd3617c00097c00d952b35152f0d952f0c810b00963c0b95160096390a3b130a3b140942213473b70722f6064221024ad40443fc02499b032b2602278002277e00963f),
      (24, 0x3ceb5b104d813ceb5c3ceb5d3ceb28104e083ceb293ceb2b3ceb2a2c28753d28fb3d28753d28783d2877491b7648151247163a48151047163947163848151347163c47163b481521)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x4d75d0324d8e50f6ec4beb5b2e95124f7587324e104e75bf4beb280227d32e95214d75d3324d8d4c76d74beb5a2e95132e95104a88b5313b12313b14313b13313b15313b110227810227d54a89052e951f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 4, 1, 0, 1, 1, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x5b07325b06b25a067e5a070d5930590527251a94145827f2510996570c085608515608535608525608555608505608545506bb540e9f510909520e3d5392dc5227261a947d51147d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 1, 1, 0, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 0, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 4, 4, 1, 0, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 4, 1, 0, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 4, 4, 1, 0, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 4, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 4, 4, 1, 0, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 1, 0, 1, 1, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (88, 0x8ed9e48edb008d3daa8acc348c77518b55ff816cca8acc3074f67c89f1db8876148763937d1d4b7d1d4e8690d486cee086b245855cd57ff10f84d4fe8171f68173c983736d7ff11082619472d311816f3180dd1a7ff10d72d33d7e52e07e52bf7e52b97d1d4c7d1d4d7d1d4f70f6d45d63ae7ce3b5604de45d68c67b4adf72e7c87929327a64d0794b6c79504a780d2b6759de77710776f729754ddf73bdad675afb6759a472d2f274f66f73bd58675ac072d330714d2a70c9fd6f1098628eb9628ee36e05205c84c06d04916c87326bb6b0636cf76acd3c5fe0fc695d66689138675f26666b296582c4640507636cf6628c39615cf9604e08604e355fe0f05eef1d5d53ae5c83f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb815ebb81665b81627b7464cb6e98fb5e9cab4d4dcb32e19b32e17b32e14b268e8b263cab1c6a8b268ecb263d1b1c6bb90d123b016c1a2649a911b8690cc93b0144890cad7ad39b7af87d0ae6716962dddad39b8acecac96353cab5ad09e0f80aa6c5596353b9f4caea82b14a82b10a82b13aa6e72a8354796353fa98d7ca0ed0aa83545a7840da684d78f026ea684d6a684cc8f02f4a5022aa40202a40203a30167a26e24911ba5a26bd59e2d9ca19b0ba0ef469f1b0892e82c911b9c90ad8990a787962de09e51259d96c09d94459c273b8f024b9b03da9404af9a83d98f02a39a83a1990488980150962de26bb076911bad6bb075636cae911bca97dacf962de1962ddf9500e565825f8f024c9404b293040a92d372911bc1908f6f8f02a4),
      (23, 0xb815c0c1e127bb2804c06725bf53c4bb2dd6601d30bb2803be282fbd95cabd95cfbd9578bd95b4bd95a1bd952bb81664b81626bc64ccbb2807bac5f9b9129fb9157bb91940)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0084
