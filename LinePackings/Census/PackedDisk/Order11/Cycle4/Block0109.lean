module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0109

private def images : List Nat := [
  0x23488c522157be911cd2c598040105051988951cea4e0230104532548b8460208a601d3808c04114c100c49220daadd49c5c230104530138b8460208a63ab3808c04114c008c492a8d7a631acdc2301045328e9c0460208a65233708c04114c9bab011808229800104e4426d3aa558b0061110e5808c14112abceaa4d6e01844441a02285044aad3bd70ab806111126aeb3700c22220d100869baa95b60201892442ad5b9749b806111106d66b700c22220d01142819d59a593a45803088872dd49b006111105d570700c22224d8557211808231d59ae023010463ab05c8460208c7000b700c22220d001cc01844441629200e342ab2b40b9b806111106d573700c22220d9d57011808231d05d5c0308889368e9b006111105d5d3600c22220b7566c01844441749c5803088872c0e9b006111105c2b3588c04118ea4e2b11808231c084d6230104638403128893dab8026b700c22220d308105baa54cd9584d623010463a70aac460208c7560b700c22224dac96d1180823a10aadc030888936755b806111106820b700c22224d74eac01844441609b9803088882e919b0061110e58000600c2221cbab0809be2b48cf4510137c58919e8c2026f8ad233d18404d51724672004851991a4dc0122047194ca4c8aa4811608ce4a040240ce955ab]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4360 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 4, 1, 0, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4361 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 7, 4, 1, 0, 2, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (82, 0xa17480a174c0a174d0a17490a174a0a174b0a17550a17560a17520a17530a17540a17570a17580a17590a17510a174e0a17500a174f0c09d30c09d40c09d00c09d10c09d20c09d60c09d70c09d80c0fce0c0fcf0c0fcb0c0fcc0c0fcd0c0fd60c0fd70c0fd80c0fd90c0fd00c0fdb0c0fe60c0fe50c0fef0c09c40c09c50c09c10c09c20c09c30c09c90c09ca0c09cb0817b20817b30c0fda0c0fe30c0fe40c0fe00c0fe10c0fe20a265a0a265e0a265f0a265b0a265c0a265d0a266f0a26730a26740a26700a26710a26720a26750a26760a26770a26690a26660a26680a2667052827083583073163052831022a3300257d00257e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4362 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 7, 4, 1, 0, 2, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4363 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 4, 1, 0, 2, 0, 1, 1, 0] 7 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (6, 0xe175a0c09c70817b50c0fe90e2678002627)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4364 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 1, 0, 2, 0, 1, 1, 0] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4365 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 2, 0, 1, 1, 0] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4366 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4367 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4368 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 0, 2, 2, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4369 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 2, 2, 0, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4370 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 2, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4371 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4372 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4373 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4374 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 2, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4375 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 2, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4376 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4377 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 1, 2, 2, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4378 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 1, 2, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4379 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 2, 2, 0, 1, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4380 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 2, 2, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4381 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4382 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4383 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4384 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4385 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4386 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4387 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4388 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4389 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (25, 0x201be0311b932f178f2d016b2a1b801c1be21c1be31c1be428013f1c1be1261b86251b92231b94201bde201bdd1f1f1e1c1bdf18016d1a197e18016c160bee160bed1400471208c510910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4390 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4391 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (88, 0x1c1bfc69185a6619a465101b621c16621c186019de621c106019d81c1c005819b41c1bfa3f1c243f1c282a128e18016e5f1260520c4e380c625409265c0ba95a19cd1c1c011c1bff5819b51c1bfb1c1bfd5612ca280145520c4f520c4c540927520c41520c323c1c053c1c034019e6501be54019fc3c1c1242014e3c1c0d3c1c0b3c1c093c1c203c1c193c1c1d201be64b1e824f1e804d1c2a4b1e814891293a0c4a380c6a32005546911c3c1c073c1c063c1c044019e84019e74019e14019fd3c1c133c1c173c1c15451bfe4019df42014f3c1c113c1c0f3c1c0c3c1c0e3c1c0a4019d93f1c2b3c1c213c1c1a3c1c1e3a0c4d3a0c4b380c6b360c63360c64320056340928320054)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4392 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] 3 1 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (25, 0x65100f8512c0830c818100c87e0bab7912d37912d27d0c9d7912d07912d17d0c9c7b005e7912cd7912cf7912ce7912cc770b65750ce17312c16f12dd710cdd6f12dc520c216d00166a08dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4393 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4394 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (3, 0x8b0ad1891f2287132d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4395 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 3, 2, 0, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4396 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 3, 2, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4397 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 1, 0, 0, 3, 2, 0, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4398 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 3, 2, 0, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4399 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 3, 2, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0109
