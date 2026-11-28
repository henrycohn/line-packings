module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0336

private def images : List Nat := [
  0x4718535220d0120814d8672d027181351191589c604d04645c261813411518826c224ce58da68cdcb0112313c0682a69231a28c94f0112771a3262c0448cce100888b1522394c90228119028494f0118769a7072c0448c50019ca9a48c2454c901e8119e2921510118704d844b8e35c2608b089129e78824a23c4869e662004c8214f338402226c545a640812711517026c2244a89da281813511c971880132485460271813511891200682a4e23186200528214f01942412326380e11a046c90a0384682992415065081271191819020498453c0261151449e7019020418453d52011828b8c873510918aa101027181051193581c614c8883580718532220b8818614c8872d4c011c29c0c841942041c4649a64081071152689c6045444cc4c300889add061880149c8541c62004c8215289880131c854811119849b90a435d0988ab3010d74e222acc01208032a0e64806509048498e128c02224c7414f442622b4c071902041845484e200c89315003046712704294261011419d3140803316e4cc4e200ca9b13164c04709703204a3008e8a593130c02426972d827101341a0b140803292e64951011829b8c874c0461a2a12013119c46c10a3304023a4a440ce2004c821521208032a0e64c4a300889b1d0138803222c548483008e92991128c02424c725c66101340951]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13440 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13441 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 4, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (16, 0x156b1459b8d163f2055abe12a800442470e274c349d30a68f4069ff0968f4182bb050aec0db8d033f2006a00)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13442 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (4, 0x18ab50746641b9b2862af8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13443 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (7, 0x8a6ca20199062ad518abdc7eaf81fab547ead4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13444 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13445 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 6, 5, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (2, 0x246b1491abe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13446 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 6, 5, 2, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13447 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13448 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 6, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13449 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 7, 4, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (33, 0xf4d80362270d889d3421e455e2c498a5cb2959469ca4f4d7f444b6cd88a3437c350df0e0e1fd855e3541a3b0fc7da3d4a00ec7fc110abca88c6390350d8898362264d08763269d855e39318364bda122ca560a88a92808b89c193)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13450 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 7, 4, 0, 6, 5, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (24, 0x3d2f64f4bf53d2f98f508a3d2f90d87f6361fdcd07d855692d4593453a3b1459303d2f94f5089444d29383d04c05c13016d4c05bd280bb4a02e8ec9d33b2748ec9d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13451 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 7, 4, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (28, 0x156b1859b8c163f1da5b6a696dbc55abf12a81844246652fd0389cb668fbd94bef0a6a844aa0463975825a395ca99168c44060ae1845bb050a880db8b033f197d6db5ca7c568c4559787d5b1d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13452 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 7, 4, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (59, 0x388a25c9d7194bad12a7e97275988a595727616b4841c13b41d63b572752704ec44ab965c9d34388a38695ad94bae156a4d2635f847c3a0e7396b4845c13b56d86edb61d16d873201f416d8719b61c96d8709f9f396d86d9f21b9156ac84a9f97b5fe8387fa79690de5a441d1939dc1707705b9dc16f654089c143b65408dc143c7542edca98a6f77d5b613c5c9e2dc13b970510c7eb576f77cdb61375c9dedad20e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13453 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 7, 4, 0, 6, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (30, 0x229b24806626d8735b61c1696dca4aa5a7968824aa596f77d1b61396f781da5c370e227455df2919ca63a56b4988e1727390e1fde3192f8c64c1948446b4a5c442be0e26d62d7398b5cde2d7382808bc9c184)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13454 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 7, 4, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13455 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 7, 4, 0, 6, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (23, 0xf4bda3d2fcdca9889964a11134c1fad1e6591c3d4220f4be3036e2665a182a26e47eb469969365c4389509a25c43f9710d25427a971470f4bf42a26f2540de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13456 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 4, 0, 6, 5, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13457 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13458 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 4, 0, 6, 5, 2, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (6, 0xd29c834a8e0a14ae70a8e0d29ce6ca72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13459 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 6, 5, 2, 0, 1] 9 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13460 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 5, 2, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13461 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13462 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13463 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 6, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13464 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 3, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13465 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 3, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13466 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 1, 3, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13467 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 0, 1, 3, 6, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13468 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 3, 6, 5, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13469 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 3, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13470 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 3, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13471 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 1, 3, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13472 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 1, 3, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13473 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 3, 6, 5, 2, 0, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13474 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 6, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13475 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13476 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13477 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13478 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13479 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0336
