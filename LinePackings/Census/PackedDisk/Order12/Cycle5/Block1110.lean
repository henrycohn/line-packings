module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1110

private def images : List Nat := [
  0x3c68fb49a01216558dd54c2e401a4d1c6a99dd60339a525e8a8b0099b8c2a022a23ee919db279e57a41a0121653bed1a4d202316355a547a0456c0c071880132778a9351be9794520331657020615ead2ad339028a25e033bda803204748cbbd102658047095581912a8e095bac60119379e978c9a01216579ed19d1a012165b9e8f8c9a012165a9e577c1a012165b022c24ea71a56ea9d899bae20120b7026c256e71a57053acc9a0458d0c071880132b19a9371208032ad38b1f4120c0242575b9b42028a959834c5c610248a40c55ddcc58ed56cd2023a27638048095791914012ce640cbac9027580461a1450912650047095681912532968a0457c8c070206156655dd2c012cc9b8cbac102011ccac0cbbc90291840222917a9b700a0693889ad98a48eab6da6023a2798ea95da20231e75300470a97819120300470955819128184024aef6a1753010254a056d2ee10206749056de8a8380461a5650914408c024a8b6c1f610144651077da5001a12a38834dd8a922966c0455b8c0918402520f6a17702a547a0456c0c058ea99dda0341e5012d0748cb6d102012ceac0cb6c9020418472853bd1065018475a833c648a3004709578191222ad48b0099b8c27540461a165091258ed34d5a0341e5202cc751433c6488188013ab34b17789ed34d1e0129a5252ca8b0099b8c2a8e6b4dda0341e501ad0938834d58a922d56c0455b8c0922d46c0455b8c003046712978215205c4661254721505500460a5671910a8e698dd60339a542ad47c8456c0c033840242b76a173b8e557c5203316503846811979215492ad47a0456c0c088e977cd203316548ed38d560339a51208032a938b1f7a2a577a0456c0c048eb38dd60339a5120c0242555b9b700e698d560339a5202cc9b8cbac102201ccac0cbbc902201969b8cbac102001c4640cbac902acdc91b2c601151010c2441cbbcaac030048094f9191400890b31479ba881020891895b398a010468298f9229610110a9893b398a10212b9889ab98a12806932c9811d401142431c79dab02020ea984dbc90a201d69984dac10a102468208fbd14c00948a10d3b31d00128a8b0099b8c21010692891bd18e02a8c8a0457c8c0008ce99117a315000910a90d79298ea22ca7c8456c0c0612ca9b809ac0c2512d48b0099b8c2b128a8b0099b8c2019d699051a3148019d0a9053b314800954b90c99b1d01200682a93711960384691191a2156a2acc8a0457c8c062ace9a0458d0c0010c24398bac27600206938834d58a0088eb29078b292b2a8c8a0457c8c0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 1, 1, 0, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 1, 0, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (73, 0xc9c7c19394274680064e448c9cab3963cc733a4cd89138c9d9c193b5a32768c64edd8c9d9a193adc32767c64ed29a1d6a193b603276f4cb9c316e91731d99e5fc824b72018db9a21b734038ea10adba98db9a41b7342253318a5e9f13814325bf3e15bbe48829690130c1f267c32355c646808d91491b22863845f4646ae0c8d3c1c22bc323550646770d9148191ab232342c6c8a58d9146191aa4323578646a30b8c4512a2522925244acca88bc110eb3ca1a45242af93855f280abe40017e4c23148005f94069afc0811440a017005f90)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (11, 0x93a6052e300a4d3eb478c0c1a45291420386914b43ef6c81758cfc2a89e7245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 4 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x6c494080c6f8f9251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (62, 0x1f29623bf0fe7a1e99196b7a2f09044d3db86e6bf08f58e0f3e7c1e7ce626da8c4dd09598703137568135e9026be1fb1f93beddc5663c2efac85f33b53beddd7a5ac4efac89e76e93beb207538d4ea71a1cb3ab32297c70be2ce152ddb860bb60d4b6c1a94dc3061b06a6370c196c1a9cd83535ac39bb4859d678b1cb01d69925a831517d62a250c091a97839d2e8ee85a9f9ab53f315a7482b4d3158158ead32e94a803aa28a752a00ca13d393d8992603ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (45, 0x4ece83b18bff5f4f920f3e5d66d01aab91b4ec1429d827d4eecca76d454b4ccd74772d184c881366d026cf589b88409b34813615026cea04d9fd02af49ed9993ac4b66b7a24cecc38118b10231560462d4b293494b9fad8317db062f490d5f6c18c0d83189b0630b587339071d2c545d58a895b151215a9f70ba3b996a7dbc703d8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (16, 0xb7cf777bce26ee9eb59485683cfa0c4da6189b8dc09aebb8c7db69bdb6df3e0da6f3579d628ea71a6ca42a38599b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 8 158 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (19, 0x18cce39517755be7d3c5668d86516db85e4370bc96e1794cf163581234a95042b8c7d98071e53d738295043bfa76d7f4e854a7fba94ff6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (37, 0x6cbad1d77d9592d1375e10f701f1bd12d91bf848b773dee6b24acd3b45b7d3cef79c55ef38bc9689fb2877f5da3ac09af3d943b9aed1cf650eeebb474c968a2ea71af550ef3a9bffd33d67a25b15d4ecc6896c6cee741697d7735924669da0cac51f697d0ad2fbde4b450)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (18, 0x3ab257f564b0e742bbd14093a2812f3a15ee26867c4d0d3a281e713eace8a07bce857f9039e711e5fe23cc4ea6cb388f30711e63)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x7691e4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (11, 0x1e9452ba2813771c35ee3869d140fbca712f71b29ee3b2be26b6bb8d94771d94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x7b98d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1110
