module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1863

private def images : List Nat := [
  0x40804a1a4a7d9b023133055d6508d00119132857ab9121008a430d2ac1d622ad104d94408ce20048519948da6e23133059d4508d0011d3328576c114019d5220578b152bb6069aea023923bd5c68ae602312322a3705192408ce92880abee2441a722a3704d94408ceb30809a6267556375a753100d8204a65a29a00877c94275a69600878d142b3880aa66683563011d6328556c112ab50293ee022a2792880bc682435e792880ac6e2435e7019d6220538b1542323305955718480119632853ab910b4102936a0229e700910238d79299400910238d6929943100255588b3e3332040a5e44545ed3100254d88a59f13204095e04551eda80ce220568b152a008c328569b910891960515371848138c09de04626ab3100254d88a3ed1320409560453eed138c0b2e0465269130c0b4dc4552298808c32856ab91280048238d2a2996859c69aea023123110066514eb4d319b229b00877d1426a25415e0a200ceaba69600878d94262880a46c2449e780048238d4b29934919604dd4508d06008e32855bc11295a8a61e22011c973080b2662552278915604d94408ce44942a3ee02322784902a36e0229e7110066594eaa67149193055d6508d034a0ba004d7d9047008c140d6a29126a28f15e4a200d09915105994408ce0184893a0d2aef561153055d6408d06de069aea0239239915105596408ce6da069aea02392330048259d48a99330048241d69a995b115104d94408cead9c68ae6023123a22cf1364a200d001848811d25deac30048241d4b299330048259d2a2991008ce43096ac152]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 7, 5, 1, 0, 0, 3, 0, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x3730026e60109323f19e81943925e8724c0b0e5b2024722c396a8091ccfa3279d544634c58a67a084e52dc9ca5ba34c56267a058a0a811415033d325a755114b0d1599e81d2c3454729700dcc019b980524c7e6698c4ccf40c17e4d82ac6605064acab19894192c2c39725872dcc33e897e4db2c3970506470ab1b294191d266c424cd8b8932a809e7e613a656274cb04e99c89d33a0b8b2417164c8c8bc8e1b891f6a804192705f3f387bee81f6a7a2f9fa070dd089e7e50f8574228bdc50eee0c3eeb13a65c2f4cd045d6f0c34d0143bba30fb884e99d8bd33e0f7dd230fb486a16b0c3ed517a67e2877cc4e99b88c1de0f85760a90d030df004b7af0b8b1217162815dc904b7ae06794c0b07d40cfbb808d8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 7, 5, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 5, 1, 0, 0, 3, 0, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (35, 0xad1af0931e3a3c5f0452b488a569d7dbdaafb7c45c37f0b86fe4b0e94161cff478bdc8a577d14af0961cba5b533eb058c960b19ab468253965eab16c14e5a428c830452b6e8a56e53d426a7a85d4c275c984ec12c74ea488f32c3a4e5873f91e2f6a295e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 5, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 8, 7, 5, 1, 0, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (81, 0x44505a8ccaaf174f7e224c2c44fcd87a66b0f4cda1e9a043d341858b210b163e162c8b091b076a0b8e94b89d2971bc460c74a7f4e94e55d29cb3a537c74a6fae0917dc123036bba46d774adaeea1b5dd4ba537a678b3ac847d9908fbbb505b823082f9153e08c1d3e46097e30eaf916d1f8c403e459d812381024706048f64091ed8123f10247e5f8dbbbe459b64241ec84841ee37d34cf4d699e82e74e49aa691bc463d76a85ad52d05a67a734cf3074d144d33d09ce9cb3821096d4208da8415bd23437a46a6d48a8da9155b522e36a45d6a8e60d33d0d9e2da3211bd64237cc846fd8c8da3091b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 8, 7, 5, 1, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 7, 5, 1, 0, 0, 3, 0, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x4450598ccaad174f7a224c2444fcc96cab517a5565b2ae45d3e26123e31117de5b2c44ac5f7888d732d9586562f63091b192244320749a40e7ec79d26)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 7, 5, 1, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 1, 0, 0, 3, 0, 4, 1] 8 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0xf916720490acc39b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 1, 0, 0, 3, 0, 4, 1] 9 78 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 3, 0, 4, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 3, 0, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 1, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 3, 0, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 3, 0, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 3, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 1, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 0, 3, 0, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 1, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 1, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 1, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 0, 3, 0, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 3, 0, 4, 1] 7 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1863
