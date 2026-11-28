module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1410

private def images : List Nat := [
  0x2c69acda401a0f009100188bacd8f30050239955a677100c8229977c6936100e55a8919e3210088341d76aeb30100c5524919df000046239955a67110090339955a677122502014cadde7101122298f3c6d5008ce512934c6ed20196129113be55038c2612d48a66b0388281ad26aea914248301ccb55651490a3020eadda5859c091aa869563101543220f2b6f341a540088f8d98b848c0b3aac48d6580a560188b4d58f0088e41a555b6f101a120088d7d1492280eb328919e3290a900188b4dd8f50054231d13a67710112341cd2aeb6000d02398b1a67400894331d14ae77010ce129159c6cd4d4735dda401a0f9dc714d564019cd010cc129138be9704ce98d1e40094dacce98d9e40094d12900a32ee99e25011c262ad489e69201ca30a12bb6a92018a309d0bd669019c440a12bb6ab0090a3020e9d5a500184309d0aae692014e11915bb6519d4714dd64019cd001422018e9a627100c442a548beed00888341d76aeb300886442555b6ef01882a3af06ae690104e5329349e372018271ad0aae6950988202127dea750ac8201d06d6672018e40a925de270104c33a134aeb710106512548beed2018650a92bbe290100a7327138d350008271a906ae693009050ad46be69100ca712d48a66d008c4822d27b6ab0090471ad48ae6d000c2612927a62b12140a4af0695e771010532c919e740184483ad34aead008c442a548beed01882742d26aea920154309d06de69040c093aac48d650008a30a127b6a92300e55a8919e322300a75a7138d350100e5328919e322018e119155de513004443a169aead0184c412127deab0100a309d06d6690288c40a50adde711808229977c6930184c412548beeb11810221576be933004e44255595b750082652d279e29008c4732d48a66b100ca822b7795b35101630a127b6a90008262a9279e29100c8742b7695730104642a548beed00004309d06ae690188263ad0aae69301c2612d48a66b00886522169b6af0104c42a5789df50104a33a169a6ad2014c40a50adde70104a331d78a67501142a32ee9a6273008e50a92bb6293004e512969a62d01182a2af279e29008c4722d0ab66b1008861a969ae2f0008261a8e9ae290114263ad0aa66712980a22f2796270184443a169aead2018a30a127dea9019c440a548b6eb20142a32ee9a62720182a2af279e29008c4a32f27a62b0104a71ad48a66d0000040a0e595a70115411913bb60f0119650a9279e293008c12155bbe51b2880651c71a670a2880b49871a62e20048331d19aeb740804339935c697200ce12911bb65551002650d14cdd692040850cd2add61008a339959a637,
  0x2014c11913ade0f2280ca5a4919df071ad00088dac94940a500188bad98f12a882018eb4e27122502014ca5de79ac69ad9a401a0f100d0221576be931008a322177b6b39a471ad964019cd819d20088dbd14941a120088fbd18b809160188bacd8f9a471bd564019cd019d00088dac94902471acd64019cd]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x5927703460109c9c908c5e300127507be980697880697890012650697a40697a50697a306977306977205949c04120203460002990e011915001256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xa8b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xbf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xd85bd0c96850c8ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x2245f21d9daf1d9dbc1f198d21c5f52091ff1f19991ec0281d8d5d1c998c1c99981b198c1ac6051945f518998d1711ff161200150552144028110d5d13f243111daf12c5f2111dbc1046050f19980e9999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x32926831061b3000902acbe72f8d3e2bbc012acb302ed38e2d0a8f2c8df92bbc032acb4e29891228538d274f452682352683ad250de52416871d8d50240ac5230001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (64, 0x49b9a34e45eb1d9c851d9ca84712093a53e11d9d9e1d9da44d64ef21c5f64712394c46bd364d784b62934a5fe649914a1d8d081d8d58364d8748e4ee4775bd46c72746c72b3884061b196343e98042e91518998941134b4093074583c73f836144036b1b196f43d3ea42e40218998f4118e14092383f85593ec0253ec02e110d5e3d5d6213f2451132ad3ccaf23b6403111db01132c3111dbd104728104606364db73a4b4c3917a3388407370336364dc435cd9335cdc33403ca33cdc7114f2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0xf196c0e99970f19750e999b513be950199d4f999e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x3a53e01d9b391d9b3e4d644221c5f447124e4c46be615cfe1d8c59606fd25f36995e4e1246c6fe1b196e43d3e342e40118998e4118e04092375d84ff3ec02c580b10580b205cecf2593d315b720b5ac02b5930e65816f33b64ac58170c5745db56841155008154ce36533a300f19740e999a48ccc752002f520026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x760c5d75d0016bd456744fef674e0374539e7375f765e9ee72cfc87154e265d4f06fdbf0708fe86d54316fc3c26bdeb16d54c065d4bf6e55d665d4ed6d54ee6a30406cecb36a30426bd3d46a2a1069d43b688267674e2f663a3265d4d3640f526304de628785)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0x8e16558e15fb8d9f888e16618e16198f966e8e15e88d9f858c2e7d862e6f8b50af8a0bc77cc953862e738967787ccfb6888c14888a757ccab0862e71862e748753f8862e7285a64b82334585aacb85aaca85aacc84e8718328628233478181f48181f581818a8002af8002527f04c97e02557d69237b1c7d7ca7117b1ca27a27f37900fb78049e770b0c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1410
