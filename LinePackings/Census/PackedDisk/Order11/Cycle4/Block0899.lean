module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0899

private def images : List Nat := [
  0x915828809b8cc012af9204a61a0024eb04094c33a2f0115499c69609157a880940cc122b251010719957808c944e34ac48930803428e5809372046551911224a200cea322245186011d0549429b0803220ead05151006439937c404552671a58c35144009d0448d02004892db57be202329338d2b13944019959a622a2880332714bcd02004892dafa094e3008ca45330448a955e919dac3514400a1243eaf0115289c6964cd4510027410d1218601152abe3370d31a30c022a4f0115489c69619c4009105b6b204446752692ada2430c022a1593ccc4080454e347c0d5920407308a93c04652271a56272880332159a448a30c02424a781e02325138d2b1548033a6d5a62698804551317b4543008c9be295cc0dac0c22290f348801228b6be2a8808ca4ce34b80f0115289c6960a24019945a5f214c803328b4c5e0888cca4d255b8523008aa35f14894e3008c95629]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35960 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (18, 0x7969d963a292095b258fda8a1f81904ada2095ae4cfd2c825630f406d1a845435084458033880a850c1f26142be8186d9011b04)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35961 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (13, 0x292828101508183e482857da70ca0061ba4942e151161f20351b3e4b8a702f60d8587190245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35962 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (44, 0x7c1ba6f028d9d96173939dd6a983658fda58962ab12c536258a8c4b1498962cb60d4a6258b0d505c86a115b12c57561ba4ac3745586e80d1c4436125eac36c5586d9330d9c0a1626c4834458040850b106244722c01f9788f3ad18335a30646c2bc5586a9ab0d55561aa8ac3549586a88b00683e2d847c5b0cd8579190101)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35963 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35964 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (84, 0x8a53b4ac373468e1bab0daf561b5cac36b5986cdb30d9a661b32cc3601986bfab0d895a3012ac353d586a72b0d4d6619facc33f1586841f16d43e2daa7c5b4cf8b649f16c83e2d8eb461a91161e1f25d63e4bae7c9754f92e59f25ca3e4b9314b0bd586e7ab0db0561aa07c5b28e08bd4539fa561b9c34710d68c042d3532943713286e3e405eb480bd59017b11c4ea2389d34713a78e27531c4e96389db4713b48e276b1c4e86389cf8d18ca1a31ab1c4d96389b1c713648e26cd1c4d8a389aa471351822ee9045dce08bb5411768822ed3045dae08bb3c52c3f866a45049b6e0936d4126d1824d9f049b42093694126ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35965 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] 6 3 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (12, 0x5e2aba943dee6852c4d0a69822ecb045d8e08bb2411766824d99049b2a09365c126cd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35966 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35967 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 3, 0, 0, 4, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (23, 0xcc362d986cc330d7e661af7382dbe70556330cfa6619f6cc33cea8b5f5516bd9c1595382e1aa92e0d21a719c15ab4428f688574d10aeaa215dccc25c27052bce0a61)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35968 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 3, 0, 0, 4, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35969 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 4, 5, 5, 5, 2, 1] 7 63 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (26, 0x2d87efdb0fd4b61fa76c3f56d87e558134eb02739604e8ab0680560d83ac1b3f6c3f4af8a82db0fc9b02ab3583c9ad87e8d8150eac1d517c564ef8acadd0f4eb613ab6c273ec0aae560f78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35970 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 5, 5, 5, 2, 1] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35971 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 5, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35972 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35973 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35974 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35975 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35976 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35977 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35978 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35979 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 4, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35980 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35981 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 5, 5, 5, 2, 1] 4 8 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (1, 0x600ce9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35982 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35983 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35984 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35985 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35986 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35987 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35988 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] 6 55 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35989 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 5, 5, 5, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35990 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 3, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35991 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 3, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35992 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 4, 5, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35993 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35994 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35995 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 3, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35996 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 0, 4, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35997 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 4, 5, 5, 5, 2, 1] 6 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35998 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 5, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35999 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0899
