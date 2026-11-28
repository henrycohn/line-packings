module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0185

private def images : List Nat := [
  0x12213200ce6514022a481198ea428a201f28b1233cd8403e915a4679b0807d62b48ce40090e331548cd02011c684aad5d2291ba6c51006a308054a2e48cf28a46ea3144019d0ab6481180452040219d0955ab7526d82046011526100fac56919e4022902331d48188014d8aa3e29310028b152a3d227180b851934940e309949c1654d448810067324a11006a29934c5ea1224401a0ea324022902331d58554403e5162467928807d62c48ce08a46e931440180233944441b59014403e51624677a8808d26c48cf25100fa458919e42440803399454848810065ba8c1224f01151a30c022a461220ea305092c06726ac20046728886c2b2011523090d851c06100f9456919c440190a64e917ce291ba8c510063080474114935623008883a755b5402310233a15900045204663a70110068215493da01198a221d0ac84401a4a652297a984046937246711804821d49ada230093732914acc2012ae44a0d588067490462a359baab8b0c20113474d71618402266ea3170300482a8489100683aac00910200ce6494092891abda71a602448c0229947190203654545e5310028aa926bd3533a220118a9200e30a349b565481861469372ca9]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7400 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 1, 4, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7401 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 1, 4, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (21, 0xb3930086f8c2cd2546869f0d0d471a1a8a10df0459a93084b5e0e51da10e5b421a64800b1200162a002c4410652820ca804194c002be000580800b00)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7402 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7403 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7404 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7405 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 5, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (63, 0x108417a01aadc01837406d7080dac581a9eb0353e606a78ac735181aadb0355d606ab8fc563181acab03592606b28c0d64de0591b035ac743b46c0d6adc8653b0359d6c1a88d00931930e432427f606a50c0d49581a93b035265c608a818599030ba2d5e01568532ac72114803c260fc14a161868a32112c8b2061943eb22c743f04e85ce9a28c930359c5c8050b900a9720102e402254801ca90041520092a400c48902c9120792240d24481848903880ec28e0098)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7406 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (89, 0x42105cb01d6f00d576986ba40183956c360ad099200bfbd65e01806a4cad8a515a1cc42105640843b5073761082dc0355c40843cac70d200c1c20426e4084c881095158e2f2042994084fe8109b102131a04253a839854c4591030dba061b05684dd4c380958e394017f8802fecad85d15b0b32061c8806a4f00d495030daa061af56874d4c45a958e9ac210578420aa80633900c62b01810603022c0603d80c1bb01839603071184dea206b9440d74a01a768070ce206fe201c34602ff2c05fd980bfc3017f79c1a728071ca20701201c5e9802312c34ed00e4248007840313080621e309bcb017dc602fb2c05f6d80bed3c0aff4038e11037e500e2e8e006b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7407 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7408 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (16, 0x806b3a34351200bfce30d39c2608b00d4a21082c0d0d3304194f6834eef9464000b0cbe5193746b3ad069a260b9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7409 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7410 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 6, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (13, 0x6416d89c12eb3833fa7067fce0d019c1b0338360a706c24e0d9e9c1b41382592706cee425da)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7411 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (73, 0x7d0e9ffc1c51f433d6704b8ce0cf49c1a053833d7e86c64e0d0c9c1b19383686704abfd0f339c1a17f8349be87557e0e2afa1a05f43687e87bd7816e2f02dc7e05b87b0b6ff616deec2dbbc05ef770bd66c17adf41a4fc05ff3d06b54e095b9c12b5c05eef70bd16e17a3dc2f43b05e9760bd36e17a4d82f49b05e9fd06927a0d25f41a47383446706884e0d0ff41b2f38363e706c74e0da5f04bc5e0978fc12f0f625dfec4bbdd8977781ac4ee34f0d869e3d4acf791799f03581dc69cfb8d3a3512cbec34e9d869d5a89663412cc66254e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7412 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 1, 0, 2, 0, 3, 1, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7413 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 2, 0, 3, 1, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7414 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 3, 1, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7415 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7416 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 0, 1, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7417 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 1, 2, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7418 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 1, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7419 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 1, 2, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7420 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7421 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7422 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 2, 0, 0, 1, 2, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7423 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 0, 1, 2, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7424 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 0, 1, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7425 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 1, 2, 0, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7426 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 1, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7427 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 1, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7428 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 2, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7429 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 1, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7430 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 0, 1, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7431 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 2, 0, 3, 1, 1, 0] 6 54 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7432 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 0, 3, 1, 1, 0] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7433 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7434 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 1, 2, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7435 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 0, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7436 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 1, 2, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7437 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 1, 2, 0, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7438 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 1, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g7439 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0185
