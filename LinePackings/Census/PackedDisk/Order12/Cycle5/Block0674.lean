module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0674

private def images : List Nat := [
  0x8c4bd18882a4f0104ab38c8932910105533a776ad31001e09204461a0b01055442f35b4ef0026082044619cba5de09204461a0b95aa082044619cb1009633a906cd69956e082044619cb20057332927c52b30817822547b4ab3081572212bb4ab11813732b68a4ab00915019cd2ae71008d7222555b5f1008d6222135d5af3005722a556bd311181165a747a4ab100d722a514bdb57d2e09204461a0b008d722a926be29a59e09204461a0b009162328e5ce2701197122513beab051e09204461a0bbd1e09204461a0b5100fb523269c690101162a7479c690100f5523269c6930817742b26aca91181375ab14acad1101754ab14bced008d622a506d5e9952e082044619cbacae082044619cb04aa082044619cb01857232935c52f3081563a70baca91101742a548bced12015819d69acad01053619d6aad3100891332777a57501055522169b4ef008d3232355a5f7000951220f3b57300013119d14acad22813b322eaa467011571220f3b6b312257019cd2aeb10101563a705a46751013b322eaa4670119511a134aeef008d5232775a62f03e809204461a0b010135322eaa467a3ec09204461a0bbbe809204461a0b201571220f3b6b3bd64082044619cb01156119d14cead008d722a934c5ed00095122513bdab0564082044619cb95e8082044619cbb564082044619cb00094119d14cd6d00897332927c52b0024082044619cb0000082044619cb]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 0, 0, 3, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 1, 1, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 2, 0, 1, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 1, 0, 0, 0, 3, 4, 3, 1, 0] 8 222 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 1, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0xf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (26, 0x584690b0ae9152d382a5a74549968596c60b2d8a165c244c4e285935a0b26b22026cc380530680d7092d28124ca4249950596c80b2e16164d702cb850493280701f00a1d9c0c006018005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (59, 0x5860b86cf308d9db51b3cc43275fc64d8c0d9db71b3cc632761464ec30c9b1b1936385860cc6cf2f0d9db21b3cbe3275cc64d878c9d82193b10326c7864ebb1516b724171a3676e0a07c18c9b1f1b3b403676e46cd9d8f816c2601723676d0905e1119b2c1b3cc04069f464d890f816b1c012632763c64ec98c9b27193b16326c8864d900d9da21b3b74366cf06cedb0c9b1a193afa3275e864ebf0c9b16193628326c5c6ced98c9b11)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (30, 0xeccb90d9e57193ab836796064eb08c9d623831b8367954dc9590c9d5e193ac86a491ca8b760f816a1b3cac466cacc89580f8168193ad03275a464eb28c9d59193ab0327568585850a9676152cee6001e024b37978005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (55, 0xc676018cec0b19b19633b0ec66c758ceba319d75633620c676118cec6319b23633af0ae76395cec6ab9b245a1d78aa34fd84cc1af9da1132d6cb865ad5cd942d1ada5902dab205115cebcab9b13551aaaaa33d1546ad2980bc5101348a5a5d14b4c22969a452d329c2a351499622932b452d369a494914b4aa296964a248c9248f11cb638996eb4726b68a4cbd1499721811a4301b0804818f83159e133c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (61, 0x98ae81311a0262c21fcec1bf9d897f3b14fe6c85fceca3f9d957f3652fe7659fcd953f9d907f3b22fe6c95fcec93f9b267f3aeefe75edfcebe3f9b157d2d22fa5a49f4b49bd1245792d3cf25a7de49983c96a0792662ee4cddd0cc3b19d5d633ab6c675818ceb1b91243633aacc67555c45e0319d5f633accc6755d5ceb39509c86e015eda2799640b4a29672452ce88a59cd14b3aa29670452ce20e01ddac2f91e076c69240ece1990c007cb205f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0x10c4d860c9a04307978500230a00420c3b8408004)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x224b42c48ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x4585bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0674
