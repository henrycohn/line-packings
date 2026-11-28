module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0858

private def images : List Nat := [
  0x4c4861804741547090c3009092a8282186012af54aaf8808c98d2b322026ce8e200cba39834c640228e8909b58388032e2f9808ca8d2b34553011941a5c68be6022a834b0ce34080121b59294c9808ea0d303404a718049518912aa6011919a5c2654c023a334ac48730803566b8d1f1011931a56633a0a20055921af8cc0465469598cd9804aabe2920233119d52ada803e20232634acc684880121afa2a066204024e8a7ae0e1a6740118733282011517c91150a8c202483384a9980464535719b4009127c5448a85571012419a264cc023a29aac1179152a8ced44951011941a5c602a20232434b8cf8cc045506961aaf8808a90d2c301f1011521a58612204019cb9d19250a8c202083380c988cea157040233119942adc8122060114fac986731020123454a6e60d31a008a399d0200486d64a13a840198b9c52a8cc0465069718cc72880156089090e510069d19114114718125118033880121b382a4f8808aa0d2c33804ac0c29290d8809571852521a083c04548696184ea10066263250251119942adc840a0c300957aa4402a06122af6cd02730c02560a9100a71848ac1b374d834c680228f19b0cbab869201c2430c02560a909d2019944c5440114e408d583240121860126e542916197370d2404e2c32eae1a4808809461852521c39312fac40659454800cc925ea20004930c28290ea45834be40228f19b0697d00451e4d51df5880891ca0a3b6af01123941e022a834b0c06128e30a4a4404e430c02560a90224a30c29290e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34320 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 1, 3, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34321 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 1, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34322 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 3, 0, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34323 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 3, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34324 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 3, 0, 1, 3, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34325 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 1, 3, 0, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34326 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 1, 3, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34327 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 1, 3, 0, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34328 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 3, 0, 5, 5, 2, 1] 7 78 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34329 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 5, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34330 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34331 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34332 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 4, 0, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (4, 0x30f62030f60030f61000b8e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34333 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34334 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (5, 0x40d7e070a3d040d7b040d8b040d98)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34335 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 4, 0, 5, 5, 2, 1] 4 9 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (10, 0xf16940f16930d16bb070a2a0a20bb0a20ba0a20b8081f87081f88081f86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34336 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 0, 5, 5, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (20, 0x2f0c202c12ac2b08dc280c72271efa242500230c311408e4200c0e081f821f0a1e1d000a1a24fe1824ff040e74160a311408e310002f1208c7100031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34337 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 4, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34338 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 0, 0, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34339 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34340 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34341 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 4, 0, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34342 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (12, 0x360cc6360cc5360cd13812af3812b0360c7d360c7b360c7e360c7c350001320c24310a1b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34343 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 0, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34344 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 4, 0, 5, 5, 2, 1] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (5, 0x40d8c3b0d26040da1040f33040f7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34345 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34346 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 0, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (82, 0x7533b64561ae6c5a1c6c5a227231356c5a1b45426145425e45425171516a3b0de43b0de53b0dcb451c6d451c67451c594561c445427b45585b4538be6c5a2a6c5a2c6c5a2b6c5a296e3e616c5a286c5a276b405a6925074558596668cb6548d4620d383b0dbc3b0dbb5d13b35b0da65d13b94b17e14b17e24518974518ab4518914518846117986117976117915f01163b0d663b0d653b0d693b0d683b0d675d13755d13765d13775900705b09663b096e3b096d59001b492f31492b285659f254598c545990320f3f320c2f530d30510b04510a3f4f0c874c2bc14b351049261d46204745369245368a4328b5400b293f1a8a3d0234)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34347 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 4, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (44, 0x4542313b0dcc451c424b18264b354d895bf88b5166895bf76c64f045421587446c6669c44538bc854905722c6b4518d44518bf5d135e4536bc4536ab4b185b4b359a4b359b8116e48116e78116e88116e68116e543205d431f9082254c8125e58125e47d17837d17847d17827f20cb7d26ee7d26ed7b56e4620d42770109790caa77024f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34348 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34349 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 0, 4, 0, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (59, 0x9717ad6117ac4b17bd4b17fc3b0d273b0d6a492f339734f16134f04b35894c2b3d9b16dd9b16de9b16df8116e18116e38116e29b25dd9b25de9b25df8125e18125e38125e25b0d8e5b0d8f3b0d975b0da59717a79717a46117a49717a69717a56117a16117a36117a24b17bb5b0d0f5b0d105b0d113b0d233b0d253b0d245b095a5b095b99254e8d25989525989734ea9734e99525976134e86134e74b358193175a9326789117b58f0fe98f09c78d2627)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34350 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 0, 5, 5, 2, 1] 6 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (5, 0x9d12e0030f5f000b6f000b86000b8f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34351 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34352 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 0, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (10, 0x9f15a99f15a8a10f769f15b6160b79160b89160b7a160a7e000b91000b82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34353 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34354 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34355 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34356 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 2, 0, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34357 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 2, 0, 4, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34358 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34359 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 0, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0858
