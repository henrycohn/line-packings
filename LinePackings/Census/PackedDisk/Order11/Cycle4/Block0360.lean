module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0360

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14400 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 2, 0, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨unpackHints 4 16 72 [
      (13, 0x711359c00b69856d3d5458020a8e322583387540c24d2a89c7797e9d40c2452a79c7669b9d40c2452a79c765fd9d40c2452a79c7654000aaa910d14b1d2227a45802094e3225832fa45802094e3225832ea45802094e32258330231349b80b8185830c64dc02095032298bba011d0a18536a1585a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14401 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 2, 0, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14402 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 2, 0, 4, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨unpackHints 4 16 72 [
      (13, 0x34008149aaa3ca6c0ca45802094e3225840da45802094e3225840964dc02095032298c6864dc02095032298c66008d3838955a587f7b245349b00b718554fa0285033892ab12577e0309071855921582a2acd80219ca122059697558021a0a122471b57558021a0a122471b4008d4730938a542327)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14403 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 4, 1, 0, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14404 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14405 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 8, 5, 2, 0, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (23, 0x11813855ae4acb6b808b2802094e322584041181474d6c8a4b1861ab260219ca1220596e69a0202244551e6c75ab260219ca1220596d69a0202244551e6c6f732a021a0a122471b7a3260219ca1220594a819c202244551a641c71982042a4449611a8732a021a0a12245b12819c2022a4549a5fc371982042a4449611a7100903490eaadb4118732a021a0a12246599819c202244551a6098308145490c8bca7f49030934c6833bd481c89998203aa444160bdf8090603aa464d7287b11813855ae4acb514c1181474da98acb480e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14406 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 5, 2, 0, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14407 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 4, 1, 0, 1, 0, 1] 10 767 w = true :=
  ⟨unpackHints 4 16 72 [
      (12, 0x610159452a79c781db646602094e322984e3610159452a79c7833f65660219ca1220597634244031c2555363ad7009034aa243565f3c732a021a0a12245b1365260219ca1220594f65260219ca1220594e732a021a0a122471bb71a04032a254d3603a8090402aa6649e286d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14408 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 1, 0, 1, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14409 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14410 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 3, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14411 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 4, 1, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14412 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14413 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14414 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14415 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14416 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14417 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14418 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14419 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 4, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14420 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 4, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14421 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 4, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14422 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14423 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14424 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14425 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14426 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14427 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14428 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14429 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14430 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14431 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14432 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14433 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14434 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 4, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14435 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 1, 4, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14436 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 4, 4, 1, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14437 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 0, 1, 4, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14438 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 1, 4, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14439 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 1, 4, 4, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0360
