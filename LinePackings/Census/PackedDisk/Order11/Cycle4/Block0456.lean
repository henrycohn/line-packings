module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0456

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18240 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 5, 3, 0, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (44, 0x532802385381916cd16a050302aa23a76d39532802385381916ccc6a050302aa23a76d2d6a050302aa23a76aef6a050302aa23a76ae298091a312a79c7650398091a312a79c764ee04d2ea44833b1469120552e9c4833b1469709b8c40099042a93f5e532802385381916cd58204e3028a232764698204e3028a23275c2298091a312a79c7650134d82011d45220290513d003495481187cda638c400a9042a52ee1149040195073285b0954680230537191658354d8023855819179c9149460111463a1592c800957312a99c77d82838c81024c22a82fb0032823389382150d7f031c234095921513a18198201254521e31ef6a050302aa23a770f68b0c400a8e42a52876546802305371915a1d532802385381916ffe6a050302aa23a76cd96a050302aa23a76a545328023853819186b16a050302aa23a7700c9b8c40099042a940375328023853819170016a050302aa23a76d7b532802385381916ffb6a050302aa23a76d7804d2ea44833b14690f0552e9c4833b14696d5328023853819170078204e3028a232765e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18241 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 5, 3, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18242 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 3, 0, 6, 3, 1, 0, 1] 7 95 w = true :=
  ⟨unpackHints 4 16 72 [
      (18, 0x754c81020c22a42ee85b81030aa4449a18ff7301030aa44496143f5c04e302a823271d887404c3028822a71404031c234095921513a09b00e30aa4441611937301030aa4449614479b00e30aa44416118f8d00c30a6443960b218b0c400a8e42a5287b5c04e302a823271b2b546802305371915a1e5c04e302a8232718476a050302aa23a76a8c8d0c40098e42a5286d9b8c40099042a940395c04e302a823271b27)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18243 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 6, 3, 1, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18244 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18245 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (4, 0x7809240aac3417317189015929e2434f0d9c552202305371915a7f052623388d82150fa4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18246 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 8, 6, 3, 0, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (43, 0x71a040099242a931c6999c40099042a92cdb71a040099242a932ba71a040099242a931c5532602385581916ddc9901462a2243cf4cae89013a312672c65fb589015929e2434f296d999c40099042a926585466023055719166c55466023055719166b1532602385581916df971a040099242a936e7142640194973285d3c532602385581916de889013a312672c65fb403aa23408d921514c804ea23388d8215127182054929e0230e379482054929e0230e379d82054929e0230e37cf13a840191262a00f5e032623389582150db29090401a8e62a20bdf7009030aaa449a4cad71a040099242a942b4999c40099042a93a4471a040099242a9321671a040099242a9321c71a040099242a942b771a040099242a9321771a040099242a9321971a040099242a942b37009030aaa449a42367009030aaa449a427e999c40099042a92d12552202305371915aa4552202305371915a9a5326023855819172c171a040099242a9331a819c81024c22a843d77009030aaa449a437403aa23408d921515d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18247 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 8, 6, 3, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18248 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 8, 6, 3, 0, 6, 3, 1, 0, 1] 5 23 w = true :=
  ⟨unpackHints 4 16 72 [
      (18, 0x999c40099042a92ab6999c40099042a92cdf999c40099042a93a3d71a040099242a931c7999c40099042a92cdc71a040099242a932bb8090401a4e62a80b6a8090401a4e62a80bc06008e30a8a4426296c999c40099042a92d1171a040099242a9321a71a040099242a942b5909040195073283a3d6008e30a8a442639a95008811a4c742b1aee909040195073281b6111814732044cd720d4a808811a0a63a70b6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18249 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 6, 3, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18250 : ∃ w, groupOk (mkPar 11 4) tab11 300 [9, 6, 3, 0, 6, 3, 1, 0, 1] 9 511 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x51015941e2434f2143342a40098f42a52e4b51015941e2434f277433a840099042a52a0a1224e3020a232b23af51015941e2434f1fc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18251 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 6, 3, 1, 0, 1] 10 254 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x13a840191262a00b76)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18252 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 3, 1, 0, 1] 7 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18253 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 1, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18254 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18255 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18256 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18257 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 6, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18258 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 3, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18259 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 3, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18260 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 3, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18261 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 6, 3, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18262 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 6, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18263 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 4, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18264 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 4, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18265 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 4, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18266 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 6, 3, 1, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18267 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18268 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18269 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 4, 6, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18270 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 6, 3, 1, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18271 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 1, 4, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18272 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 4, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18273 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 4, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18274 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 4, 6, 3, 1, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18275 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 4, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18276 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 6, 3, 1, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18277 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 6, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18278 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 5, 6, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18279 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 5, 6, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0456
