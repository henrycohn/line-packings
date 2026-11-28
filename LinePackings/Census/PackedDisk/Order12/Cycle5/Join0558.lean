module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2232
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2233
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2234
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2235
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0557

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a89280 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2232.g89280 ⟨trivial, trivial, trivial, trivial⟩

theorem a89281 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2232.g89281 ⟨trivial, a89280, trivial⟩

theorem a89282 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2232.g89282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89283 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block2232.g89283 ⟨a89282, a89281, trivial, trivial, a89279, trivial, trivial, trivial, a89275, trivial⟩

theorem a89284 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2232.g89284 ⟨a89283, a89274, trivial, trivial, a89272, trivial⟩

theorem a89285 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2232.g89285 ⟨a89284, a89265, trivial⟩

theorem a89286 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2232.g89286 ⟨trivial, trivial, trivial⟩

theorem a89287 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2232.g89287 ⟨trivial, a89286, trivial⟩

theorem a89288 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2232.g89288 ⟨a89287, a89285, trivial⟩

theorem a89289 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2232.g89289 ⟨trivial, trivial, trivial⟩

theorem a89290 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2232.g89290 ⟨trivial, trivial, trivial, trivial⟩

theorem a89291 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2232.g89291 ⟨a89290, a89289, trivial⟩

theorem a89292 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2232.g89292 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89293 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2232.g89293 ⟨a89292, a89291, trivial⟩

theorem a89294 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2232.g89294 ⟨trivial, trivial, trivial⟩

theorem a89295 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2232.g89295 ⟨trivial, a89294, trivial⟩

theorem a89296 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2232.g89296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89297 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2232.g89297 ⟨a89296, a89295, a89293, trivial⟩

theorem a89298 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2232.g89298 ⟨trivial, trivial, trivial⟩

theorem a89299 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2232.g89299 ⟨trivial, a89298, trivial⟩

theorem a89300 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2232.g89300 ⟨trivial, a89299, trivial, trivial, trivial⟩

theorem a89301 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2232.g89301 ⟨trivial, trivial, trivial, a89300, trivial, trivial⟩

theorem a89302 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2232.g89302 ⟨trivial, trivial, trivial⟩

theorem a89303 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2232.g89303 ⟨trivial, a89302, trivial⟩

theorem a89304 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2232.g89304 ⟨trivial, a89303, trivial⟩

theorem a89305 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2232.g89305 ⟨trivial, a89304, trivial, trivial, trivial⟩

theorem a89306 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2232.g89306 ⟨trivial, trivial, trivial, trivial⟩

theorem a89307 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2232.g89307 ⟨trivial, a89306, trivial⟩

theorem a89308 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2232.g89308 ⟨trivial, a89307, trivial⟩

theorem a89309 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2232.g89309 ⟨trivial, a89308, trivial⟩

theorem a89310 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2232.g89310 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89311 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2232.g89311 ⟨a89310, a89309, trivial⟩

theorem a89312 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2232.g89312 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89313 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2232.g89313 ⟨a89312, trivial, trivial⟩

theorem a89314 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2232.g89314 ⟨trivial, a89313, trivial⟩

theorem a89315 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2232.g89315 ⟨trivial, trivial, trivial, trivial⟩

theorem a89316 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2232.g89316 ⟨trivial, trivial, trivial, trivial⟩

theorem a89317 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2232.g89317 ⟨trivial, a89316, trivial⟩

theorem a89318 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2232.g89318 ⟨trivial, a89317, trivial, trivial, trivial, a89315, trivial⟩

theorem a89319 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2232.g89319 ⟨a89318, a89314, a89311, trivial⟩

theorem a89320 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2233.g89320 ⟨trivial, a89319, trivial⟩

theorem a89321 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2233.g89321 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89322 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2233.g89322 ⟨trivial, trivial, a89321, trivial⟩

theorem a89323 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2233.g89323 ⟨trivial, a89322, trivial⟩

theorem a89324 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2233.g89324 ⟨trivial, a89323, trivial⟩

theorem a89325 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2233.g89325 ⟨trivial, a89324, trivial, trivial⟩

theorem a89326 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2233.g89326 ⟨trivial, trivial, trivial, a89325, trivial⟩

theorem a89327 : GoodAt (mkPar 12 5) tab12 [2, 1, 5, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2233.g89327 ⟨trivial, trivial, trivial⟩

theorem a89328 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2233.g89328 ⟨trivial, a89327, trivial, trivial, trivial⟩

theorem a89329 : GoodAt (mkPar 12 5) tab12 [5, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2233.g89329 ⟨trivial, trivial, trivial, a89328, trivial, trivial⟩

theorem a89330 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2233.g89330 ⟨trivial, trivial, trivial⟩

theorem a89331 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2233.g89331 ⟨trivial, a89330, trivial⟩

theorem a89332 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2233.g89332 ⟨trivial, a89331, trivial, trivial⟩

theorem a89333 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2233.g89333 ⟨trivial, trivial, trivial, trivial⟩

theorem a89334 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2233.g89334 ⟨trivial, a89333, trivial⟩

theorem a89335 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2233.g89335 ⟨trivial, a89334, trivial, a89332, trivial⟩

theorem a89336 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2233.g89336 ⟨trivial, a89335, trivial⟩

theorem a89337 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2233.g89337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89338 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 222 Block2233.g89338 ⟨a89337, a89336, trivial, trivial, a89329, trivial, trivial, trivial, trivial, a89326, trivial⟩

theorem a89339 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2233.g89339 ⟨a89338, a89320, trivial, a89305, a89301, trivial, trivial, a89297, trivial⟩

theorem a89340 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2233.g89340 ⟨a89339, a89288, a89241, trivial⟩

theorem a89341 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2233.g89341 ⟨trivial, trivial, trivial⟩

theorem a89342 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2233.g89342 ⟨trivial, trivial, trivial⟩

theorem a89343 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2233.g89343 ⟨trivial, a89342, trivial⟩

theorem a89344 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2233.g89344 ⟨trivial, a89343, trivial, trivial, trivial, trivial⟩

theorem a89345 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2233.g89345 ⟨a89344, a89341, trivial⟩

theorem a89346 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2233.g89346 ⟨trivial, trivial, trivial⟩

theorem a89347 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2233.g89347 ⟨trivial, trivial, trivial⟩

theorem a89348 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2233.g89348 ⟨trivial, a89347, trivial⟩

theorem a89349 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2233.g89349 ⟨trivial, a89348, trivial, trivial, trivial, trivial⟩

theorem a89350 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2233.g89350 ⟨a89349, a89346, trivial⟩

theorem a89351 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2233.g89351 ⟨trivial, trivial, a89350, trivial⟩

theorem a89352 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2233.g89352 ⟨trivial, trivial, trivial⟩

theorem a89353 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2233.g89353 ⟨trivial, trivial, trivial⟩

theorem a89354 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2233.g89354 ⟨trivial, a89353, trivial⟩

theorem a89355 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2233.g89355 ⟨trivial, a89354, trivial, trivial, trivial, trivial⟩

theorem a89356 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2233.g89356 ⟨a89355, a89352, trivial⟩

theorem a89357 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2233.g89357 ⟨trivial, a89356, trivial⟩

theorem a89358 : GoodAt (mkPar 12 5) tab12 [3, 3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2233.g89358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89359 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2233.g89359 ⟨a89358, a89357, a89351, a89345, trivial⟩

theorem a89360 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2234.g89360 ⟨trivial, trivial, trivial⟩

theorem a89361 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2234.g89361 ⟨trivial, a89360, trivial⟩

theorem a89362 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2234.g89362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89363 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2234.g89363 ⟨a89362, a89361, trivial, trivial⟩

theorem a89364 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2234.g89364 ⟨a89363, trivial, trivial⟩

theorem a89365 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2234.g89365 ⟨trivial, trivial, trivial, trivial⟩

theorem a89366 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2234.g89366 ⟨trivial, a89365, trivial⟩

theorem a89367 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2234.g89367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89368 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2234.g89368 ⟨a89367, a89366, trivial, trivial, trivial, trivial⟩

theorem a89369 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2234.g89369 ⟨a89368, a89364, trivial⟩

theorem a89370 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2234.g89370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89371 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2234.g89371 ⟨a89370, trivial, trivial, trivial, trivial, trivial⟩

theorem a89372 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2234.g89372 ⟨a89371, trivial, trivial⟩

theorem a89373 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2234.g89373 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89374 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2234.g89374 ⟨a89373, a89372, trivial⟩

theorem a89375 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2234.g89375 ⟨trivial, a89374, trivial⟩

theorem a89376 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2234.g89376 ⟨trivial, trivial, trivial, trivial⟩

theorem a89377 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2234.g89377 ⟨trivial, trivial, trivial⟩

theorem a89378 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2234.g89378 ⟨trivial, a89377, trivial⟩

theorem a89379 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2234.g89379 ⟨trivial, a89378, trivial, trivial⟩

theorem a89380 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2234.g89380 ⟨trivial, trivial, trivial, trivial⟩

theorem a89381 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2234.g89381 ⟨trivial, a89380, trivial⟩

theorem a89382 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2234.g89382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89383 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2234.g89383 ⟨a89382, a89381, a89379, trivial⟩

theorem a89384 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2234.g89384 ⟨trivial, a89383, trivial⟩

theorem a89385 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2234.g89385 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89386 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2234.g89386 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89387 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2234.g89387 ⟨trivial, a89386, trivial⟩

theorem a89388 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2234.g89388 ⟨trivial, a89387, trivial, trivial, trivial, trivial, trivial, a89385, trivial⟩

theorem a89389 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2234.g89389 ⟨a89388, a89384, trivial, trivial, trivial, a89376, trivial⟩

theorem a89390 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2234.g89390 ⟨a89389, a89375, a89369, trivial⟩

theorem a89391 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2234.g89391 ⟨trivial, trivial, trivial, trivial⟩

theorem a89392 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2234.g89392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89393 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2234.g89393 ⟨trivial, a89392, trivial⟩

theorem a89394 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2234.g89394 ⟨a89393, trivial⟩

theorem a89395 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2234.g89395 ⟨trivial, a89394, trivial, trivial, trivial⟩

theorem a89396 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2234.g89396 ⟨a89395, a89391, trivial⟩

theorem a89397 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2234.g89397 ⟨a89396, trivial⟩

theorem a89398 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2234.g89398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89399 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2234.g89399 ⟨a89398, trivial, trivial⟩

theorem a89400 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2235.g89400 ⟨trivial, a89399, trivial⟩

theorem a89401 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2235.g89401 ⟨trivial, trivial, trivial, trivial⟩

theorem a89402 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2235.g89402 ⟨trivial, a89401, trivial⟩

theorem a89403 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2235.g89403 ⟨trivial, a89402, trivial, trivial, trivial, trivial, trivial⟩

theorem a89404 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2235.g89404 ⟨a89403, a89400, trivial, trivial⟩

theorem a89405 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2235.g89405 ⟨a89404, a89397, trivial⟩

theorem a89406 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2235.g89406 ⟨trivial, trivial, trivial⟩

theorem a89407 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2235.g89407 ⟨trivial, trivial, trivial⟩

theorem a89408 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2235.g89408 ⟨trivial, a89407, trivial⟩

theorem a89409 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2235.g89409 ⟨trivial, a89408, trivial, trivial⟩

theorem a89410 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2235.g89410 ⟨trivial, a89409, trivial⟩

theorem a89411 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2235.g89411 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89412 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2235.g89412 ⟨trivial, a89411, trivial⟩

theorem a89413 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2235.g89413 ⟨trivial, a89412, trivial, trivial, trivial, trivial, trivial⟩

theorem a89414 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2235.g89414 ⟨a89413, a89410, trivial, trivial, a89406, trivial⟩

theorem a89415 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2235.g89415 ⟨a89414, a89405, trivial⟩

theorem a89416 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2235.g89416 ⟨trivial, trivial, trivial, trivial⟩

theorem a89417 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2235.g89417 ⟨a89416, trivial⟩

theorem a89418 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2235.g89418 ⟨trivial, a89417, trivial⟩

theorem a89419 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2235.g89419 ⟨trivial, a89418, trivial⟩

theorem a89420 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2235.g89420 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89421 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2235.g89421 ⟨a89420, a89419, trivial, trivial⟩

theorem a89422 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2235.g89422 ⟨a89421, trivial, trivial⟩

theorem a89423 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2235.g89423 ⟨trivial, trivial, trivial⟩

theorem a89424 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2235.g89424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89425 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2235.g89425 ⟨a89424, trivial, trivial, trivial, a89423, trivial⟩

theorem a89426 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2235.g89426 ⟨a89425, a89422, trivial⟩

theorem a89427 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2235.g89427 ⟨trivial, trivial, trivial, trivial⟩

theorem a89428 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2235.g89428 ⟨trivial, trivial, trivial, trivial⟩

theorem a89429 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2235.g89429 ⟨trivial, a89428, trivial⟩

theorem a89430 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2235.g89430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89431 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2235.g89431 ⟨a89430, a89429, trivial, trivial, a89427, trivial⟩

theorem a89432 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2235.g89432 ⟨a89431, a89426, trivial⟩

theorem a89433 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2235.g89433 ⟨trivial, a89432, trivial⟩

theorem a89434 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2235.g89434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89435 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2235.g89435 ⟨a89434, trivial, trivial⟩

theorem a89436 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2235.g89436 ⟨trivial, trivial, trivial⟩

theorem a89437 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2235.g89437 ⟨trivial, a89436, trivial⟩

theorem a89438 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2235.g89438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89439 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2235.g89439 ⟨a89438, a89437, a89435, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
