module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1132
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1133
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1134
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1135
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0282

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a45280 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45280 ⟨trivial, a45279, trivial⟩

theorem a45281 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1132.g45281 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45282 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45282 ⟨trivial, a45281, trivial⟩

theorem a45283 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1132.g45283 ⟨trivial, a45282, trivial, trivial, trivial, trivial, trivial⟩

theorem a45284 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1132.g45284 ⟨a45283, a45280, a45273, trivial⟩

theorem a45285 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45285 ⟨trivial, a45284, trivial⟩

theorem a45286 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1132.g45286 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45287 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1132.g45287 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45288 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45288 ⟨trivial, a45287, trivial⟩

theorem a45289 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1132.g45289 ⟨trivial, a45288, trivial, trivial, trivial, trivial, trivial, a45286, trivial⟩

theorem a45290 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1132.g45290 ⟨a45289, a45285, a45264, trivial, trivial, a45263, trivial⟩

theorem a45291 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1132.g45291 ⟨a45290, a45254, a45214, trivial⟩

theorem a45292 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1132.g45292 ⟨trivial, trivial, trivial⟩

theorem a45293 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1132.g45293 ⟨trivial, a45292, trivial, trivial⟩

theorem a45294 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45294 ⟨trivial, a45293, trivial⟩

theorem a45295 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1132.g45295 ⟨a45294, a45291, trivial⟩

theorem a45296 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1132.g45296 ⟨trivial, trivial, trivial⟩

theorem a45297 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1132.g45297 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45298 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1132.g45298 ⟨a45297, trivial, trivial⟩

theorem a45299 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45299 ⟨trivial, a45298, trivial⟩

theorem a45300 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45300 ⟨trivial, a45299, trivial⟩

theorem a45301 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1132.g45301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45302 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1132.g45302 ⟨a45301, a45300, a45296, trivial⟩

theorem a45303 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1132.g45303 ⟨trivial, trivial, trivial, trivial⟩

theorem a45304 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45304 ⟨trivial, a45303, trivial⟩

theorem a45305 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1132.g45305 ⟨trivial, a45304, trivial, trivial⟩

theorem a45306 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1132.g45306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45307 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1132.g45307 ⟨a45306, a45305, trivial, trivial, trivial⟩

theorem a45308 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1132.g45308 ⟨a45307, trivial, trivial⟩

theorem a45309 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45309 ⟨trivial, a45308, trivial⟩

theorem a45310 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1132.g45310 ⟨trivial, trivial, trivial⟩

theorem a45311 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45311 ⟨trivial, a45310, trivial⟩

theorem a45312 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1132.g45312 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45313 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1132.g45313 ⟨a45312, a45311, a45309, trivial⟩

theorem a45314 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45314 ⟨trivial, a45313, trivial⟩

theorem a45315 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1132.g45315 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45316 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1132.g45316 ⟨trivial, a45315, trivial⟩

theorem a45317 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1132.g45317 ⟨trivial, a45316, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45318 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1132.g45318 ⟨a45317, a45314, trivial, a45302, trivial⟩

theorem a45319 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1132.g45319 ⟨trivial, trivial, trivial, trivial⟩

theorem a45320 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45320 ⟨trivial, a45319, trivial⟩

theorem a45321 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1133.g45321 ⟨trivial, a45320, trivial, trivial⟩

theorem a45322 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45322 ⟨trivial, a45321, trivial⟩

theorem a45323 : GoodAt (mkPar 12 5) tab12 [0, 3, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1133.g45323 ⟨a45322, trivial⟩

theorem a45324 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1133.g45324 ⟨trivial, trivial, trivial, trivial⟩

theorem a45325 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45325 ⟨trivial, a45324, trivial⟩

theorem a45326 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1133.g45326 ⟨trivial, a45325, trivial, trivial⟩

theorem a45327 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1133.g45327 ⟨a45326, trivial⟩

theorem a45328 : GoodAt (mkPar 12 5) tab12 [1, 3, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1133.g45328 ⟨a45327, trivial⟩

theorem a45329 : GoodAt (mkPar 12 5) tab12 [3, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1133.g45329 ⟨trivial, a45328, a45323, trivial⟩

theorem a45330 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1133.g45330 ⟨trivial, trivial, trivial, trivial⟩

theorem a45331 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1133.g45331 ⟨trivial, trivial, trivial, trivial⟩

theorem a45332 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45332 ⟨trivial, a45331, trivial⟩

theorem a45333 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1133.g45333 ⟨trivial, a45332, a45330, trivial⟩

theorem a45334 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1133.g45334 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45335 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1133.g45335 ⟨a45334, trivial, trivial, trivial⟩

theorem a45336 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1133.g45336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45337 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1133.g45337 ⟨a45336, trivial, trivial, trivial⟩

theorem a45338 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45338 ⟨trivial, a45337, trivial⟩

theorem a45339 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45339 ⟨trivial, a45338, trivial⟩

theorem a45340 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1133.g45340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45341 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1133.g45341 ⟨a45340, a45339, trivial, trivial⟩

theorem a45342 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45342 ⟨trivial, a45341, trivial⟩

theorem a45343 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1133.g45343 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45344 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45344 ⟨trivial, a45343, trivial⟩

theorem a45345 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1133.g45345 ⟨trivial, a45344, trivial, trivial, trivial, trivial, trivial⟩

theorem a45346 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1133.g45346 ⟨a45345, a45342, a45335, trivial⟩

theorem a45347 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1133.g45347 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45348 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1133.g45348 ⟨a45347, trivial, trivial, trivial⟩

theorem a45349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45349 ⟨trivial, a45348, trivial⟩

theorem a45350 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45350 ⟨trivial, a45349, trivial⟩

theorem a45351 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1133.g45351 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45352 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1133.g45352 ⟨a45351, a45350, trivial, trivial⟩

theorem a45353 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1133.g45353 ⟨trivial, trivial, trivial, trivial⟩

theorem a45354 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45354 ⟨trivial, a45353, trivial⟩

theorem a45355 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45355 ⟨trivial, a45354, trivial⟩

theorem a45356 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1133.g45356 ⟨trivial, a45355, trivial, trivial⟩

theorem a45357 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1133.g45357 ⟨trivial, a45356, trivial⟩

theorem a45358 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1133.g45358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45359 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1133.g45359 ⟨trivial, trivial, trivial, trivial, trivial, a45358, trivial⟩

theorem a45360 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1134.g45360 ⟨a45359, a45357, a45352, trivial⟩

theorem a45361 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1134.g45361 ⟨trivial, a45360, trivial⟩

theorem a45362 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1134.g45362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45363 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1134.g45363 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45364 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1134.g45364 ⟨trivial, trivial, trivial, a45363, trivial⟩

theorem a45365 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1134.g45365 ⟨trivial, a45364, trivial⟩

theorem a45366 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1134.g45366 ⟨trivial, a45365, trivial, trivial, trivial, a45362, trivial⟩

theorem a45367 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1134.g45367 ⟨a45366, a45361, a45346, trivial⟩

theorem a45368 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1134.g45368 ⟨a45367, trivial⟩

theorem a45369 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1134.g45369 ⟨trivial, trivial, trivial, trivial⟩

theorem a45370 : GoodAt (mkPar 12 5) tab12 [3, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1134.g45370 ⟨a45369, trivial⟩

theorem a45371 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1134.g45371 ⟨a45370, a45368, trivial, a45333, trivial⟩

theorem a45372 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1134.g45372 ⟨trivial, trivial, trivial, trivial⟩

theorem a45373 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1134.g45373 ⟨trivial, trivial, a45372, trivial, trivial⟩

theorem a45374 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1134.g45374 ⟨a45373, trivial⟩

theorem a45375 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1134.g45375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45376 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1134.g45376 ⟨a45375, a45374, trivial⟩

theorem a45377 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1134.g45377 ⟨trivial, trivial, trivial, trivial⟩

theorem a45378 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1134.g45378 ⟨trivial, a45377, trivial⟩

theorem a45379 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1134.g45379 ⟨trivial, a45378, trivial⟩

theorem a45380 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1134.g45380 ⟨trivial, a45379, trivial, trivial, trivial, trivial, trivial⟩

theorem a45381 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1134.g45381 ⟨a45380, trivial, trivial⟩

theorem a45382 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1134.g45382 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45383 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1134.g45383 ⟨a45382, a45381, trivial⟩

theorem a45384 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1134.g45384 ⟨trivial, a45383, trivial⟩

theorem a45385 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1134.g45385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45386 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1134.g45386 ⟨a45385, a45384, a45376, trivial⟩

theorem a45387 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1134.g45387 ⟨trivial, trivial, trivial, trivial⟩

theorem a45388 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1134.g45388 ⟨trivial, trivial, trivial, trivial⟩

theorem a45389 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1134.g45389 ⟨trivial, a45388, trivial⟩

theorem a45390 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1134.g45390 ⟨trivial, a45389, trivial, trivial⟩

theorem a45391 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1134.g45391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45392 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1134.g45392 ⟨a45391, a45390, trivial, trivial, trivial, trivial⟩

theorem a45393 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1134.g45393 ⟨a45392, trivial, trivial⟩

theorem a45394 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1134.g45394 ⟨trivial, trivial, trivial, trivial⟩

theorem a45395 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1134.g45395 ⟨trivial, a45394, trivial⟩

theorem a45396 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1134.g45396 ⟨trivial, a45395, trivial, trivial⟩

theorem a45397 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1134.g45397 ⟨trivial, trivial, a45396, trivial, trivial, trivial, trivial⟩

theorem a45398 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1134.g45398 ⟨a45397, a45393, trivial⟩

theorem a45399 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1134.g45399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45400 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1135.g45400 ⟨a45399, trivial, trivial⟩

theorem a45401 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45401 ⟨trivial, a45400, trivial⟩

theorem a45402 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45402 ⟨trivial, a45401, trivial⟩

theorem a45403 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1135.g45403 ⟨trivial, trivial, trivial, trivial⟩

theorem a45404 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45404 ⟨trivial, a45403, trivial⟩

theorem a45405 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1135.g45405 ⟨trivial, a45404, trivial, trivial⟩

theorem a45406 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1135.g45406 ⟨trivial, trivial, a45405, trivial, trivial, trivial, trivial⟩

theorem a45407 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1135.g45407 ⟨a45406, a45402, a45398, trivial⟩

theorem a45408 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45408 ⟨trivial, a45407, trivial⟩

theorem a45409 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1135.g45409 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45410 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1135.g45410 ⟨trivial, trivial, trivial, trivial⟩

theorem a45411 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1135.g45411 ⟨trivial, trivial, trivial, a45410, trivial⟩

theorem a45412 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45412 ⟨trivial, a45411, trivial⟩

theorem a45413 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1135.g45413 ⟨trivial, a45412, trivial, trivial, trivial, trivial, a45409, trivial⟩

theorem a45414 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1135.g45414 ⟨a45413, a45408, a45387, a45386, trivial⟩

theorem a45415 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45415 ⟨trivial, a45414, trivial⟩

theorem a45416 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1135.g45416 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45417 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45417 ⟨trivial, a45416, trivial⟩

theorem a45418 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1135.g45418 ⟨trivial, a45417, trivial, trivial, trivial, trivial⟩

theorem a45419 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1135.g45419 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45420 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45420 ⟨trivial, a45419, trivial⟩

theorem a45421 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1135.g45421 ⟨trivial, a45420, trivial, trivial, trivial⟩

theorem a45422 : GoodAt (mkPar 12 5) tab12 [4, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1135.g45422 ⟨a45421, trivial⟩

theorem a45423 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1135.g45423 ⟨trivial, trivial, trivial, trivial⟩

theorem a45424 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45424 ⟨trivial, a45423, trivial⟩

theorem a45425 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45425 ⟨trivial, a45424, trivial⟩

theorem a45426 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1135.g45426 ⟨trivial, a45425, trivial, trivial⟩

theorem a45427 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45427 ⟨trivial, a45426, trivial⟩

theorem a45428 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1135.g45428 ⟨trivial, a45427, trivial, trivial, trivial⟩

theorem a45429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1135.g45429 ⟨trivial, trivial, trivial, trivial⟩

theorem a45430 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1135.g45430 ⟨trivial, trivial, trivial⟩

theorem a45431 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1135.g45431 ⟨trivial, a45430, trivial, trivial⟩

theorem a45432 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45432 ⟨trivial, a45431, trivial⟩

theorem a45433 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1135.g45433 ⟨trivial, a45432, trivial, trivial⟩

theorem a45434 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1135.g45434 ⟨trivial, a45433, a45429, trivial⟩

theorem a45435 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1135.g45435 ⟨trivial, trivial, trivial, trivial⟩

theorem a45436 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45436 ⟨trivial, a45435, trivial⟩

theorem a45437 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1135.g45437 ⟨trivial, a45436, trivial, trivial⟩

theorem a45438 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1135.g45438 ⟨trivial, trivial, trivial, trivial⟩

theorem a45439 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1135.g45439 ⟨trivial, a45438, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
