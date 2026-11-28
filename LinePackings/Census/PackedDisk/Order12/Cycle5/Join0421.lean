module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1684
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1685
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1686
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1687
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0420

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a67360 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1684.g67360 ⟨trivial, trivial, trivial⟩

theorem a67361 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1684.g67361 ⟨trivial, a67360, trivial⟩

theorem a67362 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1684.g67362 ⟨trivial, trivial, a67361, trivial⟩

theorem a67363 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1684.g67363 ⟨trivial, a67362, trivial⟩

theorem a67364 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1684.g67364 ⟨trivial, a67363, trivial, trivial, trivial⟩

theorem a67365 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1684.g67365 ⟨trivial, a67364, trivial⟩

theorem a67366 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1684.g67366 ⟨trivial, a67365, trivial, trivial, trivial, trivial, trivial, a67359, trivial⟩

theorem a67367 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block1684.g67367 ⟨a67366, a67355, trivial, a67342, trivial, trivial, a67334, trivial⟩

theorem a67368 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1684.g67368 ⟨a67367, a67324, trivial, trivial, a67310, trivial⟩

theorem a67369 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1684.g67369 ⟨a67368, a67286, trivial⟩

theorem a67370 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1684.g67370 ⟨trivial, trivial, trivial⟩

theorem a67371 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1684.g67371 ⟨trivial, trivial, trivial⟩

theorem a67372 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1684.g67372 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67373 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1684.g67373 ⟨a67372, trivial, trivial⟩

theorem a67374 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1684.g67374 ⟨trivial, a67373, trivial⟩

theorem a67375 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1684.g67375 ⟨trivial, a67374, trivial⟩

theorem a67376 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1684.g67376 ⟨trivial, trivial, trivial⟩

theorem a67377 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1684.g67377 ⟨trivial, a67376, trivial, trivial⟩

theorem a67378 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1684.g67378 ⟨trivial, trivial, a67377, trivial⟩

theorem a67379 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1684.g67379 ⟨trivial, a67378, trivial⟩

theorem a67380 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1684.g67380 ⟨trivial, a67379, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67381 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block1684.g67381 ⟨a67380, a67375, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67382 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1684.g67382 ⟨a67381, a67371, trivial, trivial, a67370, trivial⟩

theorem a67383 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1684.g67383 ⟨a67382, trivial, trivial⟩

theorem a67384 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1684.g67384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67385 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1684.g67385 ⟨a67384, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67386 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1684.g67386 ⟨a67385, trivial, trivial, trivial⟩

theorem a67387 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1684.g67387 ⟨trivial, trivial, trivial⟩

theorem a67388 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1684.g67388 ⟨trivial, a67387, trivial⟩

theorem a67389 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1684.g67389 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67390 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1684.g67390 ⟨a67389, a67388, trivial, trivial, trivial, trivial, trivial⟩

theorem a67391 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1684.g67391 ⟨a67390, trivial, trivial⟩

theorem a67392 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1684.g67392 ⟨trivial, a67391, trivial⟩

theorem a67393 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1684.g67393 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67394 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1684.g67394 ⟨trivial, trivial, trivial, trivial⟩

theorem a67395 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1684.g67395 ⟨trivial, a67394, trivial⟩

theorem a67396 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1684.g67396 ⟨trivial, a67395, trivial, trivial, trivial, trivial, trivial, a67393, trivial⟩

theorem a67397 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1684.g67397 ⟨a67396, a67392, trivial, trivial, a67386, trivial⟩

theorem a67398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1684.g67398 ⟨a67397, a67383, trivial⟩

theorem a67399 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1684.g67399 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67400 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1685.g67400 ⟨a67399, trivial, trivial⟩

theorem a67401 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1685.g67401 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67402 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1685.g67402 ⟨a67401, a67400, trivial⟩

theorem a67403 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67403 ⟨trivial, a67402, trivial⟩

theorem a67404 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1685.g67404 ⟨a67403, a67398, trivial⟩

theorem a67405 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1685.g67405 ⟨trivial, trivial, trivial⟩

theorem a67406 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1685.g67406 ⟨trivial, trivial, trivial, trivial⟩

theorem a67407 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67407 ⟨trivial, a67406, trivial⟩

theorem a67408 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1685.g67408 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67409 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1685.g67409 ⟨a67408, trivial, trivial⟩

theorem a67410 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67410 ⟨trivial, a67409, trivial⟩

theorem a67411 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67411 ⟨trivial, a67410, trivial⟩

theorem a67412 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67412 ⟨trivial, a67411, trivial⟩

theorem a67413 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67413 ⟨trivial, a67412, trivial⟩

theorem a67414 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1685.g67414 ⟨trivial, trivial, trivial⟩

theorem a67415 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1685.g67415 ⟨trivial, trivial, a67414, trivial⟩

theorem a67416 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67416 ⟨trivial, a67415, trivial⟩

theorem a67417 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block1685.g67417 ⟨trivial, a67416, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67418 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1685.g67418 ⟨a67417, a67413, a67407, trivial, trivial, a67405, trivial⟩

theorem a67419 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1685.g67419 ⟨a67418, trivial, trivial⟩

theorem a67420 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1685.g67420 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67421 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1685.g67421 ⟨a67420, trivial, trivial⟩

theorem a67422 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67422 ⟨trivial, a67421, trivial⟩

theorem a67423 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67423 ⟨trivial, a67422, trivial⟩

theorem a67424 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1685.g67424 ⟨trivial, trivial, a67423, trivial⟩

theorem a67425 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1685.g67425 ⟨trivial, trivial, trivial⟩

theorem a67426 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1685.g67426 ⟨trivial, trivial, trivial⟩

theorem a67427 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67427 ⟨trivial, a67426, trivial⟩

theorem a67428 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67428 ⟨trivial, a67427, trivial⟩

theorem a67429 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1685.g67429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67430 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1685.g67430 ⟨a67429, a67428, a67425, trivial, trivial, a67424, trivial⟩

theorem a67431 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1685.g67431 ⟨a67430, trivial, trivial⟩

theorem a67432 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67432 ⟨trivial, a67431, trivial⟩

theorem a67433 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1685.g67433 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67434 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1685.g67434 ⟨a67433, trivial, trivial, trivial⟩

theorem a67435 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1685.g67435 ⟨trivial, trivial, trivial⟩

theorem a67436 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67436 ⟨trivial, a67435, trivial⟩

theorem a67437 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1685.g67437 ⟨trivial, a67436, trivial⟩

theorem a67438 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1685.g67438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67439 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1685.g67439 ⟨a67438, a67437, trivial, trivial⟩

theorem a67440 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67440 ⟨trivial, a67439, trivial⟩

theorem a67441 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1686.g67441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67442 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1686.g67442 ⟨a67441, a67440, trivial, trivial, trivial, trivial, a67434, trivial⟩

theorem a67443 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1686.g67443 ⟨a67442, a67432, a67419, trivial⟩

theorem a67444 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1686.g67444 ⟨trivial, trivial, trivial, trivial⟩

theorem a67445 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67445 ⟨trivial, a67444, trivial⟩

theorem a67446 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1686.g67446 ⟨trivial, trivial, trivial⟩

theorem a67447 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67447 ⟨trivial, a67446, trivial⟩

theorem a67448 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67448 ⟨trivial, a67447, trivial⟩

theorem a67449 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1686.g67449 ⟨trivial, trivial, trivial, trivial⟩

theorem a67450 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1686.g67450 ⟨trivial, trivial, a67449, trivial⟩

theorem a67451 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67451 ⟨trivial, a67450, trivial⟩

theorem a67452 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1686.g67452 ⟨trivial, a67451, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67453 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 7 Block1686.g67453 ⟨a67452, a67448, a67445, trivial, trivial, trivial, trivial⟩

theorem a67454 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1686.g67454 ⟨a67453, trivial, trivial⟩

theorem a67455 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1686.g67455 ⟨trivial, trivial, trivial⟩

theorem a67456 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1686.g67456 ⟨trivial, trivial, a67455, trivial⟩

theorem a67457 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1686.g67457 ⟨trivial, trivial, trivial⟩

theorem a67458 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1686.g67458 ⟨trivial, trivial, trivial⟩

theorem a67459 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1686.g67459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67460 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1686.g67460 ⟨a67459, a67458, a67457, trivial, trivial, a67456, trivial⟩

theorem a67461 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1686.g67461 ⟨a67460, trivial, trivial⟩

theorem a67462 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67462 ⟨trivial, a67461, trivial⟩

theorem a67463 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1686.g67463 ⟨trivial, trivial, trivial, trivial⟩

theorem a67464 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1686.g67464 ⟨trivial, trivial, trivial⟩

theorem a67465 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67465 ⟨trivial, a67464, trivial⟩

theorem a67466 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67466 ⟨trivial, a67465, trivial⟩

theorem a67467 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1686.g67467 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67468 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1686.g67468 ⟨a67467, a67466, trivial, trivial⟩

theorem a67469 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67469 ⟨trivial, a67468, trivial⟩

theorem a67470 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1686.g67470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67471 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1686.g67471 ⟨a67470, a67469, trivial, trivial, trivial, a67463, trivial⟩

theorem a67472 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1686.g67472 ⟨a67471, a67462, a67454, trivial⟩

theorem a67473 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67473 ⟨trivial, a67472, trivial⟩

theorem a67474 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1686.g67474 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67475 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1686.g67475 ⟨a67474, trivial, trivial⟩

theorem a67476 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67476 ⟨trivial, a67475, trivial⟩

theorem a67477 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67477 ⟨trivial, a67476, trivial⟩

theorem a67478 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67478 ⟨trivial, a67477, trivial⟩

theorem a67479 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1686.g67479 ⟨trivial, a67478, trivial⟩

theorem a67480 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1687.g67480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67481 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1687.g67481 ⟨a67480, a67479, trivial, trivial⟩

theorem a67482 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1687.g67482 ⟨trivial, trivial, trivial⟩

theorem a67483 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67483 ⟨trivial, a67482, trivial⟩

theorem a67484 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67484 ⟨trivial, a67483, trivial⟩

theorem a67485 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67485 ⟨trivial, a67484, trivial⟩

theorem a67486 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1687.g67486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67487 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1687.g67487 ⟨a67486, a67485, trivial, trivial⟩

theorem a67488 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67488 ⟨trivial, a67487, trivial⟩

theorem a67489 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1687.g67489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67490 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1687.g67490 ⟨a67489, a67488, trivial, a67481, trivial⟩

theorem a67491 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1687.g67491 ⟨trivial, trivial, trivial, trivial⟩

theorem a67492 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1687.g67492 ⟨trivial, trivial, trivial⟩

theorem a67493 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67493 ⟨trivial, a67492, trivial⟩

theorem a67494 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67494 ⟨trivial, a67493, trivial⟩

theorem a67495 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1687.g67495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67496 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1687.g67496 ⟨a67495, a67494, trivial, trivial⟩

theorem a67497 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1687.g67497 ⟨trivial, trivial, trivial⟩

theorem a67498 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67498 ⟨trivial, a67497, trivial⟩

theorem a67499 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1687.g67499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67500 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1687.g67500 ⟨a67499, a67498, trivial, trivial⟩

theorem a67501 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67501 ⟨trivial, a67500, trivial⟩

theorem a67502 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1687.g67502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67503 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1687.g67503 ⟨a67502, a67501, trivial, a67496, trivial⟩

theorem a67504 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67504 ⟨trivial, a67503, trivial⟩

theorem a67505 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1687.g67505 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67506 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1687.g67506 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67507 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1687.g67507 ⟨a67506, trivial⟩

theorem a67508 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1687.g67508 ⟨trivial, a67507, trivial, trivial⟩

theorem a67509 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67509 ⟨trivial, a67508, trivial⟩

theorem a67510 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1687.g67510 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67511 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67511 ⟨trivial, a67510, trivial⟩

theorem a67512 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1687.g67512 ⟨trivial, a67511, trivial, trivial, trivial, trivial⟩

theorem a67513 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1687.g67513 ⟨trivial, a67512, trivial⟩

theorem a67514 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 366 Block1687.g67514 ⟨trivial, a67513, trivial, trivial, a67509, trivial, trivial, trivial, a67505, trivial⟩

theorem a67515 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block1687.g67515 ⟨a67514, a67504, trivial, a67491, trivial, trivial, trivial, a67490, trivial⟩

theorem a67516 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1687.g67516 ⟨a67515, a67473, trivial, trivial, trivial, a67443, trivial⟩

theorem a67517 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1687.g67517 ⟨a67516, a67404, a67369, trivial⟩

theorem a67518 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1687.g67518 ⟨trivial, trivial, trivial, trivial⟩

theorem a67519 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1687.g67519 ⟨a67518, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
