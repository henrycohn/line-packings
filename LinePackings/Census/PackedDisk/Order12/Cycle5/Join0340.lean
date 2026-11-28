module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1360
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1361
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1362
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1363
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0339

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a54400 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1360.g54400 ⟨trivial, a54399, trivial⟩

theorem a54401 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1360.g54401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54402 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1360.g54402 ⟨a54401, a54400, trivial, trivial, a54398, trivial⟩

theorem a54403 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1360.g54403 ⟨a54402, a54397, trivial⟩

theorem a54404 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1360.g54404 ⟨trivial, a54403, trivial⟩

theorem a54405 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1360.g54405 ⟨trivial, trivial, trivial, trivial⟩

theorem a54406 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1360.g54406 ⟨a54405, a54404, a54383, trivial⟩

theorem a54407 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1360.g54407 ⟨trivial, trivial, trivial, trivial⟩

theorem a54408 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1360.g54408 ⟨trivial, trivial, a54407, trivial⟩

theorem a54409 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1360.g54409 ⟨a54408, trivial⟩

theorem a54410 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1360.g54410 ⟨trivial, a54409, trivial⟩

theorem a54411 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1360.g54411 ⟨trivial, trivial, trivial, trivial⟩

theorem a54412 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1360.g54412 ⟨a54411, trivial⟩

theorem a54413 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1360.g54413 ⟨trivial, a54412, trivial, trivial, trivial⟩

theorem a54414 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1360.g54414 ⟨a54413, a54410, trivial, trivial⟩

theorem a54415 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1360.g54415 ⟨a54414, trivial⟩

theorem a54416 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1360.g54416 ⟨trivial, trivial, trivial, trivial⟩

theorem a54417 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1360.g54417 ⟨trivial, trivial, trivial⟩

theorem a54418 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1360.g54418 ⟨trivial, a54417, trivial, trivial⟩

theorem a54419 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1360.g54419 ⟨a54418, trivial⟩

theorem a54420 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1360.g54420 ⟨trivial, a54419, trivial, trivial⟩

theorem a54421 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block1360.g54421 ⟨trivial, a54420, a54416, trivial, trivial, trivial, trivial⟩

theorem a54422 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1360.g54422 ⟨a54421, trivial, trivial⟩

theorem a54423 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1360.g54423 ⟨a54422, a54415, trivial⟩

theorem a54424 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1360.g54424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54425 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1360.g54425 ⟨a54424, trivial, trivial, trivial, trivial⟩

theorem a54426 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1360.g54426 ⟨a54425, a54423, trivial⟩

theorem a54427 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1360.g54427 ⟨trivial, trivial, trivial⟩

theorem a54428 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1360.g54428 ⟨trivial, trivial, a54427, trivial⟩

theorem a54429 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1360.g54429 ⟨trivial, trivial, trivial⟩

theorem a54430 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1360.g54430 ⟨trivial, trivial, trivial⟩

theorem a54431 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1360.g54431 ⟨trivial, a54430, trivial⟩

theorem a54432 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1360.g54432 ⟨trivial, a54431, trivial⟩

theorem a54433 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1360.g54433 ⟨trivial, a54432, a54429, trivial⟩

theorem a54434 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1360.g54434 ⟨trivial, trivial, trivial⟩

theorem a54435 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1360.g54435 ⟨trivial, a54434, trivial⟩

theorem a54436 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1360.g54436 ⟨a54435, trivial⟩

theorem a54437 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1360.g54437 ⟨trivial, trivial, trivial, trivial⟩

theorem a54438 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1360.g54438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54439 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 95 Block1360.g54439 ⟨a54438, trivial, a54437, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54440 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1361.g54440 ⟨a54439, a54436, a54433, trivial, trivial, a54428, trivial⟩

theorem a54441 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1361.g54441 ⟨a54440, a54426, trivial⟩

theorem a54442 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54442 ⟨trivial, a54441, trivial⟩

theorem a54443 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1361.g54443 ⟨trivial, trivial, trivial⟩

theorem a54444 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1361.g54444 ⟨trivial, trivial, trivial⟩

theorem a54445 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54445 ⟨trivial, a54444, trivial⟩

theorem a54446 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54446 ⟨trivial, a54445, trivial⟩

theorem a54447 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1361.g54447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54448 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1361.g54448 ⟨a54447, a54446, a54443, trivial⟩

theorem a54449 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1361.g54449 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54450 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1361.g54450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54451 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1361.g54451 ⟨a54450, trivial, trivial, trivial⟩

theorem a54452 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1361.g54452 ⟨trivial, trivial, trivial⟩

theorem a54453 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54453 ⟨trivial, a54452, trivial⟩

theorem a54454 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1361.g54454 ⟨trivial, trivial, trivial⟩

theorem a54455 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54455 ⟨trivial, a54454, trivial⟩

theorem a54456 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54456 ⟨trivial, a54455, trivial⟩

theorem a54457 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1361.g54457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54458 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1361.g54458 ⟨a54457, a54456, a54453, trivial⟩

theorem a54459 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54459 ⟨trivial, a54458, trivial⟩

theorem a54460 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1361.g54460 ⟨trivial, a54459, a54451, trivial⟩

theorem a54461 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1361.g54461 ⟨trivial, trivial, trivial⟩

theorem a54462 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54462 ⟨trivial, a54461, trivial⟩

theorem a54463 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1361.g54463 ⟨trivial, trivial, trivial⟩

theorem a54464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54464 ⟨trivial, a54463, trivial⟩

theorem a54465 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54465 ⟨trivial, a54464, trivial⟩

theorem a54466 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1361.g54466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54467 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1361.g54467 ⟨a54466, a54465, a54462, trivial⟩

theorem a54468 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54468 ⟨trivial, a54467, trivial⟩

theorem a54469 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1361.g54469 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54470 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 6, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1361.g54470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54471 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54471 ⟨trivial, a54470, trivial⟩

theorem a54472 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1361.g54472 ⟨trivial, a54471, trivial, trivial⟩

theorem a54473 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1361.g54473 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54474 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1361.g54474 ⟨trivial, a54473, trivial⟩

theorem a54475 : GoodAt (mkPar 12 5) tab12 [9, 6, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1361.g54475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54476 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 126 Block1361.g54476 ⟨a54475, a54474, a54472, trivial, trivial, trivial, trivial, trivial, trivial, a54469, trivial⟩

theorem a54477 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1361.g54477 ⟨a54476, a54468, a54460, a54449, trivial, trivial, a54448, trivial⟩

theorem a54478 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1361.g54478 ⟨a54477, a54442, a54406, a54376, trivial⟩

theorem a54479 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1361.g54479 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54480 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54480 ⟨trivial, a54479, trivial⟩

theorem a54481 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1362.g54481 ⟨a54480, a54478, trivial⟩

theorem a54482 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1362.g54482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54483 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1362.g54483 ⟨a54482, trivial, trivial⟩

theorem a54484 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1362.g54484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54485 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block1362.g54485 ⟨trivial, trivial, trivial, a54484, trivial, trivial⟩

theorem a54486 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1362.g54486 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54487 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 2, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1362.g54487 ⟨a54486, trivial⟩

theorem a54488 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54488 ⟨trivial, a54487, trivial⟩

theorem a54489 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54489 ⟨trivial, a54488, trivial⟩

theorem a54490 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54490 ⟨trivial, a54489, trivial⟩

theorem a54491 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54491 ⟨trivial, a54490, trivial⟩

theorem a54492 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1362.g54492 ⟨trivial, a54491, trivial, trivial, trivial⟩

theorem a54493 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1362.g54493 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54494 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1362.g54494 ⟨a54493, trivial⟩

theorem a54495 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54495 ⟨trivial, a54494, trivial⟩

theorem a54496 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54496 ⟨trivial, a54495, trivial⟩

theorem a54497 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1362.g54497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54498 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1362.g54498 ⟨a54497, a54496, trivial⟩

theorem a54499 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54499 ⟨trivial, a54498, trivial⟩

theorem a54500 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1362.g54500 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54501 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1362.g54501 ⟨a54500, a54499, a54492, a54485, a54483, trivial⟩

theorem a54502 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1362.g54502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54503 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1362.g54503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54504 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1362.g54504 ⟨trivial, trivial, trivial⟩

theorem a54505 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54505 ⟨trivial, a54504, trivial⟩

theorem a54506 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54506 ⟨trivial, a54505, trivial⟩

theorem a54507 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54507 ⟨trivial, a54506, trivial⟩

theorem a54508 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1362.g54508 ⟨trivial, a54507, trivial, trivial⟩

theorem a54509 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1362.g54509 ⟨trivial, trivial, trivial, trivial⟩

theorem a54510 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54510 ⟨trivial, a54509, trivial⟩

theorem a54511 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1362.g54511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54512 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1362.g54512 ⟨a54511, a54510, trivial, a54508, trivial⟩

theorem a54513 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1362.g54513 ⟨trivial, trivial, a54512, trivial⟩

theorem a54514 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1362.g54514 ⟨trivial, trivial, trivial, trivial⟩

theorem a54515 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1362.g54515 ⟨a54514, trivial⟩

theorem a54516 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54516 ⟨trivial, a54515, trivial⟩

theorem a54517 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1362.g54517 ⟨trivial, a54516, trivial⟩

theorem a54518 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1362.g54518 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54519 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1362.g54519 ⟨a54518, a54517, trivial, trivial, trivial⟩

theorem a54520 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1363.g54520 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54521 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1363.g54521 ⟨a54520, a54519, trivial⟩

theorem a54522 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1363.g54522 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54523 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1363.g54523 ⟨a54522, a54521, trivial⟩

theorem a54524 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1363.g54524 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1363.g54525 ⟨a54524, a54523, trivial⟩

theorem a54526 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54526 ⟨trivial, a54525, trivial⟩

theorem a54527 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1363.g54527 ⟨trivial, trivial, trivial, trivial⟩

theorem a54528 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54528 ⟨trivial, a54527, trivial⟩

theorem a54529 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1363.g54529 ⟨trivial, a54528, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54530 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1363.g54530 ⟨a54529, a54526, trivial, trivial⟩

theorem a54531 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1363.g54531 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54532 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1363.g54532 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1363.g54533 ⟨a54532, trivial⟩

theorem a54534 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54534 ⟨trivial, a54533, trivial⟩

theorem a54535 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54535 ⟨trivial, a54534, trivial⟩

theorem a54536 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1363.g54536 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54537 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1363.g54537 ⟨a54536, trivial, trivial⟩

theorem a54538 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54538 ⟨trivial, a54537, trivial⟩

theorem a54539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54539 ⟨trivial, a54538, trivial⟩

theorem a54540 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54540 ⟨trivial, a54539, trivial⟩

theorem a54541 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1363.g54541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54542 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1363.g54542 ⟨a54541, a54540, a54535, trivial⟩

theorem a54543 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54543 ⟨trivial, a54542, trivial⟩

theorem a54544 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1363.g54544 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54545 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1363.g54545 ⟨trivial, trivial, trivial, trivial⟩

theorem a54546 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54546 ⟨trivial, a54545, trivial⟩

theorem a54547 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1363.g54547 ⟨trivial, a54546, trivial, trivial, trivial⟩

theorem a54548 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54548 ⟨trivial, a54547, trivial⟩

theorem a54549 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1363.g54549 ⟨trivial, a54548, trivial, trivial, trivial, trivial, trivial, a54544, trivial⟩

theorem a54550 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 4 Block1363.g54550 ⟨a54549, a54543, trivial, a54531, a54530, trivial⟩

theorem a54551 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1363.g54551 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54552 : GoodAt (mkPar 12 5) tab12 [1, 7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54552 ⟨trivial, a54551, trivial⟩

theorem a54553 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1363.g54553 ⟨a54552, a54550, trivial⟩

theorem a54554 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1363.g54554 ⟨trivial, trivial, trivial⟩

theorem a54555 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1363.g54555 ⟨trivial, a54554, trivial⟩

theorem a54556 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1363.g54556 ⟨trivial, a54555, trivial, trivial⟩

theorem a54557 : GoodAt (mkPar 12 5) tab12 [0, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1363.g54557 ⟨trivial, trivial, trivial, trivial, trivial, a54556, trivial⟩

theorem a54558 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1363.g54558 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54559 : GoodAt (mkPar 12 5) tab12 [8, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1363.g54559 ⟨trivial, trivial, a54558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
