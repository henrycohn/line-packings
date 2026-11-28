module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2160
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2161
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2162
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2163
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0539

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a86400 : GoodAt (mkPar 12 5) tab12 [8, 7, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2160.g86400 ⟨a86399, trivial⟩

theorem a86401 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 255 Block2160.g86401 ⟨a86400, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86402 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2160.g86402 ⟨a86401, a86398, trivial, a86395, trivial, trivial, trivial, a86394, trivial⟩

theorem a86403 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2160.g86403 ⟨a86402, trivial, trivial⟩

theorem a86404 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2160.g86404 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86405 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2160.g86405 ⟨trivial, a86404, trivial⟩

theorem a86406 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2160.g86406 ⟨trivial, a86405, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86407 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2160.g86407 ⟨a86406, trivial, trivial⟩

theorem a86408 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2160.g86408 ⟨trivial, a86407, trivial⟩

theorem a86409 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2160.g86409 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86410 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2160.g86410 ⟨trivial, a86409, trivial⟩

theorem a86411 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2160.g86411 ⟨trivial, a86410, trivial, trivial⟩

theorem a86412 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2160.g86412 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86413 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2160.g86413 ⟨trivial, a86412, trivial⟩

theorem a86414 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2160.g86414 ⟨trivial, a86413, trivial, trivial⟩

theorem a86415 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2160.g86415 ⟨trivial, a86414, trivial⟩

theorem a86416 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2160.g86416 ⟨trivial, a86415, trivial, trivial, trivial, a86411, trivial⟩

theorem a86417 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2160.g86417 ⟨a86416, a86408, a86403, trivial⟩

theorem a86418 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2160.g86418 ⟨trivial, trivial, trivial, trivial⟩

theorem a86419 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2160.g86419 ⟨trivial, trivial, trivial⟩

theorem a86420 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2160.g86420 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86421 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2160.g86421 ⟨a86420, a86419, trivial⟩

theorem a86422 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2160.g86422 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86423 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2160.g86423 ⟨trivial, trivial, a86422, trivial⟩

theorem a86424 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2160.g86424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86425 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2160.g86425 ⟨trivial, trivial, a86424, a86423, trivial⟩

theorem a86426 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2160.g86426 ⟨trivial, trivial, trivial, trivial⟩

theorem a86427 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2160.g86427 ⟨trivial, a86426, trivial⟩

theorem a86428 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2160.g86428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86429 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2160.g86429 ⟨a86428, a86427, trivial, trivial, trivial, trivial, trivial, a86425, trivial⟩

theorem a86430 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2160.g86430 ⟨a86429, a86421, a86418, trivial, trivial⟩

theorem a86431 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2160.g86431 ⟨trivial, a86430, trivial⟩

theorem a86432 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2160.g86432 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86433 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2160.g86433 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86434 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2160.g86434 ⟨trivial, a86433, trivial⟩

theorem a86435 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2160.g86435 ⟨trivial, a86434, trivial, trivial, trivial, trivial, trivial, a86432, trivial⟩

theorem a86436 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2160.g86436 ⟨a86435, a86431, trivial, trivial⟩

theorem a86437 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2160.g86437 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86438 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2160.g86438 ⟨trivial, a86437, trivial⟩

theorem a86439 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2160.g86439 ⟨trivial, a86438, trivial, trivial, trivial⟩

theorem a86440 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2161.g86440 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86441 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86441 ⟨trivial, a86440, trivial⟩

theorem a86442 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2161.g86442 ⟨trivial, a86441, trivial, trivial, trivial⟩

theorem a86443 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86443 ⟨trivial, a86442, trivial⟩

theorem a86444 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2161.g86444 ⟨trivial, a86443, trivial, trivial, a86439, trivial⟩

theorem a86445 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2161.g86445 ⟨a86444, a86436, trivial⟩

theorem a86446 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86446 ⟨trivial, a86445, trivial⟩

theorem a86447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2161.g86447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86448 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86448 ⟨trivial, a86447, trivial⟩

theorem a86449 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2161.g86449 ⟨trivial, a86448, trivial, trivial⟩

theorem a86450 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2161.g86450 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86451 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86451 ⟨trivial, a86450, trivial⟩

theorem a86452 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2161.g86452 ⟨trivial, a86451, trivial, trivial⟩

theorem a86453 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86453 ⟨trivial, a86452, trivial⟩

theorem a86454 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2161.g86454 ⟨trivial, a86453, trivial, a86449, trivial⟩

theorem a86455 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2161.g86455 ⟨trivial, trivial, trivial, trivial⟩

theorem a86456 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86456 ⟨trivial, a86455, trivial⟩

theorem a86457 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2161.g86457 ⟨trivial, a86456, trivial, trivial⟩

theorem a86458 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2161.g86458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86459 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2161.g86459 ⟨a86458, trivial, trivial, trivial, trivial⟩

theorem a86460 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86460 ⟨trivial, a86459, trivial⟩

theorem a86461 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2161.g86461 ⟨trivial, a86460, trivial, trivial, trivial⟩

theorem a86462 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2161.g86462 ⟨trivial, trivial, trivial⟩

theorem a86463 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2161.g86463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86464 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86464 ⟨trivial, a86463, trivial⟩

theorem a86465 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2161.g86465 ⟨trivial, a86464, a86462, trivial, trivial⟩

theorem a86466 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86466 ⟨trivial, a86465, trivial⟩

theorem a86467 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2161.g86467 ⟨trivial, a86466, a86461, trivial⟩

theorem a86468 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86468 ⟨trivial, a86467, trivial⟩

theorem a86469 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2161.g86469 ⟨trivial, trivial, trivial, trivial⟩

theorem a86470 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2161.g86470 ⟨a86469, trivial⟩

theorem a86471 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2161.g86471 ⟨a86470, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86472 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2161.g86472 ⟨a86471, a86468, trivial, a86457, trivial, trivial, trivial, a86454, trivial⟩

theorem a86473 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2161.g86473 ⟨a86472, a86446, trivial, trivial, a86417, trivial⟩

theorem a86474 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2161.g86474 ⟨a86473, a86393, trivial⟩

theorem a86475 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2161.g86475 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86476 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2161.g86476 ⟨a86475, trivial, trivial⟩

theorem a86477 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2161.g86477 ⟨trivial, a86476, trivial⟩

theorem a86478 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2161.g86478 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86479 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2161.g86479 ⟨a86478, a86477, trivial⟩

theorem a86480 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2162.g86480 ⟨trivial, a86479, trivial⟩

theorem a86481 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2162.g86481 ⟨a86480, a86474, trivial⟩

theorem a86482 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2162.g86482 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86483 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2162.g86483 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86484 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2162.g86484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86485 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2162.g86485 ⟨a86484, trivial, a86483, trivial, trivial⟩

theorem a86486 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2162.g86486 ⟨trivial, a86485, trivial⟩

theorem a86487 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2162.g86487 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86488 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2162.g86488 ⟨a86487, trivial⟩

theorem a86489 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2162.g86489 ⟨a86488, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86490 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2162.g86490 ⟨a86489, a86486, a86482, trivial, trivial, trivial⟩

theorem a86491 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2162.g86491 ⟨a86490, trivial, trivial⟩

theorem a86492 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2162.g86492 ⟨trivial, a86491, trivial⟩

theorem a86493 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2162.g86493 ⟨trivial, trivial, trivial, trivial⟩

theorem a86494 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2162.g86494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2162.g86495 ⟨trivial, a86494, trivial⟩

theorem a86496 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2162.g86496 ⟨trivial, a86495, trivial, trivial⟩

theorem a86497 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2162.g86497 ⟨trivial, a86496, trivial⟩

theorem a86498 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2162.g86498 ⟨trivial, a86497, trivial⟩

theorem a86499 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2162.g86499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86500 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2162.g86500 ⟨a86499, a86498, trivial, trivial, a86493, trivial⟩

theorem a86501 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2162.g86501 ⟨a86500, a86492, trivial⟩

theorem a86502 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2162.g86502 ⟨trivial, trivial, trivial, trivial⟩

theorem a86503 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2162.g86503 ⟨trivial, a86502, trivial⟩

theorem a86504 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2162.g86504 ⟨trivial, a86503, trivial, trivial⟩

theorem a86505 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2162.g86505 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86506 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2162.g86506 ⟨a86505, a86504, trivial⟩

theorem a86507 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2162.g86507 ⟨a86506, trivial⟩

theorem a86508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2162.g86508 ⟨trivial, trivial, trivial, trivial⟩

theorem a86509 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2162.g86509 ⟨trivial, a86508, trivial⟩

theorem a86510 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2162.g86510 ⟨trivial, a86509, trivial, trivial⟩

theorem a86511 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2162.g86511 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86512 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2162.g86512 ⟨a86511, a86510, trivial⟩

theorem a86513 : GoodAt (mkPar 12 5) tab12 [2, 2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2162.g86513 ⟨a86512, trivial⟩

theorem a86514 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2162.g86514 ⟨trivial, a86513, a86507, trivial, trivial⟩

theorem a86515 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2162.g86515 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86516 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2162.g86516 ⟨a86515, trivial, trivial⟩

theorem a86517 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2162.g86517 ⟨trivial, a86516, trivial⟩

theorem a86518 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2162.g86518 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86519 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2162.g86519 ⟨a86518, trivial, trivial⟩

theorem a86520 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86520 ⟨trivial, a86519, trivial⟩

theorem a86521 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86521 ⟨trivial, a86520, trivial⟩

theorem a86522 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2163.g86522 ⟨trivial, trivial, trivial, trivial⟩

theorem a86523 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86523 ⟨trivial, a86522, trivial⟩

theorem a86524 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2163.g86524 ⟨trivial, a86523, trivial, trivial, trivial, trivial, trivial⟩

theorem a86525 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2163.g86525 ⟨a86524, a86521, a86517, trivial⟩

theorem a86526 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2163.g86526 ⟨trivial, trivial, trivial, trivial⟩

theorem a86527 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86527 ⟨trivial, a86526, trivial⟩

theorem a86528 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2163.g86528 ⟨trivial, a86527, trivial, trivial⟩

theorem a86529 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2163.g86529 ⟨a86528, trivial⟩

theorem a86530 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2163.g86530 ⟨a86529, trivial, a86525, trivial⟩

theorem a86531 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2163.g86531 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86532 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2163.g86532 ⟨trivial, trivial, trivial, trivial⟩

theorem a86533 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2163.g86533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86534 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2163.g86534 ⟨a86533, trivial, trivial, trivial, trivial⟩

theorem a86535 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86535 ⟨trivial, a86534, trivial⟩

theorem a86536 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2163.g86536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86537 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 3 Block2163.g86537 ⟨a86536, a86535, a86532, a86531, trivial, trivial, trivial⟩

theorem a86538 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2163.g86538 ⟨a86537, trivial, trivial⟩

theorem a86539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2163.g86539 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86540 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86540 ⟨trivial, a86539, trivial⟩

theorem a86541 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2163.g86541 ⟨trivial, a86540, trivial, trivial⟩

theorem a86542 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86542 ⟨trivial, a86541, trivial⟩

theorem a86543 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2163.g86543 ⟨trivial, a86542, trivial, trivial, trivial, trivial⟩

theorem a86544 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2163.g86544 ⟨a86543, a86538, trivial⟩

theorem a86545 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2163.g86545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86546 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2163.g86546 ⟨a86545, trivial, trivial, trivial, trivial⟩

theorem a86547 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2163.g86547 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86548 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86548 ⟨trivial, a86547, trivial⟩

theorem a86549 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2163.g86549 ⟨trivial, a86548, trivial, trivial, trivial, trivial⟩

theorem a86550 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86550 ⟨trivial, a86549, trivial⟩

theorem a86551 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86551 ⟨trivial, a86550, trivial⟩

theorem a86552 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2163.g86552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86553 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2163.g86553 ⟨a86552, trivial, trivial, trivial, trivial⟩

theorem a86554 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86554 ⟨trivial, a86553, trivial⟩

theorem a86555 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2163.g86555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86556 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2163.g86556 ⟨a86555, a86554, a86551, trivial, trivial, trivial, trivial, a86546, trivial⟩

theorem a86557 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2163.g86557 ⟨a86556, trivial, trivial⟩

theorem a86558 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2163.g86558 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86559 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2163.g86559 ⟨trivial, a86558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
