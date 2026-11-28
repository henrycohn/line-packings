module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1060
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1061
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1062
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1063
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0264

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a42400 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1060.g42400 ⟨trivial, a42399, trivial⟩

theorem a42401 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1060.g42401 ⟨trivial, a42400, trivial⟩

theorem a42402 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1060.g42402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42403 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1060.g42403 ⟨a42402, trivial, trivial⟩

theorem a42404 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1060.g42404 ⟨trivial, a42403, trivial⟩

theorem a42405 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1060.g42405 ⟨trivial, trivial, trivial, trivial⟩

theorem a42406 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1060.g42406 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a42405, trivial⟩

theorem a42407 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1060.g42407 ⟨a42406, a42404, a42401, trivial, trivial, a42398, trivial⟩

theorem a42408 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1060.g42408 ⟨a42407, trivial, trivial⟩

theorem a42409 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1060.g42409 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42410 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1060.g42410 ⟨a42409, trivial, trivial⟩

theorem a42411 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1060.g42411 ⟨trivial, a42410, trivial⟩

theorem a42412 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1060.g42412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42413 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1060.g42413 ⟨a42412, a42411, trivial, trivial⟩

theorem a42414 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1060.g42414 ⟨trivial, trivial, trivial⟩

theorem a42415 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1060.g42415 ⟨trivial, a42414, trivial⟩

theorem a42416 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1060.g42416 ⟨trivial, a42415, trivial, trivial⟩

theorem a42417 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1060.g42417 ⟨trivial, a42416, trivial⟩

theorem a42418 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1060.g42418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42419 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1060.g42419 ⟨a42418, a42417, trivial, trivial, a42413, trivial⟩

theorem a42420 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1060.g42420 ⟨a42419, a42408, trivial⟩

theorem a42421 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1060.g42421 ⟨trivial, a42420, trivial⟩

theorem a42422 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1060.g42422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42423 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1060.g42423 ⟨a42422, trivial, trivial⟩

theorem a42424 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1060.g42424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42425 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1060.g42425 ⟨a42424, trivial, a42423, trivial⟩

theorem a42426 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1060.g42426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42427 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1060.g42427 ⟨a42426, trivial, trivial⟩

theorem a42428 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1060.g42428 ⟨trivial, a42427, trivial⟩

theorem a42429 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1060.g42429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42430 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1060.g42430 ⟨a42429, a42428, trivial, trivial⟩

theorem a42431 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1060.g42431 ⟨trivial, trivial, trivial, trivial⟩

theorem a42432 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1060.g42432 ⟨trivial, a42431, trivial⟩

theorem a42433 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1060.g42433 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42434 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1060.g42434 ⟨a42433, a42432, a42430, trivial⟩

theorem a42435 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1060.g42435 ⟨trivial, a42434, trivial⟩

theorem a42436 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1060.g42436 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42437 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1060.g42437 ⟨trivial, a42436, trivial⟩

theorem a42438 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1060.g42438 ⟨trivial, a42437, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42439 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1060.g42439 ⟨a42438, a42435, trivial, trivial, trivial, a42425, trivial⟩

theorem a42440 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1061.g42440 ⟨a42439, a42421, a42396, trivial⟩

theorem a42441 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1061.g42441 ⟨trivial, trivial, trivial, trivial⟩

theorem a42442 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1061.g42442 ⟨a42441, trivial⟩

theorem a42443 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1061.g42443 ⟨a42442, a42440, trivial⟩

theorem a42444 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1061.g42444 ⟨trivial, trivial, trivial⟩

theorem a42445 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1061.g42445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42446 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1061.g42446 ⟨a42445, trivial, trivial⟩

theorem a42447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1061.g42447 ⟨trivial, a42446, trivial⟩

theorem a42448 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1061.g42448 ⟨trivial, a42447, trivial⟩

theorem a42449 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1061.g42449 ⟨trivial, trivial, trivial⟩

theorem a42450 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1061.g42450 ⟨trivial, a42449, trivial, trivial, trivial, trivial, trivial⟩

theorem a42451 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1061.g42451 ⟨a42450, a42448, a42444, trivial⟩

theorem a42452 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1061.g42452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42453 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1061.g42453 ⟨a42452, trivial, trivial, trivial⟩

theorem a42454 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1061.g42454 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42455 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1061.g42455 ⟨trivial, a42454, trivial⟩

theorem a42456 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1061.g42456 ⟨trivial, a42455, trivial, trivial, trivial, trivial⟩

theorem a42457 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1061.g42457 ⟨a42456, trivial, a42453, trivial⟩

theorem a42458 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1061.g42458 ⟨trivial, trivial, trivial, trivial⟩

theorem a42459 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1061.g42459 ⟨trivial, trivial, trivial, trivial⟩

theorem a42460 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1061.g42460 ⟨trivial, a42459, trivial⟩

theorem a42461 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1061.g42461 ⟨trivial, a42460, trivial, trivial⟩

theorem a42462 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1061.g42462 ⟨trivial, trivial, trivial, trivial⟩

theorem a42463 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1061.g42463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a42462, trivial⟩

theorem a42464 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1061.g42464 ⟨a42463, a42461, trivial, trivial⟩

theorem a42465 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1061.g42465 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42466 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1061.g42466 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42467 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1061.g42467 ⟨trivial, a42466, trivial⟩

theorem a42468 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1061.g42468 ⟨trivial, a42467, trivial, trivial, trivial, a42465, trivial⟩

theorem a42469 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1061.g42469 ⟨a42468, trivial, a42464, trivial⟩

theorem a42470 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1061.g42470 ⟨trivial, a42469, trivial⟩

theorem a42471 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1061.g42471 ⟨trivial, trivial, trivial, trivial⟩

theorem a42472 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1061.g42472 ⟨trivial, trivial, trivial, a42471, trivial⟩

theorem a42473 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1061.g42473 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42474 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1061.g42474 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42475 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1061.g42475 ⟨trivial, a42474, trivial⟩

theorem a42476 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1061.g42476 ⟨trivial, a42475, trivial, a42473, trivial⟩

theorem a42477 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1061.g42477 ⟨trivial, a42476, trivial⟩

theorem a42478 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1061.g42478 ⟨trivial, a42477, trivial, trivial, trivial, trivial, a42472, trivial⟩

theorem a42479 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1061.g42479 ⟨a42478, a42470, a42458, a42457, trivial⟩

theorem a42480 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1062.g42480 ⟨a42479, trivial⟩

theorem a42481 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1062.g42481 ⟨trivial, trivial, trivial, trivial⟩

theorem a42482 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1062.g42482 ⟨trivial, trivial, a42481, trivial⟩

theorem a42483 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1062.g42483 ⟨trivial, a42482, trivial⟩

theorem a42484 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1062.g42484 ⟨trivial, a42483, trivial, trivial, trivial⟩

theorem a42485 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1062.g42485 ⟨a42484, trivial⟩

theorem a42486 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1062.g42486 ⟨a42485, a42480, trivial, trivial, a42451, trivial⟩

theorem a42487 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1062.g42487 ⟨a42486, a42443, trivial, a42383, trivial⟩

theorem a42488 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1062.g42488 ⟨a42487, trivial, trivial⟩

theorem a42489 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1062.g42489 ⟨a42488, trivial, trivial⟩

theorem a42490 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1062.g42490 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42491 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1062.g42491 ⟨a42490, trivial, trivial, trivial⟩

theorem a42492 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1062.g42492 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42493 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1062.g42493 ⟨a42492, trivial, trivial⟩

theorem a42494 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1062.g42494 ⟨trivial, a42493, trivial⟩

theorem a42495 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1062.g42495 ⟨trivial, trivial, trivial, trivial⟩

theorem a42496 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1062.g42496 ⟨trivial, a42495, trivial⟩

theorem a42497 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1062.g42497 ⟨trivial, a42496, trivial⟩

theorem a42498 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1062.g42498 ⟨trivial, a42497, trivial, trivial, trivial, trivial⟩

theorem a42499 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1062.g42499 ⟨a42498, a42494, trivial⟩

theorem a42500 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1062.g42500 ⟨trivial, a42499, trivial⟩

theorem a42501 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1062.g42501 ⟨trivial, trivial, trivial⟩

theorem a42502 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1062.g42502 ⟨trivial, a42501, trivial⟩

theorem a42503 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1062.g42503 ⟨trivial, a42502, trivial, trivial⟩

theorem a42504 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1062.g42504 ⟨trivial, a42503, trivial⟩

theorem a42505 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1062.g42505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42506 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 63 Block1062.g42506 ⟨a42505, a42504, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42507 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1062.g42507 ⟨a42506, a42500, trivial, trivial, a42491, trivial⟩

theorem a42508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1062.g42508 ⟨a42507, trivial, trivial⟩

theorem a42509 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1062.g42509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42510 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1062.g42510 ⟨a42509, trivial, trivial, trivial⟩

theorem a42511 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1062.g42511 ⟨a42510, trivial, trivial⟩

theorem a42512 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1062.g42512 ⟨trivial, a42511, trivial⟩

theorem a42513 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1062.g42513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42514 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1062.g42514 ⟨a42513, trivial, trivial, trivial, trivial, trivial⟩

theorem a42515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1062.g42515 ⟨a42514, a42512, trivial⟩

theorem a42516 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1062.g42516 ⟨trivial, a42515, trivial⟩

theorem a42517 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1062.g42517 ⟨trivial, trivial, trivial, trivial⟩

theorem a42518 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1062.g42518 ⟨trivial, a42517, trivial⟩

theorem a42519 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1062.g42519 ⟨trivial, a42518, trivial, trivial, trivial, trivial, trivial⟩

theorem a42520 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1063.g42520 ⟨a42519, a42516, trivial, trivial⟩

theorem a42521 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1063.g42521 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42522 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1063.g42522 ⟨a42521, trivial, trivial, trivial, trivial⟩

theorem a42523 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1063.g42523 ⟨a42522, trivial, trivial⟩

theorem a42524 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1063.g42524 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42525 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1063.g42525 ⟨a42524, a42523, trivial⟩

theorem a42526 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1063.g42526 ⟨trivial, trivial, trivial, trivial⟩

theorem a42527 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1063.g42527 ⟨trivial, trivial, trivial⟩

theorem a42528 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1063.g42528 ⟨trivial, a42527, trivial⟩

theorem a42529 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1063.g42529 ⟨trivial, a42528, trivial⟩

theorem a42530 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1063.g42530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42531 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 22 Block1063.g42531 ⟨a42530, trivial, a42529, trivial, trivial, a42526, trivial⟩

theorem a42532 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1063.g42532 ⟨a42531, trivial, a42525, trivial⟩

theorem a42533 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1063.g42533 ⟨trivial, a42532, trivial⟩

theorem a42534 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1063.g42534 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42535 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1063.g42535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42536 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1063.g42536 ⟨a42535, trivial, trivial, trivial, trivial⟩

theorem a42537 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1063.g42537 ⟨trivial, a42536, trivial⟩

theorem a42538 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1063.g42538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42539 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1063.g42539 ⟨a42538, a42537, trivial, trivial, trivial, a42534, trivial⟩

theorem a42540 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1063.g42540 ⟨a42539, a42533, trivial, trivial⟩

theorem a42541 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1063.g42541 ⟨trivial, a42540, trivial⟩

theorem a42542 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1063.g42542 ⟨trivial, trivial, trivial, trivial⟩

theorem a42543 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1063.g42543 ⟨trivial, a42542, trivial⟩

theorem a42544 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1063.g42544 ⟨trivial, a42543, trivial, trivial, trivial⟩

theorem a42545 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1063.g42545 ⟨trivial, trivial, trivial⟩

theorem a42546 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1063.g42546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42547 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1063.g42547 ⟨a42546, trivial, trivial, a42545, trivial⟩

theorem a42548 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1063.g42548 ⟨trivial, a42547, trivial⟩

theorem a42549 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1063.g42549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42550 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1063.g42550 ⟨a42549, a42548, trivial, trivial, trivial⟩

theorem a42551 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1063.g42551 ⟨trivial, a42550, trivial⟩

theorem a42552 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1063.g42552 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42553 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1063.g42553 ⟨trivial, a42552, trivial⟩

theorem a42554 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1063.g42554 ⟨trivial, a42553, trivial, trivial, trivial, trivial⟩

theorem a42555 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1063.g42555 ⟨a42554, trivial⟩

theorem a42556 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1063.g42556 ⟨trivial, a42555, trivial, trivial, trivial, trivial, trivial⟩

theorem a42557 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1063.g42557 ⟨a42556, a42551, trivial, trivial, trivial, a42544, trivial⟩

theorem a42558 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1063.g42558 ⟨a42557, a42541, trivial, trivial, a42520, trivial⟩

theorem a42559 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1063.g42559 ⟨a42558, trivial, trivial, a42508, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
