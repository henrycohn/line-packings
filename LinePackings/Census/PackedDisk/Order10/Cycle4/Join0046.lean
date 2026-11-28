module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0184
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0185
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0186
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0187
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0044
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0045

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a7360 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0184.g7360 ⟨trivial, a7359, trivial⟩

theorem a7361 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0184.g7361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7362 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0184.g7362 ⟨a7361, a7360, a7358, trivial, trivial, trivial, trivial, a7357, trivial⟩

theorem a7363 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 1 Block0184.g7363 ⟨a7362, a7356, a7351, a7345, trivial, trivial⟩

theorem a7364 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0184.g7364 ⟨trivial, trivial, trivial⟩

theorem a7365 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0184.g7365 ⟨a7364, a7363, trivial⟩

theorem a7366 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0184.g7366 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7367 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0184.g7367 ⟨trivial, a7366, trivial⟩

theorem a7368 : GoodAt (mkPar 10 4) tab10 [5, 0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0184.g7368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7369 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0184.g7369 ⟨a7368, a7367, trivial, trivial, trivial, trivial, trivial⟩

theorem a7370 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0184.g7370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7371 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0184.g7371 ⟨trivial, a7370, trivial⟩

theorem a7372 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0184.g7372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7373 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0184.g7373 ⟨a7372, a7371, trivial, trivial, trivial, trivial, trivial⟩

theorem a7374 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0184.g7374 ⟨trivial, a7373, trivial⟩

theorem a7375 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0184.g7375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7376 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0184.g7376 ⟨a7375, a7374, trivial, trivial, trivial, trivial, a7369, trivial⟩

theorem a7377 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0184.g7377 ⟨a7376, a7365, a7344, a7341, trivial⟩

theorem a7378 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0184.g7378 ⟨a7377, trivial⟩

theorem a7379 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0184.g7379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7380 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0184.g7380 ⟨trivial, a7379, trivial⟩

theorem a7381 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0184.g7381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7382 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0184.g7382 ⟨a7381, a7380, trivial, trivial, trivial, trivial⟩

theorem a7383 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0184.g7383 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7384 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0184.g7384 ⟨trivial, a7383, trivial⟩

theorem a7385 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0184.g7385 ⟨trivial, a7384, trivial⟩

theorem a7386 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0184.g7386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7387 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0184.g7387 ⟨trivial, a7386, trivial⟩

theorem a7388 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block0184.g7388 ⟨trivial, a7387, a7385, trivial, trivial, trivial⟩

theorem a7389 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0184.g7389 ⟨trivial, a7388, trivial⟩

theorem a7390 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0184.g7390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7391 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0184.g7391 ⟨a7390, a7389, trivial, a7382, trivial⟩

theorem a7392 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0184.g7392 ⟨a7391, trivial⟩

theorem a7393 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0184.g7393 ⟨a7392, a7378, a7328, trivial⟩

theorem a7394 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0184.g7394 ⟨a7393, a7282, a7132, trivial⟩

theorem a7395 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0184.g7395 ⟨a7394, trivial⟩

theorem a7396 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0184.g7396 ⟨a7395, trivial⟩

theorem a7397 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0184.g7397 ⟨trivial, trivial, trivial, trivial⟩

theorem a7398 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0184.g7398 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7399 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0184.g7399 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7400 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0185.g7400 ⟨a7399, trivial, trivial, trivial, a7398, trivial⟩

theorem a7401 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0185.g7401 ⟨a7400, trivial, a7397, trivial⟩

theorem a7402 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0185.g7402 ⟨trivial, a7401, trivial⟩

theorem a7403 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0185.g7403 ⟨trivial, trivial, trivial, trivial⟩

theorem a7404 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0185.g7404 ⟨trivial, trivial, a7403, trivial⟩

theorem a7405 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0185.g7405 ⟨a7404, a7402, trivial⟩

theorem a7406 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0185.g7406 ⟨trivial, trivial, trivial⟩

theorem a7407 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0185.g7407 ⟨trivial, trivial, trivial⟩

theorem a7408 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0185.g7408 ⟨trivial, trivial, trivial, trivial, a7407, trivial⟩

theorem a7409 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0185.g7409 ⟨a7408, a7406, trivial, trivial, trivial⟩

theorem a7410 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0185.g7410 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7411 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0185.g7411 ⟨a7410, trivial, trivial, trivial, trivial⟩

theorem a7412 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0185.g7412 ⟨trivial, a7411, trivial⟩

theorem a7413 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0185.g7413 ⟨trivial, trivial, trivial⟩

theorem a7414 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0185.g7414 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7415 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0185.g7415 ⟨a7414, a7413, trivial, trivial, trivial, trivial⟩

theorem a7416 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0185.g7416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7417 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0185.g7417 ⟨trivial, a7416, trivial⟩

theorem a7418 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0185.g7418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7419 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0185.g7419 ⟨trivial, trivial, trivial, trivial, trivial, a7418, trivial⟩

theorem a7420 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0185.g7420 ⟨a7419, a7417, trivial, trivial, trivial, a7415, trivial⟩

theorem a7421 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0185.g7421 ⟨a7420, a7412, a7409, trivial⟩

theorem a7422 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0185.g7422 ⟨trivial, trivial, trivial⟩

theorem a7423 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0185.g7423 ⟨trivial, a7422, trivial⟩

theorem a7424 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0185.g7424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7425 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0185.g7425 ⟨a7424, a7423, trivial, trivial, trivial, trivial⟩

theorem a7426 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0185.g7426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7427 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0185.g7427 ⟨a7426, trivial, trivial, trivial, trivial, trivial⟩

theorem a7428 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0185.g7428 ⟨trivial, a7427, trivial⟩

theorem a7429 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0185.g7429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7430 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0185.g7430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a7429, trivial⟩

theorem a7431 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0185.g7431 ⟨a7430, a7428, trivial, a7425, trivial⟩

theorem a7432 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0185.g7432 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7433 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0185.g7433 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7434 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0185.g7434 ⟨trivial, a7433, trivial⟩

theorem a7435 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0185.g7435 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7436 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0185.g7436 ⟨a7435, a7434, trivial, a7432, trivial⟩

theorem a7437 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0185.g7437 ⟨trivial, a7436, trivial⟩

theorem a7438 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0185.g7438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7439 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0185.g7439 ⟨trivial, trivial, trivial⟩

theorem a7440 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0186.g7440 ⟨trivial, a7439, trivial, trivial, a7438, trivial⟩

theorem a7441 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0186.g7441 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7442 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0186.g7442 ⟨trivial, a7441, trivial⟩

theorem a7443 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0186.g7443 ⟨trivial, a7442, trivial, trivial, trivial, trivial, a7440, trivial⟩

theorem a7444 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0186.g7444 ⟨a7443, a7437, trivial, trivial, trivial, a7431, trivial⟩

theorem a7445 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0186.g7445 ⟨a7444, trivial, a7421, trivial⟩

theorem a7446 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0186.g7446 ⟨trivial, trivial, trivial, trivial⟩

theorem a7447 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0186.g7447 ⟨trivial, trivial, a7446, trivial⟩

theorem a7448 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0186.g7448 ⟨trivial, a7447, trivial⟩

theorem a7449 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0186.g7449 ⟨a7448, a7445, trivial⟩

theorem a7450 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0186.g7450 ⟨trivial, trivial, trivial, trivial⟩

theorem a7451 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0186.g7451 ⟨trivial, a7450, trivial⟩

theorem a7452 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0186.g7452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7453 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0186.g7453 ⟨a7452, a7451, trivial, trivial, trivial, trivial⟩

theorem a7454 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0186.g7454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7455 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0186.g7455 ⟨a7454, trivial, trivial, trivial, trivial, trivial⟩

theorem a7456 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0186.g7456 ⟨trivial, a7455, trivial⟩

theorem a7457 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0186.g7457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7458 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0186.g7458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7457, trivial⟩

theorem a7459 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0186.g7459 ⟨a7458, a7456, a7453, trivial⟩

theorem a7460 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0186.g7460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7461 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0186.g7461 ⟨trivial, a7460, trivial⟩

theorem a7462 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0186.g7462 ⟨trivial, a7461, trivial, trivial, trivial⟩

theorem a7463 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0186.g7463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7464 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0186.g7464 ⟨trivial, a7463, trivial⟩

theorem a7465 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0186.g7465 ⟨trivial, a7464, trivial, trivial, trivial, a7462, trivial⟩

theorem a7466 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0186.g7466 ⟨a7465, trivial, a7459, trivial⟩

theorem a7467 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0186.g7467 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7468 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0186.g7468 ⟨a7467, trivial, trivial, trivial, trivial⟩

theorem a7469 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0186.g7469 ⟨a7468, trivial⟩

theorem a7470 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0186.g7470 ⟨trivial, a7469, trivial⟩

theorem a7471 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0186.g7471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7472 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0186.g7472 ⟨a7471, trivial, trivial, trivial, trivial, trivial⟩

theorem a7473 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0186.g7473 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7474 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0186.g7474 ⟨trivial, a7473, trivial⟩

theorem a7475 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0186.g7475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7476 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0186.g7476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7475, trivial⟩

theorem a7477 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0186.g7477 ⟨a7476, a7474, trivial, a7472, trivial⟩

theorem a7478 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0186.g7478 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7479 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0186.g7479 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7480 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0187.g7480 ⟨trivial, a7479, trivial⟩

theorem a7481 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0187.g7481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7482 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0187.g7482 ⟨a7481, a7480, trivial, a7478, trivial⟩

theorem a7483 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0187.g7483 ⟨trivial, a7482, trivial⟩

theorem a7484 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0187.g7484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7485 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0187.g7485 ⟨trivial, trivial, trivial, trivial, a7484, trivial⟩

theorem a7486 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0187.g7486 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7487 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0187.g7487 ⟨trivial, a7486, trivial⟩

theorem a7488 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0187.g7488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7489 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0187.g7489 ⟨a7488, a7487, trivial, trivial, trivial, trivial, a7485, trivial⟩

theorem a7490 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0187.g7490 ⟨a7489, a7483, trivial, a7477, trivial⟩

theorem a7491 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0187.g7491 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7492 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0187.g7492 ⟨a7491, trivial⟩

theorem a7493 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0187.g7493 ⟨a7492, a7490, trivial⟩

theorem a7494 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0187.g7494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7495 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0187.g7495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7496 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0187.g7496 ⟨trivial, a7495, trivial⟩

theorem a7497 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0187.g7497 ⟨trivial, a7496, trivial, a7494, trivial⟩

theorem a7498 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0187.g7498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7499 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0187.g7499 ⟨trivial, a7498, trivial⟩

theorem a7500 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0187.g7500 ⟨trivial, a7499, trivial, a7497, trivial⟩

theorem a7501 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0187.g7501 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7502 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0187.g7502 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7503 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0187.g7503 ⟨trivial, a7502, trivial⟩

theorem a7504 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0187.g7504 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7505 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0187.g7505 ⟨a7504, a7503, trivial, trivial, a7501, trivial⟩

theorem a7506 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0187.g7506 ⟨a7505, trivial⟩

theorem a7507 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0187.g7507 ⟨trivial, a7506, trivial, a7500, trivial⟩

theorem a7508 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0187.g7508 ⟨a7507, a7493, a7470, a7466, trivial⟩

theorem a7509 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0187.g7509 ⟨a7508, a7449, a7405, trivial⟩

theorem a7510 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0187.g7510 ⟨a7509, trivial⟩

theorem a7511 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0187.g7511 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7512 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0187.g7512 ⟨a7511, trivial, trivial, trivial, trivial⟩

theorem a7513 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0187.g7513 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7514 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0187.g7514 ⟨trivial, a7513, trivial⟩

theorem a7515 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0187.g7515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7516 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0187.g7516 ⟨a7515, a7514, a7512, trivial⟩

theorem a7517 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0187.g7517 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7518 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0187.g7518 ⟨a7517, trivial, a7516, trivial⟩

theorem a7519 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0187.g7519 ⟨trivial, a7518, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
