module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2284
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2285
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2286
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2287
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0570

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a91360 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91360 ⟨trivial, a91359, trivial⟩

theorem a91361 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91361 ⟨trivial, a91360, trivial⟩

theorem a91362 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2284.g91362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91363 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91363 ⟨trivial, a91362, trivial⟩

theorem a91364 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91364 ⟨trivial, a91363, trivial⟩

theorem a91365 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91365 ⟨trivial, a91364, trivial⟩

theorem a91366 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91366 ⟨trivial, a91365, trivial⟩

theorem a91367 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2284.g91367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91368 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91368 ⟨trivial, a91367, trivial⟩

theorem a91369 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91369 ⟨trivial, a91368, trivial⟩

theorem a91370 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91370 ⟨trivial, a91369, trivial⟩

theorem a91371 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2284.g91371 ⟨trivial, trivial, trivial, trivial, trivial, a91370, trivial⟩

theorem a91372 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2284.g91372 ⟨a91371, a91366, trivial, trivial, a91361, trivial⟩

theorem a91373 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2284.g91373 ⟨a91372, a91354, trivial⟩

theorem a91374 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2284.g91374 ⟨trivial, trivial, trivial⟩

theorem a91375 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91375 ⟨trivial, a91374, trivial⟩

theorem a91376 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91376 ⟨trivial, a91375, trivial⟩

theorem a91377 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2284.g91377 ⟨a91376, trivial⟩

theorem a91378 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2284.g91378 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91379 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2284.g91379 ⟨trivial, trivial, trivial, trivial⟩

theorem a91380 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2284.g91380 ⟨trivial, trivial, trivial, trivial⟩

theorem a91381 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91381 ⟨trivial, a91380, trivial⟩

theorem a91382 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2284.g91382 ⟨trivial, a91381, a91379, trivial⟩

theorem a91383 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2284.g91383 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91384 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2284.g91384 ⟨trivial, trivial, trivial, trivial⟩

theorem a91385 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2284.g91385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91386 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 94 Block2284.g91386 ⟨a91385, trivial, a91384, trivial, trivial, trivial, trivial, a91383, trivial⟩

theorem a91387 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2284.g91387 ⟨a91386, a91382, trivial, a91378, trivial, trivial⟩

theorem a91388 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2284.g91388 ⟨trivial, trivial, trivial, trivial⟩

theorem a91389 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91389 ⟨trivial, a91388, trivial⟩

theorem a91390 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2284.g91390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91391 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2284.g91391 ⟨a91390, a91389, trivial, trivial, trivial, trivial⟩

theorem a91392 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91392 ⟨trivial, a91391, trivial⟩

theorem a91393 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2284.g91393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91394 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2284.g91394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91395 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91395 ⟨trivial, a91394, trivial⟩

theorem a91396 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2284.g91396 ⟨trivial, a91395, trivial, trivial, trivial, trivial, a91393, trivial⟩

theorem a91397 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2284.g91397 ⟨a91396, a91392, trivial, a91387, trivial⟩

theorem a91398 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2284.g91398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91399 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2284.g91399 ⟨trivial, a91398, trivial⟩

theorem a91400 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2285.g91400 ⟨trivial, a91399, trivial, trivial, trivial, trivial⟩

theorem a91401 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2285.g91401 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91402 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2285.g91402 ⟨trivial, a91401, trivial⟩

theorem a91403 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2285.g91403 ⟨trivial, a91402, trivial, trivial, a91400, trivial⟩

theorem a91404 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2285.g91404 ⟨a91403, a91397, trivial⟩

theorem a91405 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2285.g91405 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91406 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2285.g91406 ⟨trivial, a91405, trivial⟩

theorem a91407 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2285.g91407 ⟨trivial, a91406, trivial, trivial, trivial, trivial⟩

theorem a91408 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2285.g91408 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91409 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2285.g91409 ⟨trivial, a91408, trivial⟩

theorem a91410 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2285.g91410 ⟨trivial, a91409, trivial, trivial, trivial, trivial⟩

theorem a91411 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2285.g91411 ⟨trivial, a91410, trivial⟩

theorem a91412 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2285.g91412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91413 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2285.g91413 ⟨a91412, a91411, a91407, trivial⟩

theorem a91414 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2285.g91414 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91415 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2285.g91415 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91416 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2285.g91416 ⟨trivial, a91415, trivial⟩

theorem a91417 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2285.g91417 ⟨trivial, a91416, a91414, trivial⟩

theorem a91418 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2285.g91418 ⟨trivial, a91417, trivial⟩

theorem a91419 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2285.g91419 ⟨trivial, trivial, trivial, trivial⟩

theorem a91420 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2285.g91420 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a91419, trivial⟩

theorem a91421 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2285.g91421 ⟨a91420, a91418, trivial, trivial, trivial, trivial, a91413, trivial⟩

theorem a91422 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2285.g91422 ⟨a91421, trivial, a91404, trivial⟩

theorem a91423 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2285.g91423 ⟨trivial, trivial, trivial, trivial⟩

theorem a91424 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2285.g91424 ⟨trivial, trivial, trivial, trivial⟩

theorem a91425 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2285.g91425 ⟨trivial, a91424, trivial⟩

theorem a91426 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2285.g91426 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91427 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2285.g91427 ⟨a91426, a91425, trivial, a91423, trivial⟩

theorem a91428 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2285.g91428 ⟨trivial, trivial, trivial, trivial⟩

theorem a91429 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2285.g91429 ⟨trivial, trivial, trivial, trivial, a91428, trivial⟩

theorem a91430 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2285.g91430 ⟨a91429, a91427, trivial⟩

theorem a91431 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2285.g91431 ⟨trivial, trivial, trivial⟩

theorem a91432 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2285.g91432 ⟨trivial, trivial, trivial⟩

theorem a91433 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2285.g91433 ⟨trivial, a91432, trivial⟩

theorem a91434 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2285.g91434 ⟨trivial, a91433, trivial, trivial⟩

theorem a91435 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2285.g91435 ⟨trivial, trivial, trivial⟩

theorem a91436 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2285.g91436 ⟨trivial, a91435, trivial⟩

theorem a91437 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2285.g91437 ⟨trivial, a91436, a91434, a91431, trivial⟩

theorem a91438 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2285.g91438 ⟨trivial, trivial, trivial, trivial⟩

theorem a91439 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2285.g91439 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91440 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2286.g91440 ⟨a91439, a91438, trivial, trivial, trivial⟩

theorem a91441 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2286.g91441 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91442 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2286.g91442 ⟨trivial, a91441, trivial⟩

theorem a91443 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2286.g91443 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91444 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2286.g91444 ⟨trivial, trivial, trivial, trivial, trivial, a91443, trivial⟩

theorem a91445 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2286.g91445 ⟨a91444, a91442, trivial, a91440, trivial⟩

theorem a91446 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2286.g91446 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91447 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2286.g91447 ⟨trivial, trivial, trivial, trivial, a91446, trivial⟩

theorem a91448 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2286.g91448 ⟨a91447, a91445, trivial⟩

theorem a91449 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2286.g91449 ⟨trivial, trivial, trivial, trivial⟩

theorem a91450 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2286.g91450 ⟨trivial, a91449, trivial⟩

theorem a91451 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2286.g91451 ⟨trivial, a91450, trivial⟩

theorem a91452 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2286.g91452 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91453 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2286.g91453 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91454 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2286.g91454 ⟨trivial, a91453, trivial⟩

theorem a91455 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2286.g91455 ⟨trivial, a91454, a91452, trivial⟩

theorem a91456 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2286.g91456 ⟨trivial, trivial, trivial, trivial⟩

theorem a91457 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2286.g91457 ⟨trivial, a91456, trivial⟩

theorem a91458 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2286.g91458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91459 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2286.g91459 ⟨a91458, a91457, trivial, trivial, trivial, a91455, trivial⟩

theorem a91460 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2286.g91460 ⟨a91459, a91451, a91448, trivial⟩

theorem a91461 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2286.g91461 ⟨trivial, a91460, trivial⟩

theorem a91462 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2286.g91462 ⟨trivial, trivial, trivial, trivial⟩

theorem a91463 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2286.g91463 ⟨trivial, a91462, trivial, trivial, trivial, trivial, trivial⟩

theorem a91464 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2286.g91464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91465 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2286.g91465 ⟨trivial, a91464, trivial⟩

theorem a91466 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2286.g91466 ⟨trivial, a91465, trivial, trivial, a91463, trivial⟩

theorem a91467 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2286.g91467 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91468 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2286.g91468 ⟨trivial, a91467, trivial⟩

theorem a91469 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2286.g91469 ⟨trivial, a91468, a91466, trivial⟩

theorem a91470 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2286.g91470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91471 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2286.g91471 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91472 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2286.g91472 ⟨trivial, a91471, trivial⟩

theorem a91473 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2286.g91473 ⟨trivial, a91472, a91470, trivial⟩

theorem a91474 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2286.g91474 ⟨trivial, a91473, trivial⟩

theorem a91475 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2286.g91475 ⟨trivial, trivial, trivial, trivial⟩

theorem a91476 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2286.g91476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a91475, trivial⟩

theorem a91477 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2286.g91477 ⟨a91476, a91474, trivial, a91469, trivial⟩

theorem a91478 : GoodAt (mkPar 12 5) tab12 [4, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2286.g91478 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91479 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2286.g91479 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91480 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2287.g91480 ⟨trivial, trivial, trivial, trivial, a91479, trivial⟩

theorem a91481 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2287.g91481 ⟨trivial, trivial, a91480, trivial⟩

theorem a91482 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2287.g91482 ⟨trivial, trivial, trivial, trivial⟩

theorem a91483 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2287.g91483 ⟨trivial, a91482, trivial⟩

theorem a91484 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2287.g91484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91485 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2287.g91485 ⟨a91484, a91483, trivial, a91481, trivial⟩

theorem a91486 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2287.g91486 ⟨trivial, a91485, trivial⟩

theorem a91487 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2287.g91487 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91488 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2287.g91488 ⟨trivial, trivial, a91487, trivial⟩

theorem a91489 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2287.g91489 ⟨trivial, trivial, trivial, a91488, trivial⟩

theorem a91490 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2287.g91490 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91491 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2287.g91491 ⟨a91490, trivial⟩

theorem a91492 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block2287.g91492 ⟨a91491, trivial, trivial, trivial, trivial, trivial, trivial, a91489, trivial⟩

theorem a91493 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block2287.g91493 ⟨a91492, a91486, trivial, trivial, a91478, trivial, trivial, trivial, a91477, trivial⟩

theorem a91494 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2287.g91494 ⟨a91493, a91461, trivial, a91437, a91430, trivial, trivial, a91422, trivial⟩

theorem a91495 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2287.g91495 ⟨a91494, a91377, a91373, trivial, trivial⟩

theorem a91496 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2287.g91496 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91497 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2287.g91497 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91498 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2287.g91498 ⟨trivial, a91497, trivial⟩

theorem a91499 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2287.g91499 ⟨trivial, a91498, a91496, trivial⟩

theorem a91500 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2287.g91500 ⟨a91499, trivial, trivial⟩

theorem a91501 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2287.g91501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91502 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2287.g91502 ⟨trivial, a91501, trivial⟩

theorem a91503 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2287.g91503 ⟨trivial, a91502, trivial⟩

theorem a91504 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2287.g91504 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91505 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2287.g91505 ⟨trivial, a91504, trivial⟩

theorem a91506 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2287.g91506 ⟨trivial, a91505, a91503, trivial⟩

theorem a91507 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2287.g91507 ⟨a91506, a91500, trivial⟩

theorem a91508 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2287.g91508 ⟨trivial, trivial, trivial⟩

theorem a91509 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2287.g91509 ⟨trivial, trivial, a91508, trivial⟩

theorem a91510 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2287.g91510 ⟨trivial, trivial, trivial⟩

theorem a91511 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2287.g91511 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91512 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2287.g91512 ⟨a91511, a91510, a91509, trivial⟩

theorem a91513 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2287.g91513 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91514 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2287.g91514 ⟨a91513, trivial, trivial, trivial, trivial⟩

theorem a91515 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2287.g91515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91516 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2287.g91516 ⟨a91515, trivial, trivial, trivial, trivial, trivial⟩

theorem a91517 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2287.g91517 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91518 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2287.g91518 ⟨a91517, trivial, trivial, trivial, a91516, trivial⟩

theorem a91519 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2287.g91519 ⟨a91518, a91514, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
