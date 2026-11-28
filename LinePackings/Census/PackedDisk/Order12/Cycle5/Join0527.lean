module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2108
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2109
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2110
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2111
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0526

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a84320 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2108.g84320 ⟨trivial, a84319, trivial⟩

theorem a84321 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2108.g84321 ⟨trivial, a84320, trivial⟩

theorem a84322 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2108.g84322 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84323 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2108.g84323 ⟨a84322, a84321, trivial, trivial⟩

theorem a84324 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2108.g84324 ⟨trivial, a84323, trivial⟩

theorem a84325 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2108.g84325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84326 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2108.g84326 ⟨a84325, a84324, trivial, trivial, trivial, trivial, a84318, trivial⟩

theorem a84327 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2108.g84327 ⟨a84326, a84313, a84301, trivial⟩

theorem a84328 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2108.g84328 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84329 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2108.g84329 ⟨a84328, trivial, trivial⟩

theorem a84330 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2108.g84330 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84331 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2108.g84331 ⟨a84330, a84329, trivial⟩

theorem a84332 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2108.g84332 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84333 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2108.g84333 ⟨a84332, trivial, trivial⟩

theorem a84334 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2108.g84334 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84335 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2108.g84335 ⟨a84334, a84333, trivial⟩

theorem a84336 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2108.g84336 ⟨trivial, a84335, trivial⟩

theorem a84337 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2108.g84337 ⟨trivial, a84336, trivial, a84331, trivial⟩

theorem a84338 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2108.g84338 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84339 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2108.g84339 ⟨a84338, trivial, trivial, trivial⟩

theorem a84340 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2108.g84340 ⟨trivial, trivial, a84339, trivial⟩

theorem a84341 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2108.g84341 ⟨trivial, trivial, a84340, trivial⟩

theorem a84342 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2108.g84342 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2108.g84343 ⟨a84342, a84341, trivial⟩

theorem a84344 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2108.g84344 ⟨trivial, a84343, trivial⟩

theorem a84345 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2108.g84345 ⟨trivial, trivial, trivial, trivial⟩

theorem a84346 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2108.g84346 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84347 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2108.g84347 ⟨a84346, a84345, trivial⟩

theorem a84348 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2108.g84348 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84349 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2108.g84349 ⟨a84348, a84347, trivial⟩

theorem a84350 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2108.g84350 ⟨trivial, a84349, trivial⟩

theorem a84351 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2108.g84351 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84352 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2108.g84352 ⟨trivial, trivial, trivial, a84351, trivial⟩

theorem a84353 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2108.g84353 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84354 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2108.g84354 ⟨trivial, trivial, trivial, trivial⟩

theorem a84355 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2108.g84355 ⟨trivial, trivial, a84354, trivial⟩

theorem a84356 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2108.g84356 ⟨trivial, a84355, trivial⟩

theorem a84357 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2108.g84357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84358 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 39 Block2108.g84358 ⟨a84357, a84356, trivial, a84353, a84352, trivial, trivial, trivial, trivial⟩

theorem a84359 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2108.g84359 ⟨a84358, a84350, trivial, trivial, a84344, trivial⟩

theorem a84360 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2109.g84360 ⟨a84359, trivial, trivial⟩

theorem a84361 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2109.g84361 ⟨trivial, trivial, trivial⟩

theorem a84362 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2109.g84362 ⟨trivial, trivial, a84361, trivial⟩

theorem a84363 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2109.g84363 ⟨trivial, trivial, trivial, trivial⟩

theorem a84364 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84364 ⟨trivial, a84363, trivial⟩

theorem a84365 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84365 ⟨trivial, a84364, trivial⟩

theorem a84366 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84366 ⟨trivial, a84365, trivial⟩

theorem a84367 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2109.g84367 ⟨trivial, trivial, trivial, trivial⟩

theorem a84368 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2109.g84368 ⟨trivial, trivial, trivial, trivial⟩

theorem a84369 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2109.g84369 ⟨trivial, trivial, trivial, trivial⟩

theorem a84370 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84370 ⟨trivial, a84369, trivial⟩

theorem a84371 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2109.g84371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84372 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 79 Block2109.g84372 ⟨a84371, a84370, trivial, a84368, a84367, trivial, trivial, trivial, trivial, trivial⟩

theorem a84373 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2109.g84373 ⟨a84372, a84366, trivial, trivial, a84362, trivial⟩

theorem a84374 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2109.g84374 ⟨a84373, trivial, trivial⟩

theorem a84375 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84375 ⟨trivial, a84374, trivial⟩

theorem a84376 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2109.g84376 ⟨trivial, trivial, trivial⟩

theorem a84377 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84377 ⟨trivial, a84376, trivial⟩

theorem a84378 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84378 ⟨trivial, a84377, trivial⟩

theorem a84379 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2109.g84379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84380 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2109.g84380 ⟨a84379, a84378, trivial, trivial⟩

theorem a84381 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2109.g84381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84382 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2109.g84382 ⟨a84381, trivial, trivial⟩

theorem a84383 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2109.g84383 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84384 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2109.g84384 ⟨a84383, a84382, trivial⟩

theorem a84385 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84385 ⟨trivial, a84384, trivial⟩

theorem a84386 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2109.g84386 ⟨trivial, trivial, trivial, trivial⟩

theorem a84387 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84387 ⟨trivial, a84386, trivial⟩

theorem a84388 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2109.g84388 ⟨trivial, a84387, trivial, trivial, trivial, trivial, trivial⟩

theorem a84389 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2109.g84389 ⟨a84388, a84385, trivial, trivial⟩

theorem a84390 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84390 ⟨trivial, a84389, trivial⟩

theorem a84391 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2109.g84391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84392 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2109.g84392 ⟨a84391, a84390, trivial, trivial, trivial, a84380, trivial⟩

theorem a84393 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2109.g84393 ⟨a84392, a84375, a84360, trivial⟩

theorem a84394 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2109.g84394 ⟨trivial, trivial, trivial, trivial⟩

theorem a84395 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84395 ⟨trivial, a84394, trivial⟩

theorem a84396 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2109.g84396 ⟨a84395, a84393, trivial⟩

theorem a84397 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2109.g84397 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84398 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2109.g84398 ⟨a84397, trivial⟩

theorem a84399 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2109.g84399 ⟨trivial, a84398, trivial⟩

theorem a84400 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2110.g84400 ⟨trivial, a84399, trivial, trivial, trivial⟩

theorem a84401 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2110.g84401 ⟨trivial, trivial, a84400, trivial⟩

theorem a84402 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2110.g84402 ⟨trivial, trivial, trivial⟩

theorem a84403 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2110.g84403 ⟨trivial, a84402, a84401, trivial⟩

theorem a84404 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84404 ⟨trivial, a84403, trivial⟩

theorem a84405 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2110.g84405 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84406 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2110.g84406 ⟨a84405, a84404, trivial⟩

theorem a84407 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84407 ⟨trivial, a84406, trivial⟩

theorem a84408 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2110.g84408 ⟨trivial, trivial, trivial⟩

theorem a84409 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2110.g84409 ⟨trivial, trivial, trivial, trivial⟩

theorem a84410 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84410 ⟨trivial, a84409, trivial⟩

theorem a84411 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2110.g84411 ⟨trivial, a84410, trivial, trivial, trivial, a84408, trivial⟩

theorem a84412 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2110.g84412 ⟨a84411, a84407, trivial, trivial⟩

theorem a84413 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2110.g84413 ⟨trivial, trivial, trivial⟩

theorem a84414 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2110.g84414 ⟨trivial, a84413, trivial, trivial⟩

theorem a84415 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84415 ⟨trivial, a84414, trivial⟩

theorem a84416 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84416 ⟨trivial, a84415, trivial⟩

theorem a84417 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84417 ⟨trivial, a84416, trivial⟩

theorem a84418 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2110.g84418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84419 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2110.g84419 ⟨a84418, a84417, trivial, trivial⟩

theorem a84420 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84420 ⟨trivial, a84419, trivial⟩

theorem a84421 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2110.g84421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84422 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2110.g84422 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84423 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84423 ⟨trivial, a84422, trivial⟩

theorem a84424 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2110.g84424 ⟨trivial, a84423, trivial, trivial, trivial, trivial, trivial, a84421, trivial⟩

theorem a84425 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2110.g84425 ⟨a84424, a84420, trivial, a84412, trivial⟩

theorem a84426 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2110.g84426 ⟨trivial, trivial, trivial, trivial⟩

theorem a84427 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84427 ⟨trivial, a84426, trivial⟩

theorem a84428 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2110.g84428 ⟨trivial, trivial, trivial, trivial⟩

theorem a84429 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84429 ⟨trivial, a84428, trivial⟩

theorem a84430 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84430 ⟨trivial, a84429, trivial⟩

theorem a84431 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2110.g84431 ⟨trivial, a84430, trivial, a84427, trivial⟩

theorem a84432 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2110.g84432 ⟨trivial, trivial, trivial, trivial⟩

theorem a84433 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84433 ⟨trivial, a84432, trivial⟩

theorem a84434 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2110.g84434 ⟨trivial, a84433, trivial⟩

theorem a84435 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2110.g84435 ⟨trivial, a84434, trivial, a84431, trivial⟩

theorem a84436 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2110.g84436 ⟨trivial, trivial, trivial, trivial⟩

theorem a84437 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2110.g84437 ⟨trivial, trivial, a84436, trivial⟩

theorem a84438 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2110.g84438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84439 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2110.g84439 ⟨a84438, trivial, trivial⟩

theorem a84440 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84440 ⟨trivial, a84439, trivial⟩

theorem a84441 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84441 ⟨trivial, a84440, trivial⟩

theorem a84442 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2111.g84442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84443 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2111.g84443 ⟨a84442, a84441, trivial, trivial⟩

theorem a84444 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2111.g84444 ⟨trivial, trivial, trivial, trivial⟩

theorem a84445 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84445 ⟨trivial, a84444, trivial⟩

theorem a84446 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2111.g84446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84447 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2111.g84447 ⟨a84446, a84445, a84443, trivial⟩

theorem a84448 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84448 ⟨trivial, a84447, trivial⟩

theorem a84449 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2111.g84449 ⟨trivial, a84448, trivial, a84437, trivial⟩

theorem a84450 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2111.g84450 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84451 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2111.g84451 ⟨trivial, trivial, a84450, trivial⟩

theorem a84452 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2111.g84452 ⟨trivial, trivial, a84451, trivial⟩

theorem a84453 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2111.g84453 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84454 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2111.g84454 ⟨a84453, a84452, trivial⟩

theorem a84455 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2111.g84455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84456 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2111.g84456 ⟨a84455, a84454, trivial⟩

theorem a84457 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84457 ⟨trivial, a84456, trivial⟩

theorem a84458 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2111.g84458 ⟨trivial, trivial, trivial⟩

theorem a84459 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2111.g84459 ⟨trivial, trivial, trivial, trivial⟩

theorem a84460 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84460 ⟨trivial, a84459, trivial⟩

theorem a84461 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2111.g84461 ⟨trivial, a84460, trivial, trivial, trivial, a84458, trivial⟩

theorem a84462 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2111.g84462 ⟨a84461, a84457, trivial, trivial⟩

theorem a84463 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2111.g84463 ⟨trivial, trivial, trivial, trivial⟩

theorem a84464 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2111.g84464 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84465 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2111.g84465 ⟨a84464, a84463, trivial⟩

theorem a84466 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84466 ⟨trivial, a84465, trivial⟩

theorem a84467 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84467 ⟨trivial, a84466, trivial⟩

theorem a84468 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2111.g84468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84469 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2111.g84469 ⟨a84468, a84467, trivial, trivial⟩

theorem a84470 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84470 ⟨trivial, a84469, trivial⟩

theorem a84471 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2111.g84471 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84472 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2111.g84472 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84473 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84473 ⟨trivial, a84472, trivial⟩

theorem a84474 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2111.g84474 ⟨trivial, a84473, trivial, trivial, trivial, trivial, a84471, trivial⟩

theorem a84475 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2111.g84475 ⟨a84474, a84470, trivial, a84462, trivial⟩

theorem a84476 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84476 ⟨trivial, a84475, trivial⟩

theorem a84477 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2111.g84477 ⟨trivial, trivial, trivial, trivial⟩

theorem a84478 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2111.g84478 ⟨trivial, trivial, a84477, trivial⟩

theorem a84479 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2111.g84479 ⟨trivial, a84478, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
