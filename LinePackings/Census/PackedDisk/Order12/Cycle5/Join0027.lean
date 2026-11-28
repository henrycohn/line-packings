module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0108
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0109
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0110
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0111
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0026

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a4320 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 30 Block0108.g4320 ⟨a4319, trivial, trivial, trivial, trivial, a4318, trivial⟩

theorem a4321 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0108.g4321 ⟨a4320, a4315, trivial⟩

theorem a4322 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4322 ⟨trivial, a4321, trivial⟩

theorem a4323 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4323 ⟨trivial, trivial, trivial, trivial⟩

theorem a4324 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0108.g4324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4325 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4325 ⟨trivial, trivial, trivial, trivial⟩

theorem a4326 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4326 ⟨trivial, a4325, trivial⟩

theorem a4327 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4327 ⟨trivial, a4326, trivial⟩

theorem a4328 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0108.g4328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4329 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0108.g4329 ⟨a4328, trivial, a4327, trivial⟩

theorem a4330 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4330 ⟨trivial, a4329, trivial⟩

theorem a4331 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0108.g4331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4332 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0108.g4332 ⟨a4331, a4330, trivial, a4324, trivial, trivial, trivial, a4323, trivial⟩

theorem a4333 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0108.g4333 ⟨a4332, a4322, trivial, trivial⟩

theorem a4334 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0108.g4334 ⟨trivial, trivial, trivial⟩

theorem a4335 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0108.g4335 ⟨trivial, trivial, trivial⟩

theorem a4336 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0108.g4336 ⟨trivial, trivial, a4335, trivial⟩

theorem a4337 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0108.g4337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4338 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0108.g4338 ⟨a4337, trivial, trivial⟩

theorem a4339 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4339 ⟨trivial, trivial, trivial, trivial⟩

theorem a4340 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0108.g4340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4339, trivial⟩

theorem a4341 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0108.g4341 ⟨a4340, trivial, a4338, trivial⟩

theorem a4342 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4342 ⟨trivial, a4341, trivial⟩

theorem a4343 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0108.g4343 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4344 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0108.g4344 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4345 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4345 ⟨trivial, a4344, trivial⟩

theorem a4346 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0108.g4346 ⟨trivial, a4345, trivial, trivial, trivial, trivial, trivial, a4343, trivial⟩

theorem a4347 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0108.g4347 ⟨a4346, a4342, a4336, trivial, trivial⟩

theorem a4348 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4348 ⟨trivial, a4347, trivial⟩

theorem a4349 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4349 ⟨trivial, trivial, trivial, trivial⟩

theorem a4350 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0108.g4350 ⟨a4349, a4348, trivial⟩

theorem a4351 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0108.g4351 ⟨trivial, trivial, trivial⟩

theorem a4352 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0108.g4352 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4353 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0108.g4353 ⟨a4352, a4351, trivial⟩

theorem a4354 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4354 ⟨trivial, trivial, trivial, trivial⟩

theorem a4355 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0108.g4355 ⟨trivial, trivial, trivial, trivial, trivial, a4354, trivial⟩

theorem a4356 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0108.g4356 ⟨a4355, a4353, trivial⟩

theorem a4357 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4357 ⟨trivial, a4356, trivial⟩

theorem a4358 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4358 ⟨trivial, trivial, trivial, trivial⟩

theorem a4359 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4359 ⟨trivial, a4358, trivial⟩

theorem a4360 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 191 Block0109.g4360 ⟨trivial, a4359, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4361 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0109.g4361 ⟨a4360, a4357, trivial, trivial⟩

theorem a4362 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4362 ⟨trivial, a4361, trivial⟩

theorem a4363 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0109.g4363 ⟨trivial, trivial, trivial, trivial⟩

theorem a4364 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4364 ⟨trivial, a4363, trivial⟩

theorem a4365 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0109.g4365 ⟨trivial, a4364, trivial, trivial, trivial⟩

theorem a4366 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0109.g4366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4367 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4367 ⟨trivial, a4366, trivial⟩

theorem a4368 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0109.g4368 ⟨trivial, a4367, trivial, trivial, trivial, trivial⟩

theorem a4369 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0109.g4369 ⟨a4368, trivial⟩

theorem a4370 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4370 ⟨trivial, a4369, trivial⟩

theorem a4371 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0109.g4371 ⟨trivial, trivial, trivial, trivial⟩

theorem a4372 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4372 ⟨trivial, a4371, trivial⟩

theorem a4373 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0109.g4373 ⟨trivial, a4372, trivial, trivial, trivial⟩

theorem a4374 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4374 ⟨trivial, a4373, trivial⟩

theorem a4375 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 78 Block0109.g4375 ⟨trivial, a4374, a4370, trivial, trivial, trivial, a4365, trivial⟩

theorem a4376 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0109.g4376 ⟨a4375, a4362, a4350, a4334, trivial, trivial, a4333, trivial⟩

theorem a4377 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0109.g4377 ⟨a4376, a4309, a4257, trivial, trivial, a4189, trivial⟩

theorem a4378 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0109.g4378 ⟨a4377, trivial, trivial⟩

theorem a4379 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0109.g4379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4380 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0109.g4380 ⟨trivial, trivial, trivial, trivial, a4379, trivial⟩

theorem a4381 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0109.g4381 ⟨a4380, trivial, trivial⟩

theorem a4382 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4382 ⟨trivial, a4381, trivial⟩

theorem a4383 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0109.g4383 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4384 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0109.g4384 ⟨a4383, a4382, trivial⟩

theorem a4385 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0109.g4385 ⟨trivial, trivial, trivial, trivial⟩

theorem a4386 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0109.g4386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4385, trivial⟩

theorem a4387 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0109.g4387 ⟨a4386, trivial, a4384, trivial⟩

theorem a4388 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0109.g4388 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4389 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0109.g4389 ⟨a4388, trivial, trivial⟩

theorem a4390 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4390 ⟨trivial, a4389, trivial⟩

theorem a4391 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0109.g4391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4392 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0109.g4392 ⟨a4391, trivial, trivial⟩

theorem a4393 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4393 ⟨trivial, a4392, trivial⟩

theorem a4394 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0109.g4394 ⟨trivial, a4393, trivial, trivial⟩

theorem a4395 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0109.g4395 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4396 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0109.g4396 ⟨a4395, a4394, trivial⟩

theorem a4397 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0109.g4397 ⟨trivial, trivial, trivial⟩

theorem a4398 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4398 ⟨trivial, a4397, trivial⟩

theorem a4399 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0109.g4399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4400 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0110.g4400 ⟨a4399, a4398, trivial⟩

theorem a4401 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4401 ⟨trivial, a4400, trivial⟩

theorem a4402 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0110.g4402 ⟨trivial, trivial, trivial, trivial⟩

theorem a4403 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4403 ⟨trivial, a4402, trivial⟩

theorem a4404 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0110.g4404 ⟨trivial, trivial, a4403, trivial⟩

theorem a4405 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0110.g4405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4406 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0110.g4406 ⟨a4405, trivial, trivial, a4404, trivial⟩

theorem a4407 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0110.g4407 ⟨trivial, trivial, trivial⟩

theorem a4408 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0110.g4408 ⟨trivial, trivial, trivial⟩

theorem a4409 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0110.g4409 ⟨trivial, trivial, a4408, trivial⟩

theorem a4410 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4410 ⟨trivial, a4409, trivial⟩

theorem a4411 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0110.g4411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4412 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 222 Block0110.g4412 ⟨a4411, a4410, trivial, trivial, a4407, trivial, trivial, trivial, trivial, a4406, trivial⟩

theorem a4413 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0110.g4413 ⟨a4412, a4401, a4396, a4390, trivial, trivial, a4387, trivial⟩

theorem a4414 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0110.g4414 ⟨a4413, trivial, trivial⟩

theorem a4415 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4415 ⟨trivial, a4414, trivial⟩

theorem a4416 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0110.g4416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4417 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0110.g4417 ⟨a4416, trivial, trivial, trivial⟩

theorem a4418 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0110.g4418 ⟨trivial, trivial, trivial⟩

theorem a4419 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4419 ⟨trivial, a4418, trivial⟩

theorem a4420 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0110.g4420 ⟨trivial, a4419, trivial, trivial⟩

theorem a4421 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4421 ⟨trivial, a4420, trivial⟩

theorem a4422 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0110.g4422 ⟨trivial, a4421, trivial, trivial⟩

theorem a4423 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4423 ⟨trivial, a4422, trivial⟩

theorem a4424 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0110.g4424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4425 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0110.g4425 ⟨a4424, trivial, trivial⟩

theorem a4426 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4426 ⟨trivial, a4425, trivial⟩

theorem a4427 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0110.g4427 ⟨trivial, a4426, trivial, trivial⟩

theorem a4428 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0110.g4428 ⟨trivial, trivial, trivial⟩

theorem a4429 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4429 ⟨trivial, a4428, trivial⟩

theorem a4430 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0110.g4430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4431 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0110.g4431 ⟨a4430, a4429, trivial⟩

theorem a4432 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4432 ⟨trivial, a4431, trivial⟩

theorem a4433 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0110.g4433 ⟨trivial, trivial, trivial, trivial⟩

theorem a4434 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4434 ⟨trivial, a4433, trivial⟩

theorem a4435 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 191 Block0110.g4435 ⟨trivial, a4434, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4436 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0110.g4436 ⟨a4435, a4432, trivial, trivial⟩

theorem a4437 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4437 ⟨trivial, a4436, trivial⟩

theorem a4438 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0110.g4438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4439 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4439 ⟨trivial, a4438, trivial⟩

theorem a4440 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 767 Block0111.g4440 ⟨trivial, a4439, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4441 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0111.g4441 ⟨a4440, a4437, trivial, a4427, a4423, trivial, trivial, a4417, trivial⟩

theorem a4442 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0111.g4442 ⟨a4441, a4415, trivial, trivial⟩

theorem a4443 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0111.g4443 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4444 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0111.g4444 ⟨a4443, trivial, trivial⟩

theorem a4445 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0111.g4445 ⟨trivial, trivial, trivial, trivial⟩

theorem a4446 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0111.g4446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4445, trivial⟩

theorem a4447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0111.g4447 ⟨a4446, trivial, a4444, trivial⟩

theorem a4448 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0111.g4448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4449 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0111.g4449 ⟨a4448, trivial, trivial⟩

theorem a4450 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4450 ⟨trivial, a4449, trivial⟩

theorem a4451 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4451 ⟨trivial, a4450, trivial⟩

theorem a4452 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4452 ⟨trivial, a4451, trivial⟩

theorem a4453 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0111.g4453 ⟨trivial, trivial, trivial⟩

theorem a4454 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0111.g4454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4455 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0111.g4455 ⟨a4454, a4453, trivial⟩

theorem a4456 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4456 ⟨trivial, a4455, trivial⟩

theorem a4457 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0111.g4457 ⟨trivial, trivial, trivial, trivial⟩

theorem a4458 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0111.g4458 ⟨trivial, trivial, trivial, a4457, trivial⟩

theorem a4459 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0111.g4459 ⟨trivial, trivial, trivial, trivial⟩

theorem a4460 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4460 ⟨trivial, a4459, trivial⟩

theorem a4461 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 382 Block0111.g4461 ⟨trivial, a4460, trivial, trivial, trivial, trivial, trivial, trivial, a4458, trivial⟩

theorem a4462 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0111.g4462 ⟨a4461, a4456, a4452, trivial, trivial, trivial, a4447, trivial⟩

theorem a4463 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0111.g4463 ⟨a4462, trivial, trivial⟩

theorem a4464 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4464 ⟨trivial, a4463, trivial⟩

theorem a4465 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0111.g4465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0111.g4466 ⟨a4465, trivial, trivial, trivial⟩

theorem a4467 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0111.g4467 ⟨trivial, trivial, trivial⟩

theorem a4468 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0111.g4468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4469 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0111.g4469 ⟨a4468, a4467, trivial⟩

theorem a4470 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4470 ⟨trivial, a4469, trivial⟩

theorem a4471 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0111.g4471 ⟨trivial, trivial, trivial, trivial⟩

theorem a4472 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4472 ⟨trivial, a4471, trivial⟩

theorem a4473 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 191 Block0111.g4473 ⟨trivial, a4472, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4474 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0111.g4474 ⟨a4473, a4470, trivial, trivial⟩

theorem a4475 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4475 ⟨trivial, a4474, trivial⟩

theorem a4476 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0111.g4476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4477 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0111.g4477 ⟨a4476, a4475, trivial, trivial, trivial, trivial, a4466, trivial⟩

theorem a4478 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0111.g4478 ⟨a4477, a4464, trivial, trivial⟩

theorem a4479 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4479 ⟨trivial, a4478, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
