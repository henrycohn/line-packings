module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0108
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0109
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0110
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0111
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0025
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0026

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a4320 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4320 ⟨trivial, trivial, trivial, trivial⟩

theorem a4321 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0108.g4321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4322 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0108.g4322 ⟨a4321, trivial, a4320, trivial⟩

theorem a4323 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4323 ⟨trivial, trivial, trivial, trivial⟩

theorem a4324 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0108.g4324 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4325 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 23 Block0108.g4325 ⟨a4324, trivial, a4323, trivial, trivial, trivial, trivial⟩

theorem a4326 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0108.g4326 ⟨a4325, a4322, a4319, trivial⟩

theorem a4327 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4327 ⟨trivial, trivial, trivial, trivial⟩

theorem a4328 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0108.g4328 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4329 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4329 ⟨trivial, a4328, trivial⟩

theorem a4330 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0108.g4330 ⟨trivial, a4329, trivial, trivial, trivial, a4327, trivial⟩

theorem a4331 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0108.g4331 ⟨a4330, a4326, trivial⟩

theorem a4332 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4332 ⟨trivial, a4331, trivial⟩

theorem a4333 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4333 ⟨trivial, trivial, trivial, trivial⟩

theorem a4334 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4334 ⟨trivial, a4333, trivial⟩

theorem a4335 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4335 ⟨trivial, trivial, trivial, trivial⟩

theorem a4336 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0108.g4336 ⟨trivial, trivial, a4335, trivial⟩

theorem a4337 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4337 ⟨trivial, a4336, trivial⟩

theorem a4338 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0108.g4338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4339 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0108.g4339 ⟨a4338, a4337, trivial, trivial, trivial, trivial, trivial, a4334, trivial⟩

theorem a4340 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0108.g4340 ⟨a4339, a4332, a4316, trivial, trivial⟩

theorem a4341 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4341 ⟨trivial, a4340, trivial⟩

theorem a4342 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0108.g4342 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4343 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4343 ⟨trivial, a4342, trivial⟩

theorem a4344 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0108.g4344 ⟨trivial, trivial, a4343, trivial⟩

theorem a4345 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0108.g4345 ⟨trivial, trivial, a4344, trivial⟩

theorem a4346 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4346 ⟨trivial, a4345, trivial⟩

theorem a4347 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0108.g4347 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4348 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0108.g4348 ⟨a4347, a4346, trivial, trivial, trivial⟩

theorem a4349 : GoodAt (mkPar 11 4) tab11 [0, 3, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0108.g4349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4350 : GoodAt (mkPar 11 4) tab11 [3, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0108.g4350 ⟨trivial, trivial, a4349, trivial⟩

theorem a4351 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0108.g4351 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4352 : GoodAt (mkPar 11 4) tab11 [2, 4, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4352 ⟨trivial, a4351, trivial⟩

theorem a4353 : GoodAt (mkPar 11 4) tab11 [4, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0108.g4353 ⟨trivial, a4352, trivial, trivial, trivial⟩

theorem a4354 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 6, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0108.g4354 ⟨trivial, trivial, trivial, trivial⟩

theorem a4355 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0108.g4355 ⟨trivial, trivial, trivial, a4354, trivial⟩

theorem a4356 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0108.g4356 ⟨trivial, trivial, a4355, trivial⟩

theorem a4357 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0108.g4357 ⟨trivial, a4356, trivial⟩

theorem a4358 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0108.g4358 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4359 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0108.g4359 ⟨a4358, a4357, trivial, trivial, trivial, trivial⟩

theorem a4360 : GoodAt (mkPar 11 4) tab11 [6, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4360 ⟨trivial, a4359, trivial⟩

theorem a4361 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0109.g4361 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4362 : GoodAt (mkPar 11 4) tab11 [6, 7, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0109.g4362 ⟨a4361, trivial⟩

theorem a4363 : GoodAt (mkPar 11 4) tab11 [7, 7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 63 Block0109.g4363 ⟨a4362, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4364 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0109.g4364 ⟨a4363, a4360, trivial, a4353, a4350, trivial, trivial, a4348, trivial⟩

theorem a4365 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0109.g4365 ⟨a4364, a4341, trivial, a4314, a4302, trivial, trivial, a4297, trivial⟩

theorem a4366 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0109.g4366 ⟨a4365, a4280, a4202, trivial, a4187, trivial⟩

theorem a4367 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0109.g4367 ⟨a4366, a4137, trivial⟩

theorem a4368 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0109.g4368 ⟨trivial, trivial, trivial⟩

theorem a4369 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0109.g4369 ⟨trivial, a4368, trivial, trivial, trivial⟩

theorem a4370 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0109.g4370 ⟨a4369, trivial, trivial⟩

theorem a4371 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4371 ⟨trivial, a4370, trivial⟩

theorem a4372 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4372 ⟨trivial, a4371, trivial⟩

theorem a4373 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0109.g4373 ⟨a4372, trivial⟩

theorem a4374 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0109.g4374 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4375 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0109.g4375 ⟨a4374, trivial, trivial⟩

theorem a4376 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4376 ⟨trivial, a4375, trivial⟩

theorem a4377 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 1, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0109.g4377 ⟨trivial, trivial, trivial, trivial⟩

theorem a4378 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 1, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4378 ⟨trivial, a4377, trivial⟩

theorem a4379 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0109.g4379 ⟨trivial, a4378, trivial, trivial, trivial⟩

theorem a4380 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0109.g4380 ⟨a4379, trivial, trivial⟩

theorem a4381 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4381 ⟨trivial, a4380, trivial⟩

theorem a4382 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4382 ⟨trivial, a4381, trivial⟩

theorem a4383 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0109.g4383 ⟨trivial, a4382, a4376, trivial⟩

theorem a4384 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0109.g4384 ⟨a4383, a4373, trivial⟩

theorem a4385 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0109.g4385 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4386 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0109.g4386 ⟨a4385, trivial, trivial, trivial⟩

theorem a4387 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0109.g4387 ⟨trivial, trivial, trivial, trivial⟩

theorem a4388 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0109.g4388 ⟨a4387, trivial, a4386, trivial⟩

theorem a4389 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0109.g4389 ⟨trivial, trivial, trivial⟩

theorem a4390 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4390 ⟨trivial, a4389, trivial⟩

theorem a4391 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0109.g4391 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4392 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0109.g4392 ⟨a4391, a4390, trivial, trivial⟩

theorem a4393 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0109.g4393 ⟨trivial, a4392, trivial⟩

theorem a4394 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0109.g4394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4395 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0109.g4395 ⟨a4394, a4393, a4388, trivial⟩

theorem a4396 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0109.g4396 ⟨trivial, trivial, trivial⟩

theorem a4397 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0109.g4397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4398 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0109.g4398 ⟨a4397, trivial, trivial, trivial, trivial⟩

theorem a4399 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0109.g4399 ⟨a4398, a4396, trivial⟩

theorem a4400 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0110.g4400 ⟨trivial, trivial, trivial, trivial⟩

theorem a4401 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0110.g4401 ⟨a4400, trivial, a4399, trivial⟩

theorem a4402 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0110.g4402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4403 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0110.g4403 ⟨a4402, trivial, trivial, trivial⟩

theorem a4404 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4404 ⟨trivial, a4403, trivial⟩

theorem a4405 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0110.g4405 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4406 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0110.g4406 ⟨trivial, trivial, trivial⟩

theorem a4407 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0110.g4407 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4408 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0110.g4408 ⟨a4407, a4406, trivial, trivial, a4405, trivial⟩

theorem a4409 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0110.g4409 ⟨a4408, a4404, trivial, trivial, trivial⟩

theorem a4410 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0110.g4410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4411 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0110.g4411 ⟨a4410, trivial, trivial, trivial, trivial⟩

theorem a4412 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4412 ⟨trivial, a4411, trivial⟩

theorem a4413 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0110.g4413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4414 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0110.g4414 ⟨a4413, a4412, trivial, trivial, trivial, trivial⟩

theorem a4415 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0110.g4415 ⟨a4414, a4409, trivial⟩

theorem a4416 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0110.g4416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4417 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0110.g4417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4418 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4418 ⟨trivial, a4417, trivial⟩

theorem a4419 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0110.g4419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4420 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0110.g4420 ⟨a4419, a4418, a4416, trivial⟩

theorem a4421 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4421 ⟨trivial, a4420, trivial⟩

theorem a4422 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0110.g4422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4423 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0110.g4423 ⟨trivial, trivial, a4422, trivial⟩

theorem a4424 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0110.g4424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4425 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4425 ⟨trivial, a4424, trivial⟩

theorem a4426 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0110.g4426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4427 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0110.g4427 ⟨a4426, a4425, trivial, trivial, trivial, trivial, a4423, trivial⟩

theorem a4428 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0110.g4428 ⟨a4427, a4421, trivial, trivial, trivial⟩

theorem a4429 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0110.g4429 ⟨a4428, a4415, trivial⟩

theorem a4430 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0110.g4430 ⟨trivial, trivial, trivial, trivial⟩

theorem a4431 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4431 ⟨trivial, a4430, trivial⟩

theorem a4432 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0110.g4432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4433 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0110.g4433 ⟨a4432, a4431, trivial, trivial, trivial, trivial⟩

theorem a4434 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0110.g4434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4435 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0110.g4435 ⟨a4434, a4433, trivial⟩

theorem a4436 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0110.g4436 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4437 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4437 ⟨trivial, a4436, trivial⟩

theorem a4438 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0110.g4438 ⟨trivial, trivial, trivial, trivial⟩

theorem a4439 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0110.g4439 ⟨trivial, a4438, trivial⟩

theorem a4440 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0111.g4440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4441 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0111.g4441 ⟨a4440, a4439, trivial, trivial, trivial, a4437, trivial⟩

theorem a4442 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0111.g4442 ⟨a4441, a4435, trivial⟩

theorem a4443 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0111.g4443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4444 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0111.g4444 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4445 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4445 ⟨trivial, a4444, trivial⟩

theorem a4446 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0111.g4446 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4447 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0111.g4447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4448 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0111.g4448 ⟨a4447, a4446, trivial⟩

theorem a4449 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4449 ⟨trivial, a4448, trivial⟩

theorem a4450 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0111.g4450 ⟨trivial, trivial, trivial, trivial⟩

theorem a4451 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4451 ⟨trivial, a4450, trivial⟩

theorem a4452 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0111.g4452 ⟨trivial, a4451, trivial, trivial, trivial, trivial, trivial⟩

theorem a4453 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0111.g4453 ⟨a4452, a4449, a4445, trivial⟩

theorem a4454 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4454 ⟨trivial, a4453, trivial⟩

theorem a4455 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0111.g4455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4456 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4456 ⟨trivial, a4455, trivial⟩

theorem a4457 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0111.g4457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4458 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4458 ⟨trivial, a4457, trivial⟩

theorem a4459 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4459 ⟨trivial, a4458, trivial⟩

theorem a4460 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0111.g4460 ⟨trivial, a4459, a4456, trivial⟩

theorem a4461 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0111.g4461 ⟨trivial, trivial, trivial, trivial⟩

theorem a4462 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4462 ⟨trivial, a4461, trivial⟩

theorem a4463 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0111.g4463 ⟨trivial, a4462, trivial, trivial, trivial⟩

theorem a4464 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4464 ⟨trivial, a4463, trivial⟩

theorem a4465 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0111.g4465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4466 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0111.g4466 ⟨a4465, a4464, trivial, trivial, trivial, trivial, trivial, a4460, trivial⟩

theorem a4467 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0111.g4467 ⟨a4466, a4454, a4443, trivial, a4442, trivial⟩

theorem a4468 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0111.g4468 ⟨a4467, a4429, trivial⟩

theorem a4469 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0111.g4469 ⟨trivial, trivial, trivial⟩

theorem a4470 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0111.g4470 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4471 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0111.g4471 ⟨a4470, a4469, trivial⟩

theorem a4472 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4472 ⟨trivial, a4471, trivial⟩

theorem a4473 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0111.g4473 ⟨a4472, a4468, trivial⟩

theorem a4474 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0111.g4474 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4475 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0111.g4475 ⟨trivial, a4474, trivial⟩

theorem a4476 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0111.g4476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4477 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0111.g4477 ⟨trivial, trivial, trivial, trivial, trivial, a4476, trivial⟩

theorem a4478 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0111.g4478 ⟨a4477, a4475, trivial, trivial, trivial, trivial⟩

theorem a4479 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0111.g4479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
