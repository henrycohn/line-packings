module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1932
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1933
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1934
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1935
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0482

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a77280 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1932.g77280 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77281 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1932.g77281 ⟨a77280, trivial⟩

theorem a77282 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1932.g77282 ⟨trivial, a77281, trivial⟩

theorem a77283 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1932.g77283 ⟨trivial, a77282, trivial⟩

theorem a77284 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block1932.g77284 ⟨trivial, trivial, a77283, trivial, trivial, trivial, trivial, trivial⟩

theorem a77285 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1932.g77285 ⟨a77284, a77279, trivial, trivial, trivial, trivial⟩

theorem a77286 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1932.g77286 ⟨a77285, a77274, trivial⟩

theorem a77287 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1932.g77287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77288 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1932.g77288 ⟨a77287, trivial, trivial, trivial⟩

theorem a77289 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1932.g77289 ⟨trivial, trivial, trivial⟩

theorem a77290 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1932.g77290 ⟨trivial, a77289, trivial⟩

theorem a77291 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1932.g77291 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77292 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1932.g77292 ⟨trivial, trivial, trivial⟩

theorem a77293 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1932.g77293 ⟨trivial, a77292, trivial⟩

theorem a77294 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 238 Block1932.g77294 ⟨trivial, trivial, trivial, a77293, trivial, trivial, trivial, a77291, trivial⟩

theorem a77295 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1932.g77295 ⟨a77294, a77290, trivial, trivial, a77288, trivial⟩

theorem a77296 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1932.g77296 ⟨a77295, a77286, trivial⟩

theorem a77297 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1932.g77297 ⟨trivial, trivial, trivial⟩

theorem a77298 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1932.g77298 ⟨trivial, a77297, trivial⟩

theorem a77299 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1932.g77299 ⟨a77298, a77296, trivial⟩

theorem a77300 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1932.g77300 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77301 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1932.g77301 ⟨a77300, trivial, trivial⟩

theorem a77302 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1932.g77302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77303 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1932.g77303 ⟨a77302, a77301, trivial⟩

theorem a77304 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1932.g77304 ⟨trivial, trivial, trivial, trivial⟩

theorem a77305 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1932.g77305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77306 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1932.g77306 ⟨a77305, a77304, trivial⟩

theorem a77307 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1932.g77307 ⟨trivial, trivial, trivial, trivial⟩

theorem a77308 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1932.g77308 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77309 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1932.g77309 ⟨a77308, a77307, trivial⟩

theorem a77310 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1932.g77310 ⟨trivial, a77309, trivial⟩

theorem a77311 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1932.g77311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77312 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1932.g77312 ⟨a77311, a77310, a77306, trivial⟩

theorem a77313 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1932.g77313 ⟨trivial, a77312, trivial⟩

theorem a77314 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1932.g77314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77315 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1932.g77315 ⟨trivial, a77314, trivial⟩

theorem a77316 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1932.g77316 ⟨trivial, a77315, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77317 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1932.g77317 ⟨a77316, a77313, trivial, trivial, trivial, a77303, trivial⟩

theorem a77318 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1932.g77318 ⟨a77317, a77299, a77262, trivial⟩

theorem a77319 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1932.g77319 ⟨trivial, trivial, trivial, trivial⟩

theorem a77320 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1933.g77320 ⟨a77319, trivial⟩

theorem a77321 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1933.g77321 ⟨trivial, a77320, trivial⟩

theorem a77322 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1933.g77322 ⟨trivial, a77321, trivial⟩

theorem a77323 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1933.g77323 ⟨trivial, a77322, trivial, trivial⟩

theorem a77324 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1933.g77324 ⟨a77323, trivial, trivial⟩

theorem a77325 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1933.g77325 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77326 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1933.g77326 ⟨a77325, a77324, trivial⟩

theorem a77327 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1933.g77327 ⟨trivial, a77326, trivial⟩

theorem a77328 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1933.g77328 ⟨trivial, trivial, trivial, trivial⟩

theorem a77329 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1933.g77329 ⟨a77328, trivial, a77327, trivial⟩

theorem a77330 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1933.g77330 ⟨trivial, trivial, trivial⟩

theorem a77331 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1933.g77331 ⟨trivial, a77330, trivial⟩

theorem a77332 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1933.g77332 ⟨trivial, trivial, trivial, trivial⟩

theorem a77333 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1933.g77333 ⟨a77332, a77331, trivial⟩

theorem a77334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1933.g77334 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77335 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1933.g77335 ⟨a77334, trivial⟩

theorem a77336 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1933.g77336 ⟨trivial, trivial, trivial, trivial⟩

theorem a77337 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1933.g77337 ⟨a77336, trivial⟩

theorem a77338 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1933.g77338 ⟨trivial, a77337, a77335, trivial⟩

theorem a77339 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1933.g77339 ⟨trivial, a77338, trivial⟩

theorem a77340 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1933.g77340 ⟨trivial, trivial, trivial, trivial⟩

theorem a77341 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1933.g77341 ⟨trivial, trivial, trivial⟩

theorem a77342 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1933.g77342 ⟨trivial, a77341, trivial, trivial, trivial, a77340, trivial⟩

theorem a77343 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1933.g77343 ⟨a77342, a77339, trivial, trivial⟩

theorem a77344 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1933.g77344 ⟨a77343, a77333, trivial⟩

theorem a77345 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1933.g77345 ⟨trivial, trivial, trivial, trivial⟩

theorem a77346 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1933.g77346 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77347 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1933.g77347 ⟨a77346, a77345, trivial⟩

theorem a77348 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1933.g77348 ⟨trivial, trivial, trivial, trivial⟩

theorem a77349 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1933.g77349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77350 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1933.g77350 ⟨a77349, a77348, trivial⟩

theorem a77351 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1933.g77351 ⟨trivial, a77350, trivial⟩

theorem a77352 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1933.g77352 ⟨trivial, trivial, trivial, trivial⟩

theorem a77353 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1933.g77353 ⟨trivial, trivial, trivial, trivial⟩

theorem a77354 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1933.g77354 ⟨trivial, trivial, a77353, trivial⟩

theorem a77355 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1933.g77355 ⟨trivial, trivial, trivial, trivial⟩

theorem a77356 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1933.g77356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77357 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 38 Block1933.g77357 ⟨a77356, trivial, a77355, a77354, trivial, trivial, a77352, trivial⟩

theorem a77358 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1933.g77358 ⟨a77357, a77351, trivial, trivial, a77347, trivial⟩

theorem a77359 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1933.g77359 ⟨a77358, a77344, trivial⟩

theorem a77360 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1934.g77360 ⟨trivial, trivial, trivial⟩

theorem a77361 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1934.g77361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77362 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1934.g77362 ⟨a77361, a77360, trivial, trivial, trivial⟩

theorem a77363 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1934.g77363 ⟨a77362, trivial, trivial, trivial⟩

theorem a77364 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1934.g77364 ⟨trivial, trivial, trivial⟩

theorem a77365 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1934.g77365 ⟨trivial, a77364, trivial⟩

theorem a77366 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1934.g77366 ⟨trivial, a77365, trivial⟩

theorem a77367 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1934.g77367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77368 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1934.g77368 ⟨a77367, a77366, trivial, trivial, trivial, trivial⟩

theorem a77369 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1934.g77369 ⟨a77368, a77363, trivial⟩

theorem a77370 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1934.g77370 ⟨trivial, trivial, trivial, trivial⟩

theorem a77371 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1934.g77371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77372 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1934.g77372 ⟨a77371, trivial, trivial, trivial, a77370, trivial⟩

theorem a77373 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1934.g77373 ⟨a77372, a77369, trivial⟩

theorem a77374 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1934.g77374 ⟨trivial, trivial, trivial⟩

theorem a77375 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1934.g77375 ⟨a77374, a77373, trivial⟩

theorem a77376 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1934.g77376 ⟨trivial, trivial, trivial, trivial⟩

theorem a77377 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1934.g77377 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77378 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1934.g77378 ⟨a77377, a77376, trivial⟩

theorem a77379 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1934.g77379 ⟨trivial, trivial, trivial, trivial⟩

theorem a77380 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1934.g77380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77381 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1934.g77381 ⟨a77380, a77379, trivial⟩

theorem a77382 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1934.g77382 ⟨trivial, a77381, trivial⟩

theorem a77383 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1934.g77383 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77384 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1934.g77384 ⟨a77383, a77382, a77378, trivial⟩

theorem a77385 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1934.g77385 ⟨trivial, trivial, trivial⟩

theorem a77386 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1934.g77386 ⟨trivial, a77385, trivial⟩

theorem a77387 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1934.g77387 ⟨trivial, a77386, trivial, trivial⟩

theorem a77388 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1934.g77388 ⟨trivial, trivial, trivial⟩

theorem a77389 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1934.g77389 ⟨trivial, trivial, trivial⟩

theorem a77390 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1934.g77390 ⟨trivial, a77389, trivial⟩

theorem a77391 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1934.g77391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77392 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1934.g77392 ⟨a77391, a77390, a77388, trivial⟩

theorem a77393 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1934.g77393 ⟨trivial, a77392, trivial⟩

theorem a77394 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1934.g77394 ⟨trivial, trivial, trivial, trivial⟩

theorem a77395 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1934.g77395 ⟨trivial, trivial, trivial, a77394, trivial⟩

theorem a77396 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1934.g77396 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77397 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1934.g77397 ⟨trivial, a77396, trivial⟩

theorem a77398 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1934.g77398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77399 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1934.g77399 ⟨a77398, a77397, trivial, trivial, trivial, trivial, trivial, a77395, trivial⟩

theorem a77400 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1935.g77400 ⟨a77399, a77393, a77387, trivial, trivial, a77384, trivial⟩

theorem a77401 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1935.g77401 ⟨a77400, a77375, a77359, trivial⟩

theorem a77402 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1935.g77402 ⟨trivial, trivial, trivial, trivial⟩

theorem a77403 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1935.g77403 ⟨trivial, a77402, trivial⟩

theorem a77404 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1935.g77404 ⟨a77403, a77401, trivial⟩

theorem a77405 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1935.g77405 ⟨trivial, trivial, trivial, trivial⟩

theorem a77406 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1935.g77406 ⟨a77405, trivial, trivial⟩

theorem a77407 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1935.g77407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77408 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1935.g77408 ⟨a77407, a77406, trivial⟩

theorem a77409 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1935.g77409 ⟨trivial, trivial, trivial⟩

theorem a77410 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1935.g77410 ⟨trivial, trivial, trivial⟩

theorem a77411 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1935.g77411 ⟨trivial, a77410, trivial⟩

theorem a77412 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1935.g77412 ⟨trivial, a77411, trivial, a77409, trivial⟩

theorem a77413 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1935.g77413 ⟨trivial, trivial, trivial⟩

theorem a77414 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1935.g77414 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77415 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1935.g77415 ⟨a77414, a77413, trivial⟩

theorem a77416 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1935.g77416 ⟨trivial, a77415, trivial⟩

theorem a77417 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1935.g77417 ⟨trivial, trivial, trivial, trivial⟩

theorem a77418 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1935.g77418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a77417, trivial⟩

theorem a77419 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1935.g77419 ⟨a77418, a77416, a77412, a77408, trivial⟩

theorem a77420 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1935.g77420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77421 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1935.g77421 ⟨trivial, trivial, trivial, trivial⟩

theorem a77422 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1935.g77422 ⟨trivial, trivial, a77421, trivial⟩

theorem a77423 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1935.g77423 ⟨trivial, trivial, trivial⟩

theorem a77424 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1935.g77424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77425 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1935.g77425 ⟨a77424, a77423, trivial⟩

theorem a77426 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1935.g77426 ⟨trivial, trivial, trivial, trivial⟩

theorem a77427 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1935.g77427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77428 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1935.g77428 ⟨a77427, a77426, trivial⟩

theorem a77429 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1935.g77429 ⟨trivial, a77428, trivial⟩

theorem a77430 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1935.g77430 ⟨trivial, trivial, trivial, trivial⟩

theorem a77431 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1935.g77431 ⟨trivial, a77430, trivial⟩

theorem a77432 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1935.g77432 ⟨trivial, a77431, trivial, trivial, trivial, trivial, trivial⟩

theorem a77433 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1935.g77433 ⟨a77432, a77429, a77425, trivial⟩

theorem a77434 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1935.g77434 ⟨trivial, trivial, trivial, trivial⟩

theorem a77435 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1935.g77435 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77436 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1935.g77436 ⟨a77435, trivial, trivial⟩

theorem a77437 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1935.g77437 ⟨trivial, trivial, trivial⟩

theorem a77438 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1935.g77438 ⟨trivial, a77437, trivial⟩

theorem a77439 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1935.g77439 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
