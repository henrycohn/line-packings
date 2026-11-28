module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0456
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0457
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0458
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0459
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0113

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a18240 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18240 ⟨trivial, a18239, trivial⟩

theorem a18241 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0456.g18241 ⟨trivial, a18240, trivial, trivial⟩

theorem a18242 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0456.g18242 ⟨trivial, trivial, trivial, trivial⟩

theorem a18243 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18243 ⟨trivial, a18242, trivial⟩

theorem a18244 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0456.g18244 ⟨trivial, a18243, a18241, trivial⟩

theorem a18245 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18245 ⟨trivial, a18244, trivial⟩

theorem a18246 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0456.g18246 ⟨a18245, a18236, trivial⟩

theorem a18247 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0456.g18247 ⟨trivial, trivial, trivial, trivial⟩

theorem a18248 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0456.g18248 ⟨trivial, trivial, trivial, trivial⟩

theorem a18249 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18249 ⟨trivial, a18248, trivial⟩

theorem a18250 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18250 ⟨trivial, a18249, trivial⟩

theorem a18251 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0456.g18251 ⟨trivial, a18250, trivial, trivial, trivial, a18247, trivial⟩

theorem a18252 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0456.g18252 ⟨a18251, trivial, trivial⟩

theorem a18253 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0456.g18253 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0456.g18254 ⟨a18253, a18252, trivial⟩

theorem a18255 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18255 ⟨trivial, a18254, trivial⟩

theorem a18256 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0456.g18256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18257 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0456.g18257 ⟨a18256, a18255, trivial, trivial⟩

theorem a18258 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0456.g18258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18259 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0456.g18259 ⟨a18258, trivial, trivial⟩

theorem a18260 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18260 ⟨trivial, a18259, trivial⟩

theorem a18261 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18261 ⟨trivial, a18260, trivial⟩

theorem a18262 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0456.g18262 ⟨trivial, trivial, trivial, trivial⟩

theorem a18263 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 55 Block0456.g18263 ⟨trivial, trivial, a18262, trivial, trivial, trivial, trivial⟩

theorem a18264 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0456.g18264 ⟨a18263, a18261, trivial, trivial⟩

theorem a18265 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18265 ⟨trivial, a18264, trivial⟩

theorem a18266 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0456.g18266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18267 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0456.g18267 ⟨a18266, a18265, trivial, a18257, trivial⟩

theorem a18268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0456.g18268 ⟨trivial, trivial, trivial, trivial⟩

theorem a18269 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18269 ⟨trivial, a18268, trivial⟩

theorem a18270 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0456.g18270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18271 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0456.g18271 ⟨a18270, a18269, trivial, trivial⟩

theorem a18272 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18272 ⟨trivial, a18271, trivial⟩

theorem a18273 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0456.g18273 ⟨a18272, trivial⟩

theorem a18274 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0456.g18274 ⟨trivial, trivial, trivial, trivial⟩

theorem a18275 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0456.g18275 ⟨trivial, a18274, trivial⟩

theorem a18276 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0456.g18276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18277 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0456.g18277 ⟨a18276, a18275, trivial, trivial⟩

theorem a18278 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0456.g18278 ⟨a18277, trivial⟩

theorem a18279 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0456.g18279 ⟨a18278, trivial⟩

theorem a18280 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0457.g18280 ⟨trivial, a18279, a18273, trivial⟩

theorem a18281 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0457.g18281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18282 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0457.g18282 ⟨a18281, trivial, trivial⟩

theorem a18283 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0457.g18283 ⟨trivial, a18282, trivial⟩

theorem a18284 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0457.g18284 ⟨trivial, a18283, trivial⟩

theorem a18285 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0457.g18285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18286 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0457.g18286 ⟨a18285, a18284, trivial, trivial, trivial⟩

theorem a18287 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0457.g18287 ⟨trivial, trivial, trivial⟩

theorem a18288 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0457.g18288 ⟨trivial, a18287, trivial⟩

theorem a18289 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0457.g18289 ⟨trivial, a18288, trivial, trivial, trivial⟩

theorem a18290 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0457.g18290 ⟨trivial, a18289, trivial⟩

theorem a18291 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0457.g18291 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18292 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0457.g18292 ⟨a18291, a18290, a18286, trivial⟩

theorem a18293 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0457.g18293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18294 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0457.g18294 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18295 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0457.g18295 ⟨trivial, a18294, trivial⟩

theorem a18296 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0457.g18296 ⟨trivial, a18295, a18293, trivial⟩

theorem a18297 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0457.g18297 ⟨a18296, trivial⟩

theorem a18298 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0457.g18298 ⟨a18297, trivial, a18292, trivial⟩

theorem a18299 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0457.g18299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18300 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0457.g18300 ⟨a18299, trivial, trivial⟩

theorem a18301 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0457.g18301 ⟨trivial, a18300, trivial⟩

theorem a18302 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0457.g18302 ⟨trivial, trivial, a18301, trivial⟩

theorem a18303 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0457.g18303 ⟨trivial, trivial, trivial, trivial⟩

theorem a18304 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0457.g18304 ⟨trivial, trivial, trivial, trivial⟩

theorem a18305 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0457.g18305 ⟨trivial, trivial, trivial, trivial⟩

theorem a18306 : GoodAt (mkPar 12 5) tab12 [1, 5, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0457.g18306 ⟨trivial, a18305, trivial⟩

theorem a18307 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0457.g18307 ⟨trivial, a18306, trivial, trivial⟩

theorem a18308 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0457.g18308 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18309 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0457.g18309 ⟨a18308, a18307, a18304, trivial, trivial, trivial, a18303, trivial⟩

theorem a18310 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0457.g18310 ⟨a18309, trivial, trivial⟩

theorem a18311 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0457.g18311 ⟨trivial, trivial, trivial, trivial⟩

theorem a18312 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0457.g18312 ⟨trivial, a18311, trivial⟩

theorem a18313 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0457.g18313 ⟨trivial, a18312, trivial, trivial⟩

theorem a18314 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0457.g18314 ⟨trivial, trivial, trivial, trivial⟩

theorem a18315 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 54 Block0457.g18315 ⟨trivial, trivial, a18314, trivial, trivial, a18313, trivial⟩

theorem a18316 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0457.g18316 ⟨a18315, a18310, trivial⟩

theorem a18317 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0457.g18317 ⟨trivial, a18316, trivial⟩

theorem a18318 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0457.g18318 ⟨trivial, trivial, trivial, trivial⟩

theorem a18319 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0457.g18319 ⟨trivial, a18318, trivial⟩

theorem a18320 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0458.g18320 ⟨trivial, a18319, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18321 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0458.g18321 ⟨a18320, a18317, a18302, trivial, trivial⟩

theorem a18322 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0458.g18322 ⟨trivial, trivial, trivial, trivial⟩

theorem a18323 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0458.g18323 ⟨trivial, trivial, a18322, trivial⟩

theorem a18324 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0458.g18324 ⟨trivial, trivial, trivial⟩

theorem a18325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0458.g18325 ⟨trivial, trivial, trivial, trivial⟩

theorem a18326 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0458.g18326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a18325, trivial⟩

theorem a18327 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0458.g18327 ⟨a18326, trivial, trivial⟩

theorem a18328 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0458.g18328 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18329 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0458.g18329 ⟨a18328, a18327, trivial⟩

theorem a18330 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0458.g18330 ⟨trivial, a18329, trivial⟩

theorem a18331 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0458.g18331 ⟨trivial, a18330, a18324, trivial⟩

theorem a18332 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0458.g18332 ⟨trivial, trivial, trivial, trivial⟩

theorem a18333 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0458.g18333 ⟨trivial, trivial, trivial, trivial⟩

theorem a18334 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0458.g18334 ⟨trivial, trivial, trivial, trivial⟩

theorem a18335 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0458.g18335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18336 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0458.g18336 ⟨a18335, a18334, a18333, trivial, trivial, trivial, a18332, trivial⟩

theorem a18337 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0458.g18337 ⟨a18336, trivial, trivial⟩

theorem a18338 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0458.g18338 ⟨trivial, trivial, trivial, trivial⟩

theorem a18339 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0458.g18339 ⟨trivial, trivial, trivial, trivial⟩

theorem a18340 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 54 Block0458.g18340 ⟨trivial, trivial, a18339, trivial, trivial, a18338, trivial⟩

theorem a18341 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0458.g18341 ⟨a18340, a18337, trivial⟩

theorem a18342 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0458.g18342 ⟨trivial, a18341, trivial⟩

theorem a18343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0458.g18343 ⟨trivial, trivial, trivial, trivial⟩

theorem a18344 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0458.g18344 ⟨trivial, trivial, a18343, trivial⟩

theorem a18345 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0458.g18345 ⟨trivial, a18344, trivial⟩

theorem a18346 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0458.g18346 ⟨trivial, a18345, trivial, trivial⟩

theorem a18347 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0458.g18347 ⟨trivial, trivial, trivial, trivial⟩

theorem a18348 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0458.g18348 ⟨trivial, a18347, trivial⟩

theorem a18349 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 79 Block0458.g18349 ⟨trivial, a18348, a18346, trivial, trivial, trivial, trivial, trivial⟩

theorem a18350 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0458.g18350 ⟨a18349, a18342, a18331, trivial, trivial⟩

theorem a18351 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0458.g18351 ⟨trivial, a18350, trivial⟩

theorem a18352 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0458.g18352 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18353 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0458.g18353 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18354 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0458.g18354 ⟨trivial, a18353, trivial⟩

theorem a18355 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0458.g18355 ⟨trivial, a18354, trivial, trivial, trivial, trivial, a18352, trivial⟩

theorem a18356 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0458.g18356 ⟨a18355, a18351, a18323, a18321, trivial⟩

theorem a18357 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0458.g18357 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18358 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0458.g18358 ⟨a18357, trivial⟩

theorem a18359 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0458.g18359 ⟨a18358, a18356, trivial⟩

theorem a18360 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0459.g18360 ⟨trivial, trivial, trivial⟩

theorem a18361 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0459.g18361 ⟨trivial, a18360, trivial⟩

theorem a18362 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0459.g18362 ⟨trivial, a18361, trivial, trivial, trivial⟩

theorem a18363 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0459.g18363 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18364 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0459.g18364 ⟨trivial, a18363, trivial⟩

theorem a18365 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0459.g18365 ⟨trivial, a18364, trivial, trivial, a18362, trivial⟩

theorem a18366 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0459.g18366 ⟨trivial, trivial, trivial, trivial⟩

theorem a18367 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0459.g18367 ⟨trivial, a18366, trivial⟩

theorem a18368 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0459.g18368 ⟨trivial, a18367, trivial, trivial, trivial, trivial⟩

theorem a18369 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0459.g18369 ⟨trivial, trivial, trivial, trivial⟩

theorem a18370 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0459.g18370 ⟨trivial, a18369, trivial⟩

theorem a18371 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0459.g18371 ⟨trivial, a18370, trivial, trivial, trivial, trivial⟩

theorem a18372 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0459.g18372 ⟨trivial, a18371, trivial⟩

theorem a18373 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0459.g18373 ⟨trivial, a18372, trivial, a18368, trivial⟩

theorem a18374 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0459.g18374 ⟨a18373, trivial⟩

theorem a18375 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0459.g18375 ⟨trivial, trivial, trivial, trivial⟩

theorem a18376 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0459.g18376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18377 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0459.g18377 ⟨a18376, a18375, trivial, trivial⟩

theorem a18378 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0459.g18378 ⟨trivial, trivial, trivial⟩

theorem a18379 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0459.g18379 ⟨trivial, a18378, trivial, trivial⟩

theorem a18380 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0459.g18380 ⟨trivial, a18379, a18377, trivial⟩

theorem a18381 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0459.g18381 ⟨trivial, a18380, trivial⟩

theorem a18382 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0459.g18382 ⟨trivial, a18381, trivial, trivial, trivial, trivial⟩

theorem a18383 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0459.g18383 ⟨trivial, trivial, trivial, trivial⟩

theorem a18384 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0459.g18384 ⟨trivial, trivial, trivial, trivial⟩

theorem a18385 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0459.g18385 ⟨trivial, trivial, a18384, trivial⟩

theorem a18386 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0459.g18386 ⟨trivial, a18385, trivial⟩

theorem a18387 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0459.g18387 ⟨trivial, a18386, a18383, trivial⟩

theorem a18388 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0459.g18388 ⟨trivial, trivial, trivial, trivial⟩

theorem a18389 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0459.g18389 ⟨trivial, trivial, trivial, trivial⟩

theorem a18390 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0459.g18390 ⟨trivial, a18389, a18388, trivial⟩

theorem a18391 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0459.g18391 ⟨trivial, a18390, trivial⟩

theorem a18392 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0459.g18392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18393 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0459.g18393 ⟨a18392, a18391, a18387, trivial, trivial, trivial⟩

theorem a18394 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0459.g18394 ⟨trivial, a18393, trivial⟩

theorem a18395 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0459.g18395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18396 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0459.g18396 ⟨a18395, a18394, trivial, trivial, a18382, trivial⟩

theorem a18397 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0459.g18397 ⟨a18396, trivial⟩

theorem a18398 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0459.g18398 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18399 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0459.g18399 ⟨a18398, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
