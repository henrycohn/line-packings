module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0456
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0457
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0458
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0459
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0113

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a18240 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0456.g18240 ⟨a18239, a18234, a18229, trivial⟩

theorem a18241 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0456.g18241 ⟨trivial, trivial, trivial⟩

theorem a18242 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0456.g18242 ⟨trivial, a18241, trivial⟩

theorem a18243 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0456.g18243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18244 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0456.g18244 ⟨a18243, a18242, trivial, trivial, trivial⟩

theorem a18245 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0456.g18245 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18246 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0456.g18246 ⟨trivial, a18245, trivial⟩

theorem a18247 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0456.g18247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18248 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0456.g18248 ⟨a18247, a18246, trivial, trivial, a18244, trivial⟩

theorem a18249 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0456.g18249 ⟨a18248, a18240, trivial⟩

theorem a18250 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0456.g18250 ⟨trivial, trivial, trivial⟩

theorem a18251 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0456.g18251 ⟨trivial, a18250, trivial⟩

theorem a18252 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0456.g18252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18253 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0456.g18253 ⟨a18252, a18251, trivial, trivial⟩

theorem a18254 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0456.g18254 ⟨a18253, trivial⟩

theorem a18255 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0456.g18255 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18256 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0456.g18256 ⟨a18255, trivial, trivial⟩

theorem a18257 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0456.g18257 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18258 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0456.g18258 ⟨a18257, trivial, trivial, trivial⟩

theorem a18259 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0456.g18259 ⟨trivial, trivial, trivial⟩

theorem a18260 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0456.g18260 ⟨trivial, a18259, trivial⟩

theorem a18261 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0456.g18261 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18262 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0456.g18262 ⟨trivial, trivial, trivial, trivial, trivial, a18261, trivial⟩

theorem a18263 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0456.g18263 ⟨a18262, a18260, trivial, trivial, trivial, a18258, trivial⟩

theorem a18264 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0456.g18264 ⟨a18263, a18256, trivial⟩

theorem a18265 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0456.g18265 ⟨trivial, a18264, trivial⟩

theorem a18266 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0456.g18266 ⟨trivial, trivial, trivial⟩

theorem a18267 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0456.g18267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18268 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0456.g18268 ⟨a18267, a18266, trivial⟩

theorem a18269 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0456.g18269 ⟨trivial, trivial, trivial⟩

theorem a18270 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0456.g18270 ⟨trivial, a18269, trivial⟩

theorem a18271 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0456.g18271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18272 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0456.g18272 ⟨a18271, a18270, trivial, trivial⟩

theorem a18273 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0456.g18273 ⟨trivial, a18272, trivial⟩

theorem a18274 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0456.g18274 ⟨trivial, trivial, trivial, trivial⟩

theorem a18275 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0456.g18275 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18276 : GoodAt (mkPar 10 4) tab10 [3, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0456.g18276 ⟨trivial, a18275, trivial⟩

theorem a18277 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0456.g18277 ⟨trivial, a18276, trivial, trivial, a18274, trivial⟩

theorem a18278 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0456.g18278 ⟨a18277, a18273, trivial, trivial, a18268, trivial⟩

theorem a18279 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0456.g18279 ⟨a18278, a18265, a18254, trivial⟩

theorem a18280 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0457.g18280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18281 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0457.g18281 ⟨a18280, trivial, trivial⟩

theorem a18282 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0457.g18282 ⟨trivial, a18281, trivial⟩

theorem a18283 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0457.g18283 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18284 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0457.g18284 ⟨a18283, a18282, trivial, trivial, trivial⟩

theorem a18285 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0457.g18285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18286 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0457.g18286 ⟨a18285, trivial, trivial, trivial⟩

theorem a18287 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0457.g18287 ⟨trivial, a18286, trivial⟩

theorem a18288 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0457.g18288 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18289 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0457.g18289 ⟨a18288, a18287, trivial, trivial, trivial⟩

theorem a18290 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0457.g18290 ⟨trivial, a18289, trivial⟩

theorem a18291 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0457.g18291 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18292 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0457.g18292 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18293 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0457.g18293 ⟨trivial, a18292, trivial⟩

theorem a18294 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0457.g18294 ⟨trivial, a18293, trivial, trivial, trivial, a18291, trivial⟩

theorem a18295 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0457.g18295 ⟨a18294, a18290, trivial, trivial, a18284, trivial⟩

theorem a18296 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0457.g18296 ⟨a18295, a18279, trivial⟩

theorem a18297 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0457.g18297 ⟨trivial, trivial, trivial, trivial⟩

theorem a18298 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0457.g18298 ⟨trivial, a18297, trivial⟩

theorem a18299 : GoodAt (mkPar 10 4) tab10 [1, 1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0457.g18299 ⟨trivial, a18298, trivial⟩

theorem a18300 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0457.g18300 ⟨a18299, a18296, trivial⟩

theorem a18301 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0457.g18301 ⟨trivial, trivial, trivial, trivial⟩

theorem a18302 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0457.g18302 ⟨trivial, a18301, trivial⟩

theorem a18303 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0457.g18303 ⟨trivial, trivial, trivial, trivial⟩

theorem a18304 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0457.g18304 ⟨trivial, a18303, trivial⟩

theorem a18305 : GoodAt (mkPar 10 4) tab10 [1, 2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0457.g18305 ⟨trivial, a18304, trivial⟩

theorem a18306 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0457.g18306 ⟨trivial, a18305, a18302, trivial⟩

theorem a18307 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0457.g18307 ⟨a18306, a18300, a18249, trivial⟩

theorem a18308 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0457.g18308 ⟨trivial, trivial, trivial, trivial⟩

theorem a18309 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0457.g18309 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18310 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0457.g18310 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18311 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0457.g18311 ⟨a18310, trivial, a18309, trivial⟩

theorem a18312 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0457.g18312 ⟨trivial, a18311, trivial⟩

theorem a18313 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0457.g18313 ⟨trivial, trivial, trivial, trivial⟩

theorem a18314 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0457.g18314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18315 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0457.g18315 ⟨trivial, a18314, trivial⟩

theorem a18316 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0457.g18316 ⟨trivial, a18315, trivial, trivial, a18313, trivial⟩

theorem a18317 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0457.g18317 ⟨a18316, a18312, a18308, trivial⟩

theorem a18318 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0457.g18318 ⟨a18317, trivial⟩

theorem a18319 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0457.g18319 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18320 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0458.g18320 ⟨trivial, trivial, a18319, trivial⟩

theorem a18321 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0458.g18321 ⟨trivial, trivial, a18320, trivial⟩

theorem a18322 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0458.g18322 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18323 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0458.g18323 ⟨trivial, trivial, trivial, trivial⟩

theorem a18324 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0458.g18324 ⟨trivial, a18323, trivial⟩

theorem a18325 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0458.g18325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18326 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0458.g18326 ⟨a18325, a18324, trivial, trivial, trivial, trivial, a18322, trivial⟩

theorem a18327 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0458.g18327 ⟨a18326, a18321, trivial⟩

theorem a18328 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0458.g18328 ⟨trivial, trivial, trivial, trivial⟩

theorem a18329 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0458.g18329 ⟨trivial, trivial, trivial, trivial⟩

theorem a18330 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0458.g18330 ⟨trivial, a18329, trivial⟩

theorem a18331 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0458.g18331 ⟨trivial, a18330, a18328, trivial⟩

theorem a18332 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0458.g18332 ⟨trivial, trivial, trivial, trivial⟩

theorem a18333 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0458.g18333 ⟨trivial, trivial, trivial, trivial⟩

theorem a18334 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0458.g18334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18335 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0458.g18335 ⟨a18334, trivial, a18333, trivial⟩

theorem a18336 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0458.g18336 ⟨trivial, a18335, trivial⟩

theorem a18337 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0458.g18337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18338 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0458.g18338 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18339 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0458.g18339 ⟨trivial, a18338, trivial⟩

theorem a18340 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0458.g18340 ⟨trivial, a18339, trivial, trivial, trivial, trivial, a18337, trivial⟩

theorem a18341 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0458.g18341 ⟨a18340, a18336, a18332, trivial⟩

theorem a18342 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0458.g18342 ⟨trivial, a18341, trivial⟩

theorem a18343 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0458.g18343 ⟨trivial, trivial, trivial, trivial⟩

theorem a18344 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0458.g18344 ⟨trivial, a18343, trivial⟩

theorem a18345 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0458.g18345 ⟨trivial, a18344, trivial, trivial⟩

theorem a18346 : GoodAt (mkPar 10 4) tab10 [2, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0458.g18346 ⟨trivial, trivial, trivial, trivial⟩

theorem a18347 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0458.g18347 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18348 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0458.g18348 ⟨trivial, a18347, trivial⟩

theorem a18349 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0458.g18349 ⟨trivial, a18348, trivial, trivial, trivial⟩

theorem a18350 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0458.g18350 ⟨trivial, a18349, trivial⟩

theorem a18351 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0458.g18351 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18352 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 10 Block0458.g18352 ⟨a18351, a18350, trivial, a18346, trivial, a18345, trivial⟩

theorem a18353 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0458.g18353 ⟨a18352, a18342, a18331, trivial, a18327, trivial⟩

theorem a18354 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0458.g18354 ⟨a18353, a18318, trivial⟩

theorem a18355 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0458.g18355 ⟨trivial, trivial, trivial, trivial⟩

theorem a18356 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0458.g18356 ⟨a18355, trivial, trivial⟩

theorem a18357 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0458.g18357 ⟨trivial, trivial, trivial, trivial⟩

theorem a18358 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0458.g18358 ⟨trivial, a18357, trivial⟩

theorem a18359 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0458.g18359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18360 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0459.g18360 ⟨a18359, a18358, trivial, trivial, trivial⟩

theorem a18361 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0459.g18361 ⟨a18360, a18356, trivial⟩

theorem a18362 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0459.g18362 ⟨trivial, trivial, trivial, trivial⟩

theorem a18363 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0459.g18363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18364 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0459.g18364 ⟨a18363, trivial, a18362, trivial⟩

theorem a18365 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0459.g18365 ⟨trivial, trivial, trivial, trivial⟩

theorem a18366 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0459.g18366 ⟨trivial, a18365, trivial⟩

theorem a18367 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0459.g18367 ⟨trivial, a18366, trivial⟩

theorem a18368 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0459.g18368 ⟨trivial, a18367, trivial⟩

theorem a18369 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0459.g18369 ⟨trivial, trivial, trivial, trivial⟩

theorem a18370 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0459.g18370 ⟨trivial, trivial, trivial, trivial⟩

theorem a18371 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0459.g18371 ⟨trivial, a18370, trivial⟩

theorem a18372 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0459.g18372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18373 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0459.g18373 ⟨a18372, a18371, a18369, trivial⟩

theorem a18374 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0459.g18374 ⟨trivial, a18373, trivial⟩

theorem a18375 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0459.g18375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18376 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0459.g18376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18377 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0459.g18377 ⟨trivial, a18376, trivial⟩

theorem a18378 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0459.g18378 ⟨trivial, a18377, trivial, trivial, trivial, trivial, a18375, trivial⟩

theorem a18379 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0459.g18379 ⟨a18378, a18374, a18368, trivial, trivial, a18364, trivial⟩

theorem a18380 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0459.g18380 ⟨a18379, a18361, trivial⟩

theorem a18381 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0459.g18381 ⟨trivial, trivial, trivial⟩

theorem a18382 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0459.g18382 ⟨trivial, a18381, trivial⟩

theorem a18383 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0459.g18383 ⟨a18382, a18380, trivial⟩

theorem a18384 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0459.g18384 ⟨trivial, trivial, trivial⟩

theorem a18385 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0459.g18385 ⟨trivial, a18384, trivial, trivial, trivial, trivial⟩

theorem a18386 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0459.g18386 ⟨a18385, trivial, trivial⟩

theorem a18387 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0459.g18387 ⟨trivial, trivial, trivial, trivial⟩

theorem a18388 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0459.g18388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18389 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0459.g18389 ⟨a18388, a18387, trivial⟩

theorem a18390 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0459.g18390 ⟨trivial, a18389, trivial⟩

theorem a18391 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0459.g18391 ⟨trivial, trivial, trivial, trivial⟩

theorem a18392 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0459.g18392 ⟨trivial, trivial, trivial, trivial⟩

theorem a18393 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0459.g18393 ⟨trivial, a18392, trivial⟩

theorem a18394 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0459.g18394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18395 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0459.g18395 ⟨a18394, a18393, trivial, trivial, trivial, trivial, trivial, a18391, trivial⟩

theorem a18396 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0459.g18396 ⟨a18395, a18390, a18386, trivial⟩

theorem a18397 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0459.g18397 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18398 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0459.g18398 ⟨a18397, trivial, trivial, trivial⟩

theorem a18399 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0459.g18399 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
