module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0956
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0957
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0958
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0959
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0238

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a38240 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0956.g38240 ⟨a38239, a38238, trivial⟩

theorem a38241 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0956.g38241 ⟨a38240, trivial⟩

theorem a38242 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0956.g38242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38243 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0956.g38243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38244 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0956.g38244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a38243, trivial⟩

theorem a38245 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0956.g38245 ⟨a38244, trivial, trivial, a38242, trivial⟩

theorem a38246 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0956.g38246 ⟨trivial, a38245, trivial⟩

theorem a38247 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0956.g38247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38248 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0956.g38248 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38249 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0956.g38249 ⟨trivial, a38248, trivial⟩

theorem a38250 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0956.g38250 ⟨trivial, a38249, trivial, trivial, trivial, trivial, a38247, trivial⟩

theorem a38251 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0956.g38251 ⟨a38250, a38246, trivial, trivial, trivial⟩

theorem a38252 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0956.g38252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38253 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0956.g38253 ⟨trivial, a38252, trivial⟩

theorem a38254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0956.g38254 ⟨trivial, a38253, trivial, trivial, trivial, trivial⟩

theorem a38255 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0956.g38255 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38256 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0956.g38256 ⟨trivial, a38255, trivial⟩

theorem a38257 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0956.g38257 ⟨trivial, a38256, trivial, trivial, trivial, a38254, trivial⟩

theorem a38258 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0956.g38258 ⟨a38257, a38251, trivial⟩

theorem a38259 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0956.g38259 ⟨a38258, trivial⟩

theorem a38260 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0956.g38260 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38261 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0956.g38261 ⟨trivial, a38260, trivial⟩

theorem a38262 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0956.g38262 ⟨trivial, a38261, trivial, trivial, trivial⟩

theorem a38263 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0956.g38263 ⟨trivial, a38262, trivial⟩

theorem a38264 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0956.g38264 ⟨a38263, trivial⟩

theorem a38265 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0956.g38265 ⟨a38264, a38259, a38241, trivial, trivial⟩

theorem a38266 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0956.g38266 ⟨a38265, a38234, trivial⟩

theorem a38267 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0956.g38267 ⟨a38266, trivial⟩

theorem a38268 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0956.g38268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38269 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0956.g38269 ⟨a38268, trivial, trivial, trivial⟩

theorem a38270 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0956.g38270 ⟨trivial, trivial, a38269, trivial⟩

theorem a38271 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0956.g38271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38272 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0956.g38272 ⟨a38271, trivial, trivial, trivial⟩

theorem a38273 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0956.g38273 ⟨trivial, a38272, trivial⟩

theorem a38274 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0956.g38274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38275 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0956.g38275 ⟨a38274, a38273, trivial, trivial, trivial⟩

theorem a38276 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0956.g38276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38277 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0956.g38277 ⟨a38276, a38275, trivial⟩

theorem a38278 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0956.g38278 ⟨trivial, a38277, trivial⟩

theorem a38279 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0956.g38279 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38280 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0957.g38280 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38281 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0957.g38281 ⟨trivial, trivial, a38280, trivial⟩

theorem a38282 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0957.g38282 ⟨trivial, a38281, trivial⟩

theorem a38283 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 382 Block0957.g38283 ⟨trivial, a38282, trivial, trivial, trivial, trivial, trivial, trivial, a38279, trivial⟩

theorem a38284 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0957.g38284 ⟨a38283, a38278, trivial, trivial, trivial, a38270, trivial⟩

theorem a38285 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0957.g38285 ⟨a38284, trivial, trivial⟩

theorem a38286 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0957.g38286 ⟨trivial, a38285, trivial⟩

theorem a38287 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0957.g38287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38288 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0957.g38288 ⟨a38287, trivial, trivial⟩

theorem a38289 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0957.g38289 ⟨trivial, trivial, trivial, trivial⟩

theorem a38290 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0957.g38290 ⟨trivial, trivial, a38289, trivial⟩

theorem a38291 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0957.g38291 ⟨trivial, trivial, trivial, trivial⟩

theorem a38292 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0957.g38292 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a38291, trivial⟩

theorem a38293 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0957.g38293 ⟨a38292, trivial, trivial, trivial⟩

theorem a38294 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0957.g38294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38295 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0957.g38295 ⟨a38294, a38293, trivial⟩

theorem a38296 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0957.g38296 ⟨trivial, a38295, trivial⟩

theorem a38297 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0957.g38297 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38298 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0957.g38298 ⟨trivial, trivial, a38297, trivial⟩

theorem a38299 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0957.g38299 ⟨trivial, a38298, trivial⟩

theorem a38300 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0957.g38300 ⟨trivial, a38299, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38301 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0957.g38301 ⟨a38300, a38296, trivial, trivial⟩

theorem a38302 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0957.g38302 ⟨trivial, a38301, trivial⟩

theorem a38303 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0957.g38303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38304 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0957.g38304 ⟨trivial, trivial, a38303, trivial⟩

theorem a38305 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0957.g38305 ⟨trivial, a38304, trivial⟩

theorem a38306 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0957.g38306 ⟨trivial, a38305, trivial, trivial, trivial⟩

theorem a38307 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0957.g38307 ⟨a38306, trivial⟩

theorem a38308 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0957.g38308 ⟨trivial, a38307, trivial, trivial, trivial, trivial, trivial⟩

theorem a38309 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0957.g38309 ⟨a38308, a38302, a38290, trivial, a38288, trivial⟩

theorem a38310 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0957.g38310 ⟨a38309, a38286, trivial, trivial⟩

theorem a38311 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0957.g38311 ⟨a38310, a38267, trivial⟩

theorem a38312 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0957.g38312 ⟨trivial, trivial, trivial⟩

theorem a38313 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0957.g38313 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38314 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0957.g38314 ⟨trivial, a38313, trivial⟩

theorem a38315 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0957.g38315 ⟨trivial, a38314, trivial⟩

theorem a38316 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0957.g38316 ⟨trivial, a38315, trivial, trivial⟩

theorem a38317 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0957.g38317 ⟨trivial, a38316, trivial⟩

theorem a38318 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0957.g38318 ⟨trivial, trivial, trivial, trivial⟩

theorem a38319 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0957.g38319 ⟨a38318, trivial⟩

theorem a38320 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0958.g38320 ⟨trivial, a38319, trivial, trivial⟩

theorem a38321 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0958.g38321 ⟨trivial, trivial, a38320, trivial⟩

theorem a38322 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0958.g38322 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38323 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0958.g38323 ⟨trivial, trivial, a38322, trivial⟩

theorem a38324 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0958.g38324 ⟨trivial, a38323, trivial⟩

theorem a38325 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0958.g38325 ⟨trivial, a38324, trivial, trivial, trivial⟩

theorem a38326 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0958.g38326 ⟨trivial, a38325, trivial⟩

theorem a38327 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0958.g38327 ⟨trivial, a38326, trivial⟩

theorem a38328 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0958.g38328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38329 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 47 Block0958.g38329 ⟨a38328, a38327, trivial, a38321, trivial, trivial, trivial, trivial, trivial⟩

theorem a38330 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0958.g38330 ⟨a38329, a38317, trivial, trivial, a38312, trivial⟩

theorem a38331 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0958.g38331 ⟨a38330, trivial, trivial⟩

theorem a38332 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0958.g38332 ⟨trivial, trivial, trivial⟩

theorem a38333 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0958.g38333 ⟨trivial, a38332, trivial⟩

theorem a38334 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0958.g38334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38335 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0958.g38335 ⟨a38334, a38333, trivial, trivial⟩

theorem a38336 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0958.g38336 ⟨trivial, trivial, trivial, trivial⟩

theorem a38337 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0958.g38337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38338 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0958.g38338 ⟨trivial, a38337, trivial⟩

theorem a38339 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0958.g38339 ⟨trivial, a38338, trivial⟩

theorem a38340 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0958.g38340 ⟨trivial, a38339, trivial, trivial, trivial, trivial, trivial⟩

theorem a38341 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0958.g38341 ⟨a38340, trivial, trivial⟩

theorem a38342 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0958.g38342 ⟨trivial, a38341, trivial⟩

theorem a38343 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0958.g38343 ⟨trivial, trivial, trivial, trivial⟩

theorem a38344 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0958.g38344 ⟨trivial, a38343, trivial⟩

theorem a38345 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0958.g38345 ⟨trivial, a38344, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38346 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0958.g38346 ⟨a38345, a38342, a38336, trivial, trivial, a38335, trivial⟩

theorem a38347 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0958.g38347 ⟨a38346, a38331, trivial⟩

theorem a38348 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0958.g38348 ⟨trivial, trivial, trivial, trivial⟩

theorem a38349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0958.g38349 ⟨trivial, a38348, trivial⟩

theorem a38350 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0958.g38350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38351 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0958.g38351 ⟨a38350, trivial, trivial, trivial⟩

theorem a38352 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0958.g38352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38353 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0958.g38353 ⟨a38352, a38351, trivial⟩

theorem a38354 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0958.g38354 ⟨trivial, a38353, trivial⟩

theorem a38355 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0958.g38355 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38356 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0958.g38356 ⟨trivial, trivial, a38355, trivial⟩

theorem a38357 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0958.g38357 ⟨trivial, a38356, trivial⟩

theorem a38358 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0958.g38358 ⟨trivial, a38357, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38359 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0958.g38359 ⟨a38358, a38354, trivial, trivial, trivial, a38349, trivial⟩

theorem a38360 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0959.g38360 ⟨a38359, trivial, trivial⟩

theorem a38361 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0959.g38361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38362 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0959.g38362 ⟨a38361, trivial, trivial, trivial⟩

theorem a38363 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0959.g38363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38364 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0959.g38364 ⟨a38363, trivial, a38362, trivial⟩

theorem a38365 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0959.g38365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38366 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0959.g38366 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38367 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0959.g38367 ⟨a38366, a38365, trivial⟩

theorem a38368 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38368 ⟨trivial, a38367, trivial⟩

theorem a38369 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38369 ⟨trivial, a38368, trivial⟩

theorem a38370 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38370 ⟨trivial, a38369, trivial⟩

theorem a38371 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0959.g38371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38372 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0959.g38372 ⟨a38371, trivial, trivial, trivial⟩

theorem a38373 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0959.g38373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38374 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0959.g38374 ⟨a38373, a38372, trivial⟩

theorem a38375 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38375 ⟨trivial, a38374, trivial⟩

theorem a38376 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0959.g38376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38377 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0959.g38377 ⟨trivial, trivial, trivial, a38376, trivial⟩

theorem a38378 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0959.g38378 ⟨trivial, trivial, trivial, trivial⟩

theorem a38379 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38379 ⟨trivial, a38378, trivial⟩

theorem a38380 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38380 ⟨trivial, a38379, trivial⟩

theorem a38381 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38381 ⟨trivial, a38380, trivial⟩

theorem a38382 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0959.g38382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38383 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0959.g38383 ⟨trivial, trivial, a38382, trivial⟩

theorem a38384 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38384 ⟨trivial, a38383, trivial⟩

theorem a38385 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0959.g38385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38386 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block0959.g38386 ⟨a38385, a38384, trivial, a38381, trivial, trivial, trivial, trivial, a38377, trivial⟩

theorem a38387 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0959.g38387 ⟨a38386, a38375, a38370, trivial, trivial, a38364, trivial⟩

theorem a38388 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0959.g38388 ⟨a38387, trivial, trivial⟩

theorem a38389 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38389 ⟨trivial, a38388, trivial⟩

theorem a38390 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0959.g38390 ⟨trivial, trivial, trivial, trivial⟩

theorem a38391 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38391 ⟨trivial, a38390, trivial⟩

theorem a38392 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38392 ⟨trivial, a38391, trivial⟩

theorem a38393 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0959.g38393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38394 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0959.g38394 ⟨a38393, a38392, trivial, trivial⟩

theorem a38395 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0959.g38395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38396 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0959.g38396 ⟨a38395, trivial, trivial, trivial⟩

theorem a38397 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38397 ⟨trivial, a38396, trivial⟩

theorem a38398 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0959.g38398 ⟨trivial, a38397, trivial⟩

theorem a38399 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0959.g38399 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
