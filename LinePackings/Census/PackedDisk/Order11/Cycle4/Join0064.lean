module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0256
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0257
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0258
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0259
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0063

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a10240 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0256.g10240 ⟨trivial, a10239, trivial⟩

theorem a10241 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0256.g10241 ⟨trivial, a10240, trivial, trivial, trivial, trivial, trivial, a10238, trivial⟩

theorem a10242 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0256.g10242 ⟨a10241, a10236, trivial, trivial, trivial⟩

theorem a10243 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0256.g10243 ⟨trivial, a10242, trivial⟩

theorem a10244 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0256.g10244 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10245 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0256.g10245 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10246 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0256.g10246 ⟨trivial, a10245, trivial⟩

theorem a10247 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0256.g10247 ⟨trivial, a10246, trivial, trivial, trivial, a10244, trivial⟩

theorem a10248 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0256.g10248 ⟨a10247, a10243, trivial, trivial, trivial, a10232, trivial⟩

theorem a10249 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0256.g10249 ⟨a10248, a10225, a10190, trivial, trivial, trivial⟩

theorem a10250 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0256.g10250 ⟨a10249, a10186, trivial, trivial⟩

theorem a10251 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0256.g10251 ⟨trivial, trivial, trivial, trivial⟩

theorem a10252 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0256.g10252 ⟨trivial, a10251, trivial⟩

theorem a10253 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0256.g10253 ⟨trivial, trivial, trivial, trivial⟩

theorem a10254 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0256.g10254 ⟨a10253, trivial⟩

theorem a10255 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0256.g10255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a10254, trivial⟩

theorem a10256 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0256.g10256 ⟨a10255, trivial, trivial⟩

theorem a10257 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0256.g10257 ⟨trivial, trivial, trivial⟩

theorem a10258 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0256.g10258 ⟨trivial, trivial, trivial, trivial⟩

theorem a10259 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0256.g10259 ⟨trivial, a10258, trivial⟩

theorem a10260 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0256.g10260 ⟨trivial, a10259, trivial, trivial⟩

theorem a10261 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0256.g10261 ⟨trivial, trivial, trivial⟩

theorem a10262 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0256.g10262 ⟨a10261, trivial⟩

theorem a10263 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0256.g10263 ⟨trivial, a10262, trivial⟩

theorem a10264 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0256.g10264 ⟨trivial, trivial, trivial, trivial⟩

theorem a10265 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0256.g10265 ⟨a10264, trivial⟩

theorem a10266 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0256.g10266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a10265, trivial⟩

theorem a10267 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0256.g10267 ⟨a10266, a10263, trivial, trivial⟩

theorem a10268 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0256.g10268 ⟨trivial, a10267, trivial⟩

theorem a10269 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0256.g10269 ⟨trivial, trivial, trivial, trivial⟩

theorem a10270 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0256.g10270 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10271 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0256.g10271 ⟨trivial, a10270, trivial⟩

theorem a10272 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0256.g10272 ⟨trivial, a10271, trivial, trivial, trivial, trivial, a10269, trivial⟩

theorem a10273 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0256.g10273 ⟨a10272, a10268, a10260, a10257, trivial, trivial, a10256, trivial⟩

theorem a10274 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0256.g10274 ⟨a10273, a10252, trivial, trivial⟩

theorem a10275 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0256.g10275 ⟨trivial, trivial, trivial⟩

theorem a10276 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0256.g10276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10277 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0256.g10277 ⟨a10276, trivial, trivial, trivial, trivial, trivial⟩

theorem a10278 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0256.g10278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10279 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0256.g10279 ⟨trivial, a10278, trivial⟩

theorem a10280 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0257.g10280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10281 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0257.g10281 ⟨trivial, trivial, trivial, trivial, trivial, a10280, trivial⟩

theorem a10282 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0257.g10282 ⟨a10281, a10279, a10277, trivial⟩

theorem a10283 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0257.g10283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10284 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0257.g10284 ⟨trivial, trivial, trivial, a10283, trivial⟩

theorem a10285 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0257.g10285 ⟨a10284, a10282, trivial⟩

theorem a10286 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0257.g10286 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10287 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0257.g10287 ⟨trivial, trivial, trivial, trivial⟩

theorem a10288 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10288 ⟨trivial, a10287, trivial⟩

theorem a10289 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10289 ⟨trivial, a10288, trivial⟩

theorem a10290 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0257.g10290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10291 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0257.g10291 ⟨trivial, trivial, a10290, trivial⟩

theorem a10292 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0257.g10292 ⟨trivial, trivial, trivial, trivial⟩

theorem a10293 : GoodAt (mkPar 11 4) tab11 [5, 6, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10293 ⟨trivial, a10292, trivial⟩

theorem a10294 : GoodAt (mkPar 11 4) tab11 [6, 6, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0257.g10294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10295 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0257.g10295 ⟨a10294, a10293, trivial, trivial, trivial, trivial, a10291, trivial⟩

theorem a10296 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0257.g10296 ⟨a10295, a10289, trivial, a10286, trivial, trivial, a10285, trivial⟩

theorem a10297 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0257.g10297 ⟨a10296, trivial, trivial⟩

theorem a10298 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10298 ⟨trivial, a10297, trivial⟩

theorem a10299 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0257.g10299 ⟨trivial, trivial, trivial, trivial⟩

theorem a10300 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10300 ⟨trivial, a10299, trivial⟩

theorem a10301 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0257.g10301 ⟨trivial, trivial, trivial, trivial⟩

theorem a10302 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10302 ⟨trivial, a10301, trivial⟩

theorem a10303 : GoodAt (mkPar 11 4) tab11 [7, 1, 0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0257.g10303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10304 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0257.g10304 ⟨a10303, a10302, trivial, trivial, trivial, trivial, trivial, a10300, trivial⟩

theorem a10305 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0257.g10305 ⟨a10304, trivial, trivial⟩

theorem a10306 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0257.g10306 ⟨trivial, trivial, trivial, trivial⟩

theorem a10307 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10307 ⟨trivial, a10306, trivial⟩

theorem a10308 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0257.g10308 ⟨trivial, a10307, trivial, trivial⟩

theorem a10309 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0257.g10309 ⟨trivial, trivial, trivial⟩

theorem a10310 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10310 ⟨trivial, a10309, trivial⟩

theorem a10311 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10311 ⟨trivial, a10310, trivial⟩

theorem a10312 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0257.g10312 ⟨trivial, trivial, trivial, trivial⟩

theorem a10313 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10313 ⟨trivial, a10312, trivial⟩

theorem a10314 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0257.g10314 ⟨trivial, trivial, trivial, trivial⟩

theorem a10315 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10315 ⟨trivial, a10314, trivial⟩

theorem a10316 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0257.g10316 ⟨trivial, a10315, trivial, trivial, trivial, trivial, trivial, a10313, trivial⟩

theorem a10317 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0257.g10317 ⟨a10316, a10311, trivial, trivial⟩

theorem a10318 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0257.g10318 ⟨trivial, a10317, trivial⟩

theorem a10319 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0257.g10319 ⟨trivial, trivial, trivial, trivial⟩

theorem a10320 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0258.g10320 ⟨trivial, trivial, trivial⟩

theorem a10321 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0258.g10321 ⟨trivial, a10320, trivial, trivial, trivial⟩

theorem a10322 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0258.g10322 ⟨trivial, a10321, trivial⟩

theorem a10323 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0258.g10323 ⟨trivial, a10322, trivial, trivial, trivial, trivial, trivial, a10319, trivial⟩

theorem a10324 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0258.g10324 ⟨a10323, a10318, trivial, a10308, trivial, trivial, a10305, trivial⟩

theorem a10325 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0258.g10325 ⟨a10324, a10298, trivial, trivial, trivial⟩

theorem a10326 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0258.g10326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10327 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0258.g10327 ⟨trivial, a10326, trivial⟩

theorem a10328 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0258.g10328 ⟨a10327, a10325, trivial⟩

theorem a10329 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0258.g10329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10330 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0258.g10330 ⟨a10329, trivial, trivial⟩

theorem a10331 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0258.g10331 ⟨trivial, a10330, trivial⟩

theorem a10332 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0258.g10332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10333 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0258.g10333 ⟨a10332, a10331, trivial, trivial, trivial⟩

theorem a10334 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0258.g10334 ⟨trivial, trivial, trivial, trivial⟩

theorem a10335 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0258.g10335 ⟨trivial, trivial, trivial, trivial⟩

theorem a10336 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0258.g10336 ⟨trivial, a10335, trivial⟩

theorem a10337 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0258.g10337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a10336, trivial⟩

theorem a10338 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0258.g10338 ⟨a10337, trivial, trivial, trivial⟩

theorem a10339 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0258.g10339 ⟨trivial, a10338, trivial⟩

theorem a10340 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0258.g10340 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10341 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0258.g10341 ⟨trivial, a10340, trivial⟩

theorem a10342 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0258.g10342 ⟨trivial, a10341, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10343 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0258.g10343 ⟨a10342, a10339, a10334, trivial, trivial, trivial⟩

theorem a10344 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0258.g10344 ⟨trivial, a10343, trivial⟩

theorem a10345 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0258.g10345 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10346 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0258.g10346 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10347 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0258.g10347 ⟨trivial, a10346, trivial⟩

theorem a10348 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0258.g10348 ⟨trivial, a10347, trivial, trivial, trivial, trivial, trivial⟩

theorem a10349 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0258.g10349 ⟨trivial, a10348, trivial⟩

theorem a10350 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0258.g10350 ⟨trivial, a10349, trivial, trivial, trivial, trivial, a10345, trivial⟩

theorem a10351 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0258.g10351 ⟨a10350, a10344, trivial, trivial, trivial, trivial, a10333, trivial⟩

theorem a10352 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0258.g10352 ⟨a10351, a10328, a10275, trivial, a10274, trivial⟩

theorem a10353 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0258.g10353 ⟨a10352, a10250, trivial⟩

theorem a10354 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0258.g10354 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10355 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0258.g10355 ⟨a10354, trivial, trivial, trivial⟩

theorem a10356 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0258.g10356 ⟨trivial, a10355, trivial⟩

theorem a10357 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0258.g10357 ⟨trivial, a10356, trivial, trivial, trivial, trivial⟩

theorem a10358 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0258.g10358 ⟨a10357, trivial, trivial, trivial⟩

theorem a10359 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0258.g10359 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10360 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0259.g10360 ⟨trivial, a10359, trivial⟩

theorem a10361 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0259.g10361 ⟨trivial, a10360, trivial, trivial, trivial, trivial⟩

theorem a10362 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0259.g10362 ⟨a10361, a10358, trivial⟩

theorem a10363 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0259.g10363 ⟨a10362, trivial⟩

theorem a10364 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0259.g10364 ⟨a10363, a10353, trivial⟩

theorem a10365 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0259.g10365 ⟨trivial, trivial, trivial⟩

theorem a10366 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0259.g10366 ⟨trivial, a10365, trivial, trivial⟩

theorem a10367 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0259.g10367 ⟨a10366, trivial, trivial⟩

theorem a10368 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0259.g10368 ⟨trivial, trivial, trivial, trivial⟩

theorem a10369 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0259.g10369 ⟨trivial, trivial, trivial, trivial⟩

theorem a10370 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0259.g10370 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10371 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0259.g10371 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10372 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0259.g10372 ⟨a10371, trivial, trivial, trivial, trivial⟩

theorem a10373 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0259.g10373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10374 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0259.g10374 ⟨a10373, trivial, a10372, trivial⟩

theorem a10375 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0259.g10375 ⟨trivial, a10374, trivial⟩

theorem a10376 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0259.g10376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10377 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0259.g10377 ⟨trivial, trivial, a10376, trivial⟩

theorem a10378 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0259.g10378 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10379 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0259.g10379 ⟨trivial, a10378, trivial⟩

theorem a10380 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0259.g10380 ⟨trivial, a10379, trivial, trivial, trivial, trivial, trivial, a10377, trivial⟩

theorem a10381 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0259.g10381 ⟨a10380, a10375, a10370, trivial, trivial⟩

theorem a10382 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0259.g10382 ⟨trivial, a10381, trivial⟩

theorem a10383 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0259.g10383 ⟨trivial, trivial, trivial, trivial⟩

theorem a10384 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0259.g10384 ⟨trivial, a10383, trivial⟩

theorem a10385 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0259.g10385 ⟨trivial, a10384, trivial, trivial, trivial, trivial⟩

theorem a10386 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0259.g10386 ⟨trivial, a10385, trivial⟩

theorem a10387 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0259.g10387 ⟨trivial, a10386, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10388 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 3 Block0259.g10388 ⟨a10387, a10382, a10369, a10368, trivial, trivial, trivial⟩

theorem a10389 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0259.g10389 ⟨a10388, a10367, trivial, trivial⟩

theorem a10390 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0259.g10390 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10391 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0259.g10391 ⟨trivial, a10390, trivial⟩

theorem a10392 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0259.g10392 ⟨trivial, a10391, trivial⟩

theorem a10393 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0259.g10393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10394 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0259.g10394 ⟨a10393, a10392, trivial, trivial, trivial⟩

theorem a10395 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0259.g10395 ⟨trivial, a10394, trivial⟩

theorem a10396 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0259.g10396 ⟨trivial, a10395, trivial⟩

theorem a10397 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0259.g10397 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10398 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0259.g10398 ⟨a10397, trivial, trivial, trivial⟩

theorem a10399 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0259.g10399 ⟨trivial, a10398, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
