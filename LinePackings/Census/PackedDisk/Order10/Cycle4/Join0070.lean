module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0280
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0281
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0282
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0283
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0065
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0067
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0068
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0069

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a11200 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0280.g11200 ⟨a11199, a11198, trivial, trivial⟩

theorem a11201 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0280.g11201 ⟨trivial, trivial, trivial, trivial⟩

theorem a11202 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0280.g11202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11203 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0280.g11203 ⟨a11202, trivial, a11201, trivial⟩

theorem a11204 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11204 ⟨trivial, a11203, trivial⟩

theorem a11205 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0280.g11205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11206 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0280.g11206 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11207 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11207 ⟨trivial, a11206, trivial⟩

theorem a11208 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0280.g11208 ⟨trivial, a11207, trivial, trivial, trivial, a11205, trivial⟩

theorem a11209 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0280.g11209 ⟨a11208, a11204, a11200, trivial⟩

theorem a11210 : GoodAt (mkPar 10 4) tab10 [2, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11210 ⟨trivial, a11209, trivial⟩

theorem a11211 : GoodAt (mkPar 10 4) tab10 [3, 4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0280.g11211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11212 : GoodAt (mkPar 10 4) tab10 [4, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0280.g11212 ⟨a11211, a11210, trivial, a11196, trivial⟩

theorem a11213 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0280.g11213 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11214 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0280.g11214 ⟨trivial, trivial, a11213, trivial⟩

theorem a11215 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11215 ⟨trivial, a11214, trivial⟩

theorem a11216 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0280.g11216 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11217 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0280.g11217 ⟨a11216, a11215, trivial, trivial, trivial⟩

theorem a11218 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0280.g11218 ⟨a11217, trivial⟩

theorem a11219 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0280.g11219 ⟨trivial, trivial, trivial, trivial⟩

theorem a11220 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0280.g11220 ⟨trivial, trivial, trivial, trivial⟩

theorem a11221 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11221 ⟨trivial, a11220, trivial⟩

theorem a11222 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0280.g11222 ⟨trivial, a11221, trivial, trivial, trivial, trivial, trivial⟩

theorem a11223 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0280.g11223 ⟨a11222, a11219, trivial⟩

theorem a11224 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11224 ⟨trivial, a11223, trivial⟩

theorem a11225 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0280.g11225 ⟨trivial, trivial, trivial⟩

theorem a11226 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0280.g11226 ⟨trivial, trivial, trivial, trivial⟩

theorem a11227 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11227 ⟨trivial, a11226, trivial⟩

theorem a11228 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0280.g11228 ⟨trivial, a11227, trivial, trivial⟩

theorem a11229 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11229 ⟨trivial, a11228, trivial⟩

theorem a11230 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0280.g11230 ⟨trivial, a11229, trivial, trivial, a11225, trivial⟩

theorem a11231 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0280.g11231 ⟨a11230, a11224, a11218, trivial⟩

theorem a11232 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0280.g11232 ⟨trivial, trivial, trivial⟩

theorem a11233 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0280.g11233 ⟨trivial, trivial, a11232, trivial⟩

theorem a11234 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0280.g11234 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11235 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0280.g11235 ⟨a11234, trivial, trivial⟩

theorem a11236 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0280.g11236 ⟨trivial, trivial, trivial, trivial⟩

theorem a11237 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0280.g11237 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11238 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11238 ⟨trivial, a11237, trivial⟩

theorem a11239 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0280.g11239 ⟨trivial, a11238, trivial, trivial⟩

theorem a11240 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0281.g11240 ⟨trivial, trivial, trivial, trivial⟩

theorem a11241 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11241 ⟨trivial, a11240, trivial⟩

theorem a11242 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0281.g11242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11243 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0281.g11243 ⟨a11242, a11241, a11239, trivial, trivial, a11236, trivial⟩

theorem a11244 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0281.g11244 ⟨a11243, a11235, trivial⟩

theorem a11245 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0281.g11245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11246 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0281.g11246 ⟨a11245, trivial, trivial⟩

theorem a11247 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11247 ⟨trivial, a11246, trivial⟩

theorem a11248 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0281.g11248 ⟨trivial, trivial, trivial, trivial⟩

theorem a11249 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0281.g11249 ⟨trivial, trivial, trivial, trivial⟩

theorem a11250 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11250 ⟨trivial, a11249, trivial⟩

theorem a11251 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0281.g11251 ⟨trivial, a11250, trivial, trivial⟩

theorem a11252 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0281.g11252 ⟨trivial, trivial, trivial, trivial⟩

theorem a11253 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11253 ⟨trivial, a11252, trivial⟩

theorem a11254 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0281.g11254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11255 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0281.g11255 ⟨a11254, a11253, a11251, trivial, trivial, a11248, trivial⟩

theorem a11256 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0281.g11256 ⟨a11255, a11247, a11244, trivial⟩

theorem a11257 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11257 ⟨trivial, a11256, trivial⟩

theorem a11258 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0281.g11258 ⟨trivial, trivial, trivial⟩

theorem a11259 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0281.g11259 ⟨trivial, trivial, trivial, a11258, trivial⟩

theorem a11260 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0281.g11260 ⟨trivial, trivial, trivial, trivial⟩

theorem a11261 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0281.g11261 ⟨trivial, trivial, trivial, trivial⟩

theorem a11262 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11262 ⟨trivial, a11261, trivial⟩

theorem a11263 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0281.g11263 ⟨trivial, a11262, trivial, trivial⟩

theorem a11264 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0281.g11264 ⟨trivial, trivial, trivial, trivial⟩

theorem a11265 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11265 ⟨trivial, a11264, trivial⟩

theorem a11266 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0281.g11266 ⟨trivial, a11265, trivial, a11263, trivial⟩

theorem a11267 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11267 ⟨trivial, a11266, trivial⟩

theorem a11268 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0281.g11268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11269 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0281.g11269 ⟨a11268, a11267, a11260, trivial, trivial, trivial, a11259, trivial⟩

theorem a11270 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0281.g11270 ⟨a11269, a11257, a11233, a11231, trivial⟩

theorem a11271 : GoodAt (mkPar 10 4) tab10 [0, 1, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0281.g11271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11272 : GoodAt (mkPar 10 4) tab10 [1, 6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11272 ⟨trivial, a11271, trivial⟩

theorem a11273 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0281.g11273 ⟨a11272, a11270, trivial⟩

theorem a11274 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0281.g11274 ⟨trivial, trivial, trivial⟩

theorem a11275 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11275 ⟨trivial, a11274, trivial⟩

theorem a11276 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0281.g11276 ⟨trivial, a11275, trivial, trivial, trivial⟩

theorem a11277 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0281.g11277 ⟨trivial, trivial, trivial⟩

theorem a11278 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11278 ⟨trivial, a11277, trivial⟩

theorem a11279 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0281.g11279 ⟨trivial, trivial, trivial, a11278, trivial⟩

theorem a11280 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11280 ⟨trivial, a11279, trivial⟩

theorem a11281 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0282.g11281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11282 : GoodAt (mkPar 10 4) tab10 [0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0282.g11282 ⟨a11281, a11280, trivial, trivial, a11276, trivial⟩

theorem a11283 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11283 ⟨trivial, trivial, trivial, trivial⟩

theorem a11284 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0282.g11284 ⟨a11283, trivial⟩

theorem a11285 : GoodAt (mkPar 10 4) tab10 [0, 3, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0282.g11285 ⟨trivial, a11284, trivial, trivial, trivial⟩

theorem a11286 : GoodAt (mkPar 10 4) tab10 [3, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0282.g11286 ⟨trivial, trivial, a11285, trivial⟩

theorem a11287 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0282.g11287 ⟨trivial, trivial, trivial⟩

theorem a11288 : GoodAt (mkPar 10 4) tab10 [0, 4, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0282.g11288 ⟨trivial, a11287, trivial, trivial, trivial⟩

theorem a11289 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 4, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0282.g11289 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11290 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 4, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0282.g11290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11291 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 4, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11291 ⟨trivial, a11290, trivial⟩

theorem a11292 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0282.g11292 ⟨trivial, a11291, trivial, a11289, trivial⟩

theorem a11293 : GoodAt (mkPar 10 4) tab10 [2, 4, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11293 ⟨trivial, a11292, trivial⟩

theorem a11294 : GoodAt (mkPar 10 4) tab10 [4, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0282.g11294 ⟨trivial, a11293, trivial, a11288, trivial⟩

theorem a11295 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11295 ⟨trivial, trivial, trivial, trivial⟩

theorem a11296 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11296 ⟨trivial, a11295, trivial⟩

theorem a11297 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0282.g11297 ⟨trivial, a11296, trivial, trivial, trivial⟩

theorem a11298 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11298 ⟨trivial, trivial, trivial, trivial⟩

theorem a11299 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0282.g11299 ⟨trivial, a11298, trivial, trivial⟩

theorem a11300 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0282.g11300 ⟨trivial, trivial, trivial⟩

theorem a11301 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0282.g11301 ⟨trivial, a11300, trivial, trivial⟩

theorem a11302 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11302 ⟨trivial, trivial, trivial, trivial⟩

theorem a11303 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11303 ⟨trivial, a11302, trivial⟩

theorem a11304 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0282.g11304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11305 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0282.g11305 ⟨a11304, a11303, a11301, a11299, trivial⟩

theorem a11306 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11306 ⟨trivial, a11305, trivial⟩

theorem a11307 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0282.g11307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11308 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0282.g11308 ⟨a11307, a11306, trivial, trivial, a11297, trivial⟩

theorem a11309 : GoodAt (mkPar 10 4) tab10 [6, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11309 ⟨trivial, a11308, trivial⟩

theorem a11310 : GoodAt (mkPar 10 4) tab10 [0, 7, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0282.g11310 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11311 : GoodAt (mkPar 10 4) tab10 [4, 7, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11311 ⟨trivial, trivial, trivial, trivial⟩

theorem a11312 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 6, 7, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0282.g11312 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11313 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 7, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0282.g11313 ⟨a11312, trivial⟩

theorem a11314 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0282.g11314 ⟨a11313, trivial, trivial, trivial, trivial, trivial⟩

theorem a11315 : GoodAt (mkPar 10 4) tab10 [6, 7, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0282.g11315 ⟨a11314, trivial⟩

theorem a11316 : GoodAt (mkPar 10 4) tab10 [7, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 46 Block0282.g11316 ⟨a11315, trivial, a11311, trivial, trivial, trivial, a11310, trivial⟩

theorem a11317 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block0282.g11317 ⟨a11316, a11309, trivial, a11294, a11286, trivial, trivial, a11282, trivial⟩

theorem a11318 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block0282.g11318 ⟨a11317, a11273, trivial, a11212, a11191, trivial, trivial, a11185, trivial⟩

theorem a11319 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0282.g11319 ⟨a11318, a11141, trivial, a10988, trivial, trivial, a10953, trivial⟩

theorem a11320 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0283.g11320 ⟨a11319, a10818, a10557, trivial⟩

theorem a11321 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0283.g11321 ⟨trivial, trivial, trivial⟩

theorem a11322 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0283.g11322 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11323 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0283.g11323 ⟨a11322, a11321, trivial⟩

theorem a11324 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11324 ⟨trivial, a11323, trivial⟩

theorem a11325 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0283.g11325 ⟨a11324, trivial⟩

theorem a11326 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0283.g11326 ⟨trivial, trivial, trivial⟩

theorem a11327 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0283.g11327 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11328 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0283.g11328 ⟨a11327, trivial, trivial⟩

theorem a11329 : GoodAt (mkPar 10 4) tab10 [1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11329 ⟨trivial, a11328, trivial⟩

theorem a11330 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0283.g11330 ⟨trivial, a11329, a11326, trivial⟩

theorem a11331 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0283.g11331 ⟨a11330, a11325, trivial⟩

theorem a11332 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0283.g11332 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11333 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0283.g11333 ⟨a11332, trivial, trivial⟩

theorem a11334 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0283.g11334 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11335 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0283.g11335 ⟨trivial, trivial, trivial, trivial, a11334, trivial⟩

theorem a11336 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0283.g11336 ⟨a11335, trivial, a11333, trivial⟩

theorem a11337 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11337 ⟨trivial, a11336, trivial⟩

theorem a11338 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0283.g11338 ⟨trivial, trivial, trivial⟩

theorem a11339 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0283.g11339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11340 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0283.g11340 ⟨a11339, trivial, a11338, trivial⟩

theorem a11341 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0283.g11341 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11342 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0283.g11342 ⟨a11341, trivial, trivial, trivial, trivial⟩

theorem a11343 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11343 ⟨trivial, a11342, trivial⟩

theorem a11344 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0283.g11344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11345 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0283.g11345 ⟨a11344, a11343, trivial, trivial, trivial, a11340, trivial⟩

theorem a11346 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0283.g11346 ⟨a11345, a11337, trivial, trivial, trivial⟩

theorem a11347 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0283.g11347 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11348 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0283.g11348 ⟨a11347, trivial, trivial, trivial⟩

theorem a11349 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11349 ⟨trivial, a11348, trivial⟩

theorem a11350 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0283.g11350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11351 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0283.g11351 ⟨a11350, a11349, trivial, trivial, trivial, trivial⟩

theorem a11352 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0283.g11352 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11353 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11353 ⟨trivial, a11352, trivial⟩

theorem a11354 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0283.g11354 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11355 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0283.g11355 ⟨a11354, a11353, trivial, trivial, trivial, trivial⟩

theorem a11356 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11356 ⟨trivial, a11355, trivial⟩

theorem a11357 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0283.g11357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11358 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0283.g11358 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11359 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11359 ⟨trivial, a11358, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
