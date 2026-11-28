module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0280
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0281
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0282
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0283
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0069

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a11200 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0280.g11200 ⟨a11199, a11198, a11196, trivial⟩

theorem a11201 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11201 ⟨trivial, a11200, trivial⟩

theorem a11202 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11202 ⟨trivial, a11201, trivial⟩

theorem a11203 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11203 ⟨trivial, a11202, trivial⟩

theorem a11204 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0280.g11204 ⟨trivial, trivial, trivial, trivial⟩

theorem a11205 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0280.g11205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11206 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11206 ⟨trivial, a11205, trivial⟩

theorem a11207 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0280.g11207 ⟨trivial, trivial, a11206, trivial⟩

theorem a11208 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11208 ⟨trivial, a11207, trivial⟩

theorem a11209 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0280.g11209 ⟨trivial, a11208, trivial, trivial, trivial, trivial, trivial, a11204, trivial⟩

theorem a11210 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0280.g11210 ⟨a11209, a11203, trivial, trivial, trivial, trivial, trivial⟩

theorem a11211 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0280.g11211 ⟨a11210, trivial, trivial⟩

theorem a11212 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0280.g11212 ⟨trivial, trivial, trivial, trivial⟩

theorem a11213 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0280.g11213 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11214 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0280.g11214 ⟨a11213, a11212, trivial⟩

theorem a11215 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11215 ⟨trivial, a11214, trivial⟩

theorem a11216 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11216 ⟨trivial, a11215, trivial⟩

theorem a11217 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0280.g11217 ⟨trivial, trivial, trivial⟩

theorem a11218 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11218 ⟨trivial, a11217, trivial⟩

theorem a11219 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11219 ⟨trivial, a11218, trivial⟩

theorem a11220 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11220 ⟨trivial, a11219, trivial⟩

theorem a11221 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0280.g11221 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11222 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0280.g11222 ⟨a11221, trivial, trivial⟩

theorem a11223 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11223 ⟨trivial, a11222, trivial⟩

theorem a11224 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11224 ⟨trivial, a11223, trivial⟩

theorem a11225 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11225 ⟨trivial, a11224, trivial⟩

theorem a11226 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0280.g11226 ⟨trivial, trivial, trivial, trivial⟩

theorem a11227 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0280.g11227 ⟨trivial, trivial, trivial⟩

theorem a11228 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0280.g11228 ⟨trivial, trivial, a11227, trivial⟩

theorem a11229 : GoodAt (mkPar 11 4) tab11 [7, 6, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11229 ⟨trivial, a11228, trivial⟩

theorem a11230 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 382 Block0280.g11230 ⟨trivial, a11229, trivial, trivial, trivial, trivial, trivial, trivial, a11226, trivial⟩

theorem a11231 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0280.g11231 ⟨a11230, a11225, a11220, trivial, trivial, trivial, a11216, trivial⟩

theorem a11232 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0280.g11232 ⟨a11231, trivial, trivial⟩

theorem a11233 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0280.g11233 ⟨trivial, a11232, trivial⟩

theorem a11234 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0280.g11234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11235 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0280.g11235 ⟨a11234, trivial, trivial⟩

theorem a11236 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0280.g11236 ⟨trivial, trivial, trivial, trivial⟩

theorem a11237 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0280.g11237 ⟨trivial, trivial, trivial, trivial⟩

theorem a11238 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0280.g11238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11239 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0280.g11239 ⟨a11238, trivial, trivial⟩

theorem a11240 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11240 ⟨trivial, a11239, trivial⟩

theorem a11241 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11241 ⟨trivial, a11240, trivial⟩

theorem a11242 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11242 ⟨trivial, a11241, trivial⟩

theorem a11243 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0281.g11243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11244 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0281.g11244 ⟨a11243, a11242, trivial, trivial⟩

theorem a11245 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11245 ⟨trivial, a11244, trivial⟩

theorem a11246 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0281.g11246 ⟨trivial, trivial, trivial, trivial⟩

theorem a11247 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 5, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0281.g11247 ⟨trivial, trivial, trivial⟩

theorem a11248 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11248 ⟨trivial, a11247, trivial⟩

theorem a11249 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0281.g11249 ⟨trivial, a11248, trivial, trivial, trivial⟩

theorem a11250 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11250 ⟨trivial, a11249, trivial⟩

theorem a11251 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 382 Block0281.g11251 ⟨trivial, a11250, trivial, trivial, trivial, trivial, trivial, trivial, a11246, trivial⟩

theorem a11252 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0281.g11252 ⟨a11251, a11245, a11237, a11236, trivial, a11235, trivial⟩

theorem a11253 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0281.g11253 ⟨a11252, a11233, a11211, trivial⟩

theorem a11254 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0281.g11254 ⟨trivial, trivial, trivial⟩

theorem a11255 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 4, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0281.g11255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11256 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0281.g11256 ⟨a11255, trivial, trivial, trivial, trivial⟩

theorem a11257 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11257 ⟨trivial, a11256, trivial⟩

theorem a11258 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0281.g11258 ⟨trivial, trivial, trivial⟩

theorem a11259 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11259 ⟨trivial, a11258, trivial⟩

theorem a11260 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0281.g11260 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11261 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0281.g11261 ⟨a11260, a11259, a11257, trivial⟩

theorem a11262 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11262 ⟨trivial, a11261, trivial⟩

theorem a11263 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0281.g11263 ⟨trivial, trivial, trivial, trivial⟩

theorem a11264 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0281.g11264 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11265 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11265 ⟨trivial, a11264, trivial⟩

theorem a11266 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0281.g11266 ⟨trivial, a11265, trivial, trivial, trivial, trivial, a11263, trivial⟩

theorem a11267 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0281.g11267 ⟨a11266, a11262, trivial, trivial, trivial, trivial, trivial⟩

theorem a11268 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0281.g11268 ⟨a11267, trivial, trivial, trivial⟩

theorem a11269 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0281.g11269 ⟨trivial, trivial, trivial⟩

theorem a11270 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0281.g11270 ⟨trivial, trivial, trivial⟩

theorem a11271 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0281.g11271 ⟨trivial, trivial, trivial⟩

theorem a11272 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0281.g11272 ⟨trivial, trivial, trivial, trivial⟩

theorem a11273 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0281.g11273 ⟨a11272, a11271, trivial⟩

theorem a11274 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11274 ⟨trivial, a11273, trivial⟩

theorem a11275 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0281.g11275 ⟨trivial, a11274, a11270, trivial⟩

theorem a11276 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0281.g11276 ⟨trivial, trivial, trivial, trivial⟩

theorem a11277 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0281.g11277 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11278 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0281.g11278 ⟨a11277, a11276, trivial⟩

theorem a11279 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0281.g11279 ⟨trivial, a11278, trivial⟩

theorem a11280 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0282.g11280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11281 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0282.g11281 ⟨a11280, a11279, trivial⟩

theorem a11282 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11282 ⟨trivial, trivial, trivial, trivial⟩

theorem a11283 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11283 ⟨trivial, trivial, trivial, trivial⟩

theorem a11284 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11284 ⟨trivial, a11283, trivial⟩

theorem a11285 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0282.g11285 ⟨trivial, a11284, a11282, trivial⟩

theorem a11286 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0282.g11286 ⟨trivial, trivial, trivial⟩

theorem a11287 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11287 ⟨trivial, a11286, trivial⟩

theorem a11288 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0282.g11288 ⟨trivial, trivial, a11287, trivial⟩

theorem a11289 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11289 ⟨trivial, a11288, trivial⟩

theorem a11290 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11290 ⟨trivial, trivial, trivial, trivial⟩

theorem a11291 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11291 ⟨trivial, trivial, trivial, trivial⟩

theorem a11292 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0282.g11292 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11293 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11293 ⟨trivial, a11292, trivial⟩

theorem a11294 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block0282.g11294 ⟨trivial, a11293, a11291, trivial, trivial, trivial, trivial, a11290, trivial⟩

theorem a11295 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0282.g11295 ⟨a11294, a11289, a11285, trivial, trivial, trivial, a11281, trivial⟩

theorem a11296 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0282.g11296 ⟨a11295, a11275, trivial, trivial⟩

theorem a11297 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0282.g11297 ⟨trivial, trivial, trivial⟩

theorem a11298 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0282.g11298 ⟨a11297, a11296, trivial⟩

theorem a11299 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0282.g11299 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11300 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0282.g11300 ⟨trivial, trivial, trivial⟩

theorem a11301 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11301 ⟨trivial, trivial, trivial, trivial⟩

theorem a11302 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11302 ⟨trivial, a11301, trivial⟩

theorem a11303 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0282.g11303 ⟨trivial, a11302, trivial, trivial, trivial, trivial, trivial, a11300, trivial⟩

theorem a11304 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0282.g11304 ⟨a11303, a11299, trivial, trivial⟩

theorem a11305 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11305 ⟨trivial, trivial, trivial, trivial⟩

theorem a11306 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11306 ⟨trivial, a11305, trivial⟩

theorem a11307 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0282.g11307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11308 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0282.g11308 ⟨a11307, a11306, trivial⟩

theorem a11309 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11309 ⟨trivial, a11308, trivial⟩

theorem a11310 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0282.g11310 ⟨trivial, trivial, trivial⟩

theorem a11311 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11311 ⟨trivial, trivial, trivial, trivial⟩

theorem a11312 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11312 ⟨trivial, a11311, trivial⟩

theorem a11313 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0282.g11313 ⟨trivial, a11312, trivial, trivial, trivial, trivial, trivial, a11310, trivial⟩

theorem a11314 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0282.g11314 ⟨a11313, a11309, trivial, trivial, trivial⟩

theorem a11315 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11315 ⟨trivial, a11314, trivial⟩

theorem a11316 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0282.g11316 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11317 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0282.g11317 ⟨trivial, trivial, trivial, trivial⟩

theorem a11318 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0282.g11318 ⟨trivial, a11317, trivial⟩

theorem a11319 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0282.g11319 ⟨trivial, a11318, trivial, trivial, trivial, trivial⟩

theorem a11320 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11320 ⟨trivial, a11319, trivial⟩

theorem a11321 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0283.g11321 ⟨trivial, a11320, trivial, trivial, trivial, trivial, trivial, a11316, trivial⟩

theorem a11322 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0283.g11322 ⟨a11321, a11315, trivial, trivial, trivial, a11304, trivial⟩

theorem a11323 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0283.g11323 ⟨a11322, a11298, a11269, a11268, trivial⟩

theorem a11324 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0283.g11324 ⟨trivial, trivial, trivial, trivial⟩

theorem a11325 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11325 ⟨trivial, a11324, trivial⟩

theorem a11326 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0283.g11326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11327 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0283.g11327 ⟨a11326, a11325, trivial, trivial, trivial⟩

theorem a11328 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11328 ⟨trivial, a11327, trivial⟩

theorem a11329 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0283.g11329 ⟨a11328, a11323, trivial⟩

theorem a11330 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0283.g11330 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11331 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11331 ⟨trivial, a11330, trivial⟩

theorem a11332 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0283.g11332 ⟨trivial, trivial, a11331, trivial⟩

theorem a11333 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11333 ⟨trivial, a11332, trivial⟩

theorem a11334 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0283.g11334 ⟨trivial, a11333, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11335 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0283.g11335 ⟨a11334, trivial, trivial, trivial⟩

theorem a11336 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0283.g11336 ⟨trivial, trivial, trivial⟩

theorem a11337 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11337 ⟨trivial, a11336, trivial⟩

theorem a11338 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11338 ⟨trivial, a11337, trivial⟩

theorem a11339 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0283.g11339 ⟨trivial, a11338, trivial, trivial⟩

theorem a11340 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0283.g11340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11341 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0283.g11341 ⟨a11340, a11339, trivial, trivial⟩

theorem a11342 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11342 ⟨trivial, a11341, trivial⟩

theorem a11343 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0283.g11343 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11344 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11344 ⟨trivial, a11343, trivial⟩

theorem a11345 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0283.g11345 ⟨trivial, a11344, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11346 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0283.g11346 ⟨a11345, a11342, trivial, a11335, trivial⟩

theorem a11347 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0283.g11347 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11348 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11348 ⟨trivial, a11347, trivial⟩

theorem a11349 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0283.g11349 ⟨trivial, a11348, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11350 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0283.g11350 ⟨a11349, trivial, trivial, trivial, trivial⟩

theorem a11351 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0283.g11351 ⟨trivial, trivial, trivial, trivial⟩

theorem a11352 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0283.g11352 ⟨trivial, trivial, trivial⟩

theorem a11353 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0283.g11353 ⟨trivial, trivial, trivial⟩

theorem a11354 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0283.g11354 ⟨trivial, trivial, a11353, trivial⟩

theorem a11355 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0283.g11355 ⟨trivial, a11354, trivial⟩

theorem a11356 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0283.g11356 ⟨trivial, a11355, a11352, trivial⟩

theorem a11357 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0283.g11357 ⟨trivial, trivial, trivial, trivial⟩

theorem a11358 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0283.g11358 ⟨trivial, trivial, trivial, trivial⟩

theorem a11359 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 4, 5, 2, 1, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0283.g11359 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
