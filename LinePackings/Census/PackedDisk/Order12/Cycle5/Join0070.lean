module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0280
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0281
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0282
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0283
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0060
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0062
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0064
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0066
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0067
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0069

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a11200 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0280.g11200 ⟨trivial, trivial, trivial, trivial⟩

theorem a11201 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0280.g11201 ⟨a11200, trivial, a11199, trivial⟩

theorem a11202 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0280.g11202 ⟨trivial, trivial, trivial, trivial⟩

theorem a11203 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0280.g11203 ⟨trivial, a11202, trivial⟩

theorem a11204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0280.g11204 ⟨trivial, trivial, a11203, trivial⟩

theorem a11205 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0280.g11205 ⟨trivial, trivial, a11204, trivial⟩

theorem a11206 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0280.g11206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11207 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0280.g11207 ⟨a11206, trivial, trivial, trivial⟩

theorem a11208 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0280.g11208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11209 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0280.g11209 ⟨a11208, trivial, a11207, trivial⟩

theorem a11210 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0280.g11210 ⟨trivial, trivial, trivial, trivial⟩

theorem a11211 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0280.g11211 ⟨trivial, a11210, trivial⟩

theorem a11212 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0280.g11212 ⟨trivial, a11211, trivial, trivial⟩

theorem a11213 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0280.g11213 ⟨trivial, trivial, trivial, trivial⟩

theorem a11214 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0280.g11214 ⟨trivial, trivial, trivial, trivial⟩

theorem a11215 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 110 Block0280.g11215 ⟨trivial, trivial, a11214, trivial, trivial, trivial, a11213, trivial⟩

theorem a11216 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0280.g11216 ⟨a11215, a11212, trivial, trivial⟩

theorem a11217 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0280.g11217 ⟨trivial, trivial, trivial, trivial⟩

theorem a11218 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0280.g11218 ⟨trivial, a11217, trivial⟩

theorem a11219 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0280.g11219 ⟨trivial, a11218, trivial, trivial, trivial⟩

theorem a11220 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0280.g11220 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11221 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0280.g11221 ⟨trivial, a11220, trivial⟩

theorem a11222 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0280.g11222 ⟨trivial, a11221, trivial, trivial, trivial, a11219, trivial⟩

theorem a11223 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0280.g11223 ⟨a11222, trivial, a11216, trivial⟩

theorem a11224 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0280.g11224 ⟨trivial, a11223, trivial⟩

theorem a11225 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0280.g11225 ⟨trivial, trivial, trivial, trivial⟩

theorem a11226 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0280.g11226 ⟨a11225, a11224, a11209, trivial⟩

theorem a11227 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0280.g11227 ⟨trivial, trivial, trivial, trivial⟩

theorem a11228 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0280.g11228 ⟨trivial, trivial, a11227, trivial⟩

theorem a11229 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0280.g11229 ⟨trivial, a11228, trivial, trivial⟩

theorem a11230 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0280.g11230 ⟨trivial, trivial, trivial, trivial⟩

theorem a11231 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0280.g11231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11232 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0280.g11232 ⟨trivial, trivial, trivial, trivial⟩

theorem a11233 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0280.g11233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11234 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0280.g11234 ⟨a11233, a11232, a11231, trivial, trivial, trivial, a11230, trivial⟩

theorem a11235 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0280.g11235 ⟨a11234, a11229, trivial, trivial⟩

theorem a11236 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0280.g11236 ⟨trivial, trivial, trivial, trivial⟩

theorem a11237 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0280.g11237 ⟨trivial, a11236, trivial⟩

theorem a11238 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0280.g11238 ⟨trivial, a11237, trivial⟩

theorem a11239 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0280.g11239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11240 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0281.g11240 ⟨a11239, a11238, trivial, trivial⟩

theorem a11241 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0281.g11241 ⟨trivial, trivial, a11240, trivial⟩

theorem a11242 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0281.g11242 ⟨trivial, trivial, trivial, trivial⟩

theorem a11243 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0281.g11243 ⟨trivial, a11242, trivial⟩

theorem a11244 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0281.g11244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11245 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0281.g11245 ⟨a11244, a11243, trivial, trivial, trivial⟩

theorem a11246 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0281.g11246 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11247 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0281.g11247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11248 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0281.g11248 ⟨trivial, a11247, trivial⟩

theorem a11249 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0281.g11249 ⟨trivial, a11248, a11246, trivial⟩

theorem a11250 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0281.g11250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11251 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 46 Block0281.g11251 ⟨a11250, trivial, a11249, trivial, trivial, trivial, a11245, trivial⟩

theorem a11252 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0281.g11252 ⟨a11251, a11241, a11235, trivial⟩

theorem a11253 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0281.g11253 ⟨trivial, a11252, trivial⟩

theorem a11254 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0281.g11254 ⟨trivial, trivial, trivial, trivial⟩

theorem a11255 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0281.g11255 ⟨trivial, trivial, trivial, a11254, trivial⟩

theorem a11256 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0281.g11256 ⟨trivial, trivial, trivial, trivial⟩

theorem a11257 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0281.g11257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11258 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0281.g11258 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11259 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0281.g11259 ⟨trivial, a11258, trivial⟩

theorem a11260 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0281.g11260 ⟨trivial, a11259, trivial, a11257, trivial⟩

theorem a11261 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0281.g11261 ⟨trivial, a11260, trivial⟩

theorem a11262 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0281.g11262 ⟨trivial, a11261, trivial, trivial⟩

theorem a11263 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0281.g11263 ⟨trivial, trivial, trivial, trivial⟩

theorem a11264 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0281.g11264 ⟨trivial, trivial, trivial, a11263, trivial⟩

theorem a11265 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0281.g11265 ⟨trivial, a11264, trivial⟩

theorem a11266 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0281.g11266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11267 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0281.g11267 ⟨a11266, a11265, a11262, a11256, trivial, trivial, trivial, a11255, trivial⟩

theorem a11268 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0281.g11268 ⟨a11267, a11253, a11226, a11205, trivial, trivial⟩

theorem a11269 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0281.g11269 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11270 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0281.g11270 ⟨trivial, a11269, trivial⟩

theorem a11271 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0281.g11271 ⟨a11270, a11268, trivial⟩

theorem a11272 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0281.g11272 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11273 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0281.g11273 ⟨trivial, trivial, trivial, a11272, trivial, trivial⟩

theorem a11274 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0281.g11274 ⟨trivial, trivial, trivial, trivial⟩

theorem a11275 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0281.g11275 ⟨trivial, a11274, trivial⟩

theorem a11276 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0281.g11276 ⟨trivial, a11275, trivial, trivial, trivial⟩

theorem a11277 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0281.g11277 ⟨trivial, trivial, trivial, trivial⟩

theorem a11278 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0281.g11278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11279 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0281.g11279 ⟨trivial, a11278, a11277, trivial⟩

theorem a11280 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0282.g11280 ⟨trivial, a11279, trivial⟩

theorem a11281 : GoodAt (mkPar 12 5) tab12 [5, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0282.g11281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11282 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 3 Block0282.g11282 ⟨a11281, a11280, a11276, a11273, trivial, trivial, trivial⟩

theorem a11283 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0282.g11283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11284 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0282.g11284 ⟨trivial, trivial, trivial, trivial⟩

theorem a11285 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0282.g11285 ⟨trivial, trivial, trivial, a11284, trivial⟩

theorem a11286 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0282.g11286 ⟨trivial, a11285, trivial⟩

theorem a11287 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 43 Block0282.g11287 ⟨trivial, a11286, trivial, a11283, trivial, trivial, trivial⟩

theorem a11288 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0282.g11288 ⟨trivial, a11287, trivial⟩

theorem a11289 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0282.g11289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11290 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0282.g11290 ⟨a11289, a11288, trivial, trivial, trivial, trivial, a11282, trivial⟩

theorem a11291 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0282.g11291 ⟨a11290, a11271, a11201, a11196, trivial⟩

theorem a11292 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0282.g11292 ⟨a11291, trivial⟩

theorem a11293 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0282.g11293 ⟨trivial, trivial, trivial, trivial⟩

theorem a11294 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0282.g11294 ⟨trivial, trivial, trivial, trivial⟩

theorem a11295 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0282.g11295 ⟨trivial, a11294, a11293, trivial⟩

theorem a11296 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0282.g11296 ⟨trivial, a11295, trivial⟩

theorem a11297 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0282.g11297 ⟨trivial, a11296, trivial, trivial, trivial, trivial⟩

theorem a11298 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0282.g11298 ⟨trivial, trivial, trivial, trivial⟩

theorem a11299 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0282.g11299 ⟨trivial, trivial, a11298, trivial⟩

theorem a11300 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0282.g11300 ⟨trivial, a11299, trivial⟩

theorem a11301 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0282.g11301 ⟨trivial, a11300, trivial, trivial⟩

theorem a11302 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0282.g11302 ⟨trivial, trivial, trivial, trivial⟩

theorem a11303 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0282.g11303 ⟨trivial, trivial, a11302, trivial⟩

theorem a11304 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0282.g11304 ⟨trivial, a11303, trivial⟩

theorem a11305 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 19 Block0282.g11305 ⟨trivial, a11304, a11301, trivial, trivial, trivial⟩

theorem a11306 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0282.g11306 ⟨trivial, a11305, trivial⟩

theorem a11307 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0282.g11307 ⟨trivial, a11306, trivial, trivial, trivial, a11297, trivial⟩

theorem a11308 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0282.g11308 ⟨a11307, trivial⟩

theorem a11309 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0282.g11309 ⟨a11308, a11292, trivial, trivial, trivial, a11129, trivial⟩

theorem a11310 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0282.g11310 ⟨a11309, a11097, a10813, trivial, trivial, a10806, trivial⟩

theorem a11311 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0282.g11311 ⟨a11310, a10700, trivial, trivial, a10244, trivial⟩

theorem a11312 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0282.g11312 ⟨a11311, a10034, trivial, a10029, trivial⟩

theorem a11313 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0282.g11313 ⟨a11312, a9606, trivial⟩

theorem a11314 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0282.g11314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11315 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0282.g11315 ⟨trivial, a11314, trivial⟩

theorem a11316 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0282.g11316 ⟨trivial, a11315, trivial⟩

theorem a11317 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0282.g11317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11318 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0282.g11318 ⟨a11317, a11316, trivial, trivial, trivial, trivial⟩

theorem a11319 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0282.g11319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11320 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0283.g11320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a11319, trivial⟩

theorem a11321 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0283.g11321 ⟨a11320, a11318, trivial⟩

theorem a11322 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0283.g11322 ⟨trivial, a11321, trivial⟩

theorem a11323 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0283.g11323 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11324 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0283.g11324 ⟨trivial, a11323, trivial⟩

theorem a11325 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0283.g11325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0283.g11326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11327 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0283.g11327 ⟨trivial, a11326, trivial⟩

theorem a11328 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0283.g11328 ⟨trivial, a11327, a11325, trivial⟩

theorem a11329 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0283.g11329 ⟨trivial, a11328, trivial⟩

theorem a11330 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0283.g11330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11331 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0283.g11331 ⟨a11330, a11329, trivial, trivial, trivial, trivial, a11324, trivial⟩

theorem a11332 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0283.g11332 ⟨a11331, a11322, trivial, trivial, trivial⟩

theorem a11333 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0283.g11333 ⟨a11332, trivial, trivial⟩

theorem a11334 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0283.g11334 ⟨trivial, trivial, trivial⟩

theorem a11335 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0283.g11335 ⟨trivial, a11334, trivial, trivial, trivial, trivial, trivial⟩

theorem a11336 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0283.g11336 ⟨a11335, trivial, trivial, trivial, trivial⟩

theorem a11337 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0283.g11337 ⟨a11336, a11333, trivial⟩

theorem a11338 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0283.g11338 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11339 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0283.g11339 ⟨a11338, trivial, trivial⟩

theorem a11340 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0283.g11340 ⟨trivial, trivial, a11339, trivial⟩

theorem a11341 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0283.g11341 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11342 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0283.g11342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11343 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0283.g11343 ⟨a11342, a11341, trivial⟩

theorem a11344 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0283.g11344 ⟨trivial, a11343, trivial⟩

theorem a11345 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0283.g11345 ⟨trivial, a11344, trivial, trivial⟩

theorem a11346 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0283.g11346 ⟨trivial, a11345, trivial⟩

theorem a11347 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0283.g11347 ⟨trivial, a11346, trivial⟩

theorem a11348 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0283.g11348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11349 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0283.g11349 ⟨trivial, trivial, trivial, trivial⟩

theorem a11350 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0283.g11350 ⟨trivial, a11349, trivial⟩

theorem a11351 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0283.g11351 ⟨trivial, a11350, trivial, trivial, trivial, trivial, a11348, trivial⟩

theorem a11352 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0283.g11352 ⟨a11351, a11347, trivial, trivial, a11340, trivial⟩

theorem a11353 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0283.g11353 ⟨a11352, a11337, trivial⟩

theorem a11354 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0283.g11354 ⟨trivial, trivial, trivial⟩

theorem a11355 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0283.g11355 ⟨trivial, a11354, trivial⟩

theorem a11356 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0283.g11356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11357 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0283.g11357 ⟨a11356, a11355, trivial, trivial, trivial, trivial⟩

theorem a11358 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0283.g11358 ⟨a11357, trivial, trivial, trivial⟩

theorem a11359 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0283.g11359 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
