module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0980
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0981
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0982
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0983
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0244

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a39200 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0980.g39200 ⟨a39199, a39196, trivial⟩

theorem a39201 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0980.g39201 ⟨trivial, a39200, trivial⟩

theorem a39202 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0980.g39202 ⟨trivial, a39201, a39194, trivial⟩

theorem a39203 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0980.g39203 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39204 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0980.g39204 ⟨a39203, trivial⟩

theorem a39205 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0980.g39205 ⟨trivial, trivial, trivial, trivial⟩

theorem a39206 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0980.g39206 ⟨a39205, trivial⟩

theorem a39207 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0980.g39207 ⟨trivial, a39206, a39204, trivial⟩

theorem a39208 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0980.g39208 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39209 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0980.g39209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39210 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0980.g39210 ⟨trivial, a39209, trivial⟩

theorem a39211 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0980.g39211 ⟨trivial, a39210, a39208, trivial⟩

theorem a39212 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0980.g39212 ⟨a39211, trivial⟩

theorem a39213 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0980.g39213 ⟨trivial, a39212, trivial, trivial⟩

theorem a39214 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 103 Block0980.g39214 ⟨trivial, trivial, a39213, a39207, trivial, trivial, trivial, trivial⟩

theorem a39215 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0980.g39215 ⟨a39214, a39202, trivial, trivial⟩

theorem a39216 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0980.g39216 ⟨a39215, trivial, trivial⟩

theorem a39217 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0980.g39217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39218 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0980.g39218 ⟨a39217, trivial, trivial, trivial, trivial, trivial⟩

theorem a39219 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0980.g39219 ⟨a39218, a39216, trivial⟩

theorem a39220 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0980.g39220 ⟨trivial, trivial, trivial, trivial⟩

theorem a39221 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0980.g39221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39222 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0980.g39222 ⟨a39221, a39220, trivial⟩

theorem a39223 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0980.g39223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39224 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0980.g39224 ⟨a39223, trivial, trivial, trivial⟩

theorem a39225 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0980.g39225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39226 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0980.g39226 ⟨a39225, a39224, trivial⟩

theorem a39227 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0980.g39227 ⟨trivial, a39226, trivial⟩

theorem a39228 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0980.g39228 ⟨trivial, a39227, trivial⟩

theorem a39229 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0980.g39229 ⟨trivial, trivial, trivial, trivial⟩

theorem a39230 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0980.g39230 ⟨trivial, a39229, trivial⟩

theorem a39231 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0980.g39231 ⟨trivial, a39230, trivial⟩

theorem a39232 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block0980.g39232 ⟨trivial, trivial, a39231, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39233 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0980.g39233 ⟨a39232, a39228, trivial, trivial, a39222, trivial⟩

theorem a39234 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0980.g39234 ⟨a39233, trivial, trivial⟩

theorem a39235 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0980.g39235 ⟨trivial, trivial, trivial, trivial⟩

theorem a39236 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0980.g39236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39237 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0980.g39237 ⟨a39236, trivial, trivial, trivial, a39235, trivial⟩

theorem a39238 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0980.g39238 ⟨a39237, a39234, trivial⟩

theorem a39239 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0980.g39239 ⟨trivial, a39238, trivial⟩

theorem a39240 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0981.g39240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39241 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0981.g39241 ⟨a39240, trivial, trivial⟩

theorem a39242 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0981.g39242 ⟨trivial, trivial, a39241, trivial⟩

theorem a39243 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0981.g39243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39244 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0981.g39244 ⟨a39243, trivial, trivial⟩

theorem a39245 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0981.g39245 ⟨trivial, a39244, trivial⟩

theorem a39246 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0981.g39246 ⟨trivial, a39245, trivial, trivial⟩

theorem a39247 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0981.g39247 ⟨trivial, a39246, trivial⟩

theorem a39248 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0981.g39248 ⟨trivial, trivial, trivial, trivial⟩

theorem a39249 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0981.g39249 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39250 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0981.g39250 ⟨a39249, a39248, trivial⟩

theorem a39251 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0981.g39251 ⟨trivial, a39250, trivial⟩

theorem a39252 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0981.g39252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39253 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0981.g39253 ⟨a39252, a39251, trivial, trivial⟩

theorem a39254 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0981.g39254 ⟨trivial, a39253, trivial⟩

theorem a39255 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0981.g39255 ⟨trivial, a39254, trivial⟩

theorem a39256 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0981.g39256 ⟨trivial, a39255, a39247, trivial⟩

theorem a39257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0981.g39257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39258 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0981.g39258 ⟨a39257, trivial, trivial⟩

theorem a39259 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0981.g39259 ⟨trivial, trivial, a39258, trivial⟩

theorem a39260 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0981.g39260 ⟨trivial, a39259, trivial⟩

theorem a39261 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0981.g39261 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39262 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0981.g39262 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39263 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0981.g39263 ⟨trivial, trivial, a39262, trivial⟩

theorem a39264 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0981.g39264 ⟨trivial, a39263, trivial⟩

theorem a39265 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0981.g39265 ⟨trivial, a39264, trivial, trivial⟩

theorem a39266 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0981.g39266 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39267 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0981.g39267 ⟨trivial, a39266, trivial⟩

theorem a39268 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0981.g39268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39269 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0981.g39269 ⟨a39268, a39267, a39265, trivial, trivial, trivial, trivial, a39261, trivial⟩

theorem a39270 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0981.g39270 ⟨a39269, a39260, a39256, trivial, trivial, a39242, trivial⟩

theorem a39271 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0981.g39271 ⟨a39270, a39239, a39219, trivial⟩

theorem a39272 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0981.g39272 ⟨trivial, trivial, trivial, trivial⟩

theorem a39273 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0981.g39273 ⟨trivial, a39272, trivial⟩

theorem a39274 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0981.g39274 ⟨a39273, a39271, trivial⟩

theorem a39275 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0981.g39275 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39276 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0981.g39276 ⟨trivial, a39275, trivial, trivial⟩

theorem a39277 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0981.g39277 ⟨a39276, trivial, trivial⟩

theorem a39278 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0981.g39278 ⟨trivial, a39277, trivial⟩

theorem a39279 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0981.g39279 ⟨trivial, trivial, trivial⟩

theorem a39280 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0982.g39280 ⟨trivial, a39279, trivial⟩

theorem a39281 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0982.g39281 ⟨trivial, a39280, trivial, trivial, trivial⟩

theorem a39282 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0982.g39282 ⟨trivial, trivial, trivial, trivial⟩

theorem a39283 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0982.g39283 ⟨trivial, a39282, trivial, trivial, trivial, trivial⟩

theorem a39284 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0982.g39284 ⟨a39283, trivial, trivial⟩

theorem a39285 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0982.g39285 ⟨trivial, a39284, trivial⟩

theorem a39286 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0982.g39286 ⟨trivial, a39285, trivial⟩

theorem a39287 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0982.g39287 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39288 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 247 Block0982.g39288 ⟨trivial, trivial, trivial, trivial, a39287, trivial, trivial, trivial, trivial⟩

theorem a39289 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0982.g39289 ⟨a39288, a39286, a39281, a39278, trivial⟩

theorem a39290 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0982.g39290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39291 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0982.g39291 ⟨trivial, trivial, trivial, trivial⟩

theorem a39292 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0982.g39292 ⟨trivial, trivial, a39291, trivial⟩

theorem a39293 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0982.g39293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39294 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0982.g39294 ⟨a39293, trivial, trivial⟩

theorem a39295 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0982.g39295 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39296 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0982.g39296 ⟨a39295, trivial, trivial⟩

theorem a39297 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0982.g39297 ⟨trivial, a39296, trivial⟩

theorem a39298 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0982.g39298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39299 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0982.g39299 ⟨a39298, a39297, a39294, trivial⟩

theorem a39300 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0982.g39300 ⟨trivial, trivial, trivial, trivial⟩

theorem a39301 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block0982.g39301 ⟨trivial, trivial, a39300, trivial, trivial, trivial, trivial⟩

theorem a39302 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0982.g39302 ⟨a39301, trivial, trivial⟩

theorem a39303 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0982.g39303 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39304 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0982.g39304 ⟨a39303, trivial, trivial⟩

theorem a39305 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0982.g39305 ⟨trivial, a39304, trivial⟩

theorem a39306 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0982.g39306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39307 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0982.g39307 ⟨a39306, a39305, a39302, trivial⟩

theorem a39308 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0982.g39308 ⟨trivial, a39307, trivial⟩

theorem a39309 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0982.g39309 ⟨trivial, trivial, trivial⟩

theorem a39310 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0982.g39310 ⟨trivial, a39309, trivial⟩

theorem a39311 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0982.g39311 ⟨trivial, a39310, trivial, trivial⟩

theorem a39312 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0982.g39312 ⟨trivial, trivial, trivial, a39311, trivial⟩

theorem a39313 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0982.g39313 ⟨trivial, a39312, trivial⟩

theorem a39314 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0982.g39314 ⟨trivial, a39313, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39315 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0982.g39315 ⟨a39314, a39308, trivial, a39299, trivial⟩

theorem a39316 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0982.g39316 ⟨trivial, a39315, trivial⟩

theorem a39317 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0982.g39317 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39318 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0982.g39318 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39319 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0982.g39319 ⟨trivial, a39318, trivial⟩

theorem a39320 : GoodAt (mkPar 12 5) tab12 [9, 6, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0983.g39320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39321 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 254 Block0983.g39321 ⟨a39320, a39319, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a39317, trivial⟩

theorem a39322 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0983.g39322 ⟨a39321, a39316, a39292, a39290, trivial, trivial, a39289, trivial⟩

theorem a39323 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0983.g39323 ⟨a39322, a39274, a39192, a39184, trivial⟩

theorem a39324 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0983.g39324 ⟨trivial, trivial, trivial⟩

theorem a39325 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0983.g39325 ⟨trivial, trivial, trivial, trivial⟩

theorem a39326 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0983.g39326 ⟨a39325, trivial, trivial⟩

theorem a39327 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0983.g39327 ⟨trivial, trivial, trivial, trivial⟩

theorem a39328 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0983.g39328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39329 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0983.g39329 ⟨a39328, a39327, trivial, trivial⟩

theorem a39330 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0983.g39330 ⟨trivial, a39329, trivial⟩

theorem a39331 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0983.g39331 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39332 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0983.g39332 ⟨trivial, a39331, trivial⟩

theorem a39333 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0983.g39333 ⟨trivial, a39332, trivial, trivial, trivial, trivial, trivial⟩

theorem a39334 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0983.g39334 ⟨a39333, a39330, trivial, trivial, trivial, trivial⟩

theorem a39335 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0983.g39335 ⟨a39334, a39326, a39324, trivial⟩

theorem a39336 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0983.g39336 ⟨trivial, trivial, trivial⟩

theorem a39337 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0983.g39337 ⟨trivial, trivial, trivial⟩

theorem a39338 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0983.g39338 ⟨trivial, trivial, trivial⟩

theorem a39339 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0983.g39339 ⟨trivial, a39338, trivial⟩

theorem a39340 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0983.g39340 ⟨trivial, a39339, trivial⟩

theorem a39341 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0983.g39341 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39342 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0983.g39342 ⟨a39341, a39340, trivial, trivial, trivial, a39337, trivial⟩

theorem a39343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0983.g39343 ⟨a39342, a39336, trivial, trivial⟩

theorem a39344 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0983.g39344 ⟨trivial, trivial, trivial⟩

theorem a39345 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0983.g39345 ⟨trivial, a39344, trivial⟩

theorem a39346 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0983.g39346 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39347 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0983.g39347 ⟨a39346, trivial, trivial, trivial⟩

theorem a39348 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0983.g39348 ⟨trivial, trivial, trivial⟩

theorem a39349 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0983.g39349 ⟨trivial, a39348, trivial⟩

theorem a39350 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0983.g39350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39351 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0983.g39351 ⟨a39350, a39349, trivial, trivial, trivial, a39347, trivial⟩

theorem a39352 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0983.g39352 ⟨a39351, a39345, trivial, trivial⟩

theorem a39353 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0983.g39353 ⟨trivial, a39352, trivial⟩

theorem a39354 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0983.g39354 ⟨trivial, trivial, trivial, trivial⟩

theorem a39355 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0983.g39355 ⟨a39354, a39353, trivial⟩

theorem a39356 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0983.g39356 ⟨trivial, trivial, trivial⟩

theorem a39357 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0983.g39357 ⟨trivial, trivial, trivial⟩

theorem a39358 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0983.g39358 ⟨trivial, a39357, trivial⟩

theorem a39359 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0983.g39359 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
