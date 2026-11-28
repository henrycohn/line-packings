module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1680
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1681
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1682
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1683
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0418
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0419

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a67200 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1680.g67200 ⟨trivial, trivial, trivial, trivial⟩

theorem a67201 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1680.g67201 ⟨trivial, trivial, trivial, trivial⟩

theorem a67202 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1680.g67202 ⟨trivial, a67201, trivial⟩

theorem a67203 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block1680.g67203 ⟨trivial, a67202, a67200, trivial, trivial, trivial⟩

theorem a67204 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1680.g67204 ⟨trivial, a67203, trivial⟩

theorem a67205 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1680.g67205 ⟨trivial, a67204, trivial, a67199, trivial⟩

theorem a67206 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1680.g67206 ⟨a67205, trivial⟩

theorem a67207 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1680.g67207 ⟨trivial, a67206, trivial, trivial, trivial, a67196, trivial⟩

theorem a67208 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1680.g67208 ⟨a67207, a67193, a67170, trivial, trivial, a67133, trivial⟩

theorem a67209 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1680.g67209 ⟨a67208, a67118, trivial, trivial, a67093, trivial⟩

theorem a67210 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1680.g67210 ⟨a67209, trivial, trivial, a67074, trivial⟩

theorem a67211 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1680.g67211 ⟨a67210, a67026, trivial⟩

theorem a67212 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1680.g67212 ⟨trivial, trivial, trivial⟩

theorem a67213 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1680.g67213 ⟨trivial, trivial, trivial, trivial, a67212, trivial⟩

theorem a67214 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1680.g67214 ⟨a67213, trivial, trivial, trivial⟩

theorem a67215 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1680.g67215 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67216 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1680.g67216 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67217 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1680.g67217 ⟨trivial, a67216, trivial⟩

theorem a67218 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1680.g67218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67219 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1680.g67219 ⟨a67218, a67217, trivial, trivial, a67215, trivial⟩

theorem a67220 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1680.g67220 ⟨a67219, a67214, trivial⟩

theorem a67221 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1680.g67221 ⟨a67220, trivial⟩

theorem a67222 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1680.g67222 ⟨trivial, a67221, trivial, trivial⟩

theorem a67223 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1680.g67223 ⟨trivial, trivial, trivial, trivial⟩

theorem a67224 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1680.g67224 ⟨trivial, a67223, trivial⟩

theorem a67225 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1680.g67225 ⟨a67224, trivial⟩

theorem a67226 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1680.g67226 ⟨trivial, a67225, trivial, trivial, trivial⟩

theorem a67227 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1680.g67227 ⟨a67226, a67222, trivial⟩

theorem a67228 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1680.g67228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67229 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1680.g67229 ⟨a67228, trivial, trivial, trivial, trivial⟩

theorem a67230 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1680.g67230 ⟨trivial, a67229, trivial⟩

theorem a67231 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1680.g67231 ⟨trivial, trivial, trivial⟩

theorem a67232 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1680.g67232 ⟨trivial, a67231, trivial, trivial, trivial, trivial, trivial⟩

theorem a67233 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1680.g67233 ⟨a67232, a67230, trivial, trivial⟩

theorem a67234 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1680.g67234 ⟨trivial, a67233, trivial⟩

theorem a67235 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1680.g67235 ⟨trivial, a67234, trivial⟩

theorem a67236 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1680.g67236 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67237 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1680.g67237 ⟨a67236, a67235, trivial⟩

theorem a67238 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1680.g67238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67239 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1680.g67239 ⟨a67238, trivial, trivial, trivial⟩

theorem a67240 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1681.g67240 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67241 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1681.g67241 ⟨a67240, a67239, trivial⟩

theorem a67242 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1681.g67242 ⟨a67241, trivial⟩

theorem a67243 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1681.g67243 ⟨trivial, a67242, trivial, trivial⟩

theorem a67244 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1681.g67244 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67245 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1681.g67245 ⟨trivial, a67244, trivial⟩

theorem a67246 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1681.g67246 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67247 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1681.g67247 ⟨a67246, a67245, trivial, trivial, trivial⟩

theorem a67248 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1681.g67248 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67249 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1681.g67249 ⟨a67248, a67247, trivial⟩

theorem a67250 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1681.g67250 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67251 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1681.g67251 ⟨trivial, a67250, trivial⟩

theorem a67252 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1681.g67252 ⟨trivial, trivial, trivial, trivial⟩

theorem a67253 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1681.g67253 ⟨trivial, a67252, trivial⟩

theorem a67254 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1681.g67254 ⟨trivial, a67253, trivial, trivial, a67251, trivial⟩

theorem a67255 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1681.g67255 ⟨a67254, a67249, trivial⟩

theorem a67256 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1681.g67256 ⟨trivial, trivial, trivial⟩

theorem a67257 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1681.g67257 ⟨trivial, a67256, trivial⟩

theorem a67258 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1681.g67258 ⟨trivial, a67257, trivial, trivial⟩

theorem a67259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1681.g67259 ⟨trivial, trivial, trivial, trivial⟩

theorem a67260 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1681.g67260 ⟨trivial, a67259, trivial⟩

theorem a67261 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1681.g67261 ⟨trivial, a67260, trivial, trivial⟩

theorem a67262 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1681.g67262 ⟨trivial, a67261, trivial⟩

theorem a67263 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1681.g67263 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67264 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1681.g67264 ⟨a67263, a67262, trivial, trivial, a67258, trivial⟩

theorem a67265 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1681.g67265 ⟨a67264, a67255, trivial⟩

theorem a67266 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1681.g67266 ⟨trivial, a67265, trivial⟩

theorem a67267 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1681.g67267 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67268 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1681.g67268 ⟨trivial, a67267, trivial⟩

theorem a67269 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1681.g67269 ⟨trivial, a67268, trivial, trivial, trivial⟩

theorem a67270 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1681.g67270 ⟨trivial, a67269, trivial⟩

theorem a67271 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1681.g67271 ⟨trivial, a67270, trivial⟩

theorem a67272 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1681.g67272 ⟨trivial, trivial, a67271, trivial⟩

theorem a67273 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1681.g67273 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67274 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1681.g67274 ⟨trivial, trivial, a67273, trivial⟩

theorem a67275 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1681.g67275 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67276 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1681.g67276 ⟨trivial, trivial, a67275, trivial⟩

theorem a67277 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1681.g67277 ⟨trivial, a67276, trivial⟩

theorem a67278 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1681.g67278 ⟨trivial, a67277, a67274, trivial⟩

theorem a67279 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1681.g67279 ⟨trivial, trivial, trivial, trivial⟩

theorem a67280 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67280 ⟨trivial, a67279, trivial⟩

theorem a67281 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1682.g67281 ⟨trivial, a67280, a67278, trivial⟩

theorem a67282 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1682.g67282 ⟨a67281, trivial⟩

theorem a67283 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1682.g67283 ⟨trivial, a67282, trivial, trivial, trivial, trivial, a67272, trivial⟩

theorem a67284 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1682.g67284 ⟨a67283, a67266, a67243, trivial, trivial, a67237, trivial⟩

theorem a67285 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1682.g67285 ⟨a67284, a67227, trivial, trivial⟩

theorem a67286 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1682.g67286 ⟨a67285, trivial, trivial⟩

theorem a67287 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1682.g67287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67288 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1682.g67288 ⟨a67287, trivial, trivial⟩

theorem a67289 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67289 ⟨trivial, a67288, trivial⟩

theorem a67290 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67290 ⟨trivial, a67289, trivial⟩

theorem a67291 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1682.g67291 ⟨trivial, trivial, a67290, trivial⟩

theorem a67292 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1682.g67292 ⟨trivial, trivial, trivial⟩

theorem a67293 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1682.g67293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67294 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1682.g67294 ⟨a67293, trivial, trivial, trivial⟩

theorem a67295 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67295 ⟨trivial, a67294, trivial⟩

theorem a67296 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1682.g67296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67297 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1682.g67297 ⟨a67296, a67295, trivial, trivial⟩

theorem a67298 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67298 ⟨trivial, a67297, trivial⟩

theorem a67299 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67299 ⟨trivial, a67298, trivial⟩

theorem a67300 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67300 ⟨trivial, a67299, trivial⟩

theorem a67301 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67301 ⟨trivial, a67300, trivial⟩

theorem a67302 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1682.g67302 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67303 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1682.g67303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67304 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67304 ⟨trivial, a67303, trivial⟩

theorem a67305 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67305 ⟨trivial, a67304, trivial⟩

theorem a67306 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1682.g67306 ⟨trivial, trivial, a67305, trivial⟩

theorem a67307 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67307 ⟨trivial, a67306, trivial⟩

theorem a67308 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 766 Block1682.g67308 ⟨trivial, a67307, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a67302, trivial⟩

theorem a67309 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1682.g67309 ⟨a67308, a67301, a67292, trivial, trivial, a67291, trivial⟩

theorem a67310 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1682.g67310 ⟨a67309, trivial, trivial⟩

theorem a67311 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1682.g67311 ⟨trivial, trivial, trivial⟩

theorem a67312 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1682.g67312 ⟨trivial, trivial, a67311, trivial⟩

theorem a67313 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1682.g67313 ⟨trivial, trivial, trivial, trivial⟩

theorem a67314 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67314 ⟨trivial, a67313, trivial⟩

theorem a67315 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1682.g67315 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67316 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1682.g67316 ⟨a67315, a67314, trivial⟩

theorem a67317 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67317 ⟨trivial, a67316, trivial⟩

theorem a67318 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1682.g67318 ⟨trivial, a67317, trivial⟩

theorem a67319 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1682.g67319 ⟨trivial, trivial, trivial, trivial⟩

theorem a67320 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67320 ⟨trivial, a67319, trivial⟩

theorem a67321 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block1683.g67321 ⟨trivial, a67320, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67322 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1683.g67322 ⟨a67321, a67318, trivial, trivial, trivial, a67312, trivial⟩

theorem a67323 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1683.g67323 ⟨a67322, trivial, trivial⟩

theorem a67324 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67324 ⟨trivial, a67323, trivial⟩

theorem a67325 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1683.g67325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67326 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1683.g67326 ⟨a67325, trivial, trivial⟩

theorem a67327 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67327 ⟨trivial, a67326, trivial⟩

theorem a67328 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67328 ⟨trivial, a67327, trivial⟩

theorem a67329 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67329 ⟨trivial, a67328, trivial⟩

theorem a67330 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67330 ⟨trivial, a67329, trivial⟩

theorem a67331 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1683.g67331 ⟨trivial, trivial, trivial, trivial⟩

theorem a67332 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67332 ⟨trivial, a67331, trivial⟩

theorem a67333 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1683.g67333 ⟨trivial, a67332, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67334 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1683.g67334 ⟨a67333, a67330, trivial, trivial⟩

theorem a67335 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1683.g67335 ⟨trivial, trivial, trivial, trivial⟩

theorem a67336 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1683.g67336 ⟨trivial, trivial, a67335, trivial⟩

theorem a67337 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67337 ⟨trivial, a67336, trivial⟩

theorem a67338 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1683.g67338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67339 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1683.g67339 ⟨a67338, a67337, trivial, trivial, trivial⟩

theorem a67340 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1683.g67340 ⟨a67339, trivial⟩

theorem a67341 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1683.g67341 ⟨trivial, a67340, trivial, trivial⟩

theorem a67342 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67342 ⟨trivial, a67341, trivial⟩

theorem a67343 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1683.g67343 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67344 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1683.g67344 ⟨a67343, trivial, trivial, trivial⟩

theorem a67345 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67345 ⟨trivial, a67344, trivial⟩

theorem a67346 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1683.g67346 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67347 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1683.g67347 ⟨a67346, a67345, trivial⟩

theorem a67348 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67348 ⟨trivial, a67347, trivial⟩

theorem a67349 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67349 ⟨trivial, a67348, trivial⟩

theorem a67350 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1683.g67350 ⟨trivial, trivial, trivial, trivial⟩

theorem a67351 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1683.g67351 ⟨trivial, trivial, a67350, trivial⟩

theorem a67352 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67352 ⟨trivial, a67351, trivial⟩

theorem a67353 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1683.g67353 ⟨trivial, a67352, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67354 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1683.g67354 ⟨a67353, a67349, trivial, trivial⟩

theorem a67355 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67355 ⟨trivial, a67354, trivial⟩

theorem a67356 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1683.g67356 ⟨trivial, trivial, trivial⟩

theorem a67357 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1683.g67357 ⟨trivial, trivial, a67356, trivial⟩

theorem a67358 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1683.g67358 ⟨trivial, a67357, trivial⟩

theorem a67359 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1683.g67359 ⟨trivial, a67358, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
