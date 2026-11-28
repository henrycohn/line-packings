module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2280
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2281
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2282
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2283
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0569

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a91200 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2280.g91200 ⟨a91199, a91195, a91190, trivial⟩

theorem a91201 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2280.g91201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91202 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2280.g91202 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91203 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2280.g91203 ⟨trivial, a91202, trivial⟩

theorem a91204 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2280.g91204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91205 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2280.g91205 ⟨a91204, a91203, a91201, trivial⟩

theorem a91206 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2280.g91206 ⟨trivial, a91205, trivial⟩

theorem a91207 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2280.g91207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91208 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2280.g91208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91209 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2280.g91209 ⟨trivial, a91208, trivial⟩

theorem a91210 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2280.g91210 ⟨trivial, a91209, trivial, a91207, trivial⟩

theorem a91211 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2280.g91211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91212 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2280.g91212 ⟨trivial, a91211, trivial⟩

theorem a91213 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2280.g91213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91214 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2280.g91214 ⟨a91213, a91212, trivial, trivial, trivial, trivial, a91210, trivial⟩

theorem a91215 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2280.g91215 ⟨a91214, a91206, trivial, trivial, trivial, a91200, trivial⟩

theorem a91216 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2280.g91216 ⟨a91215, trivial, a91186, trivial⟩

theorem a91217 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2280.g91217 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2280.g91218 ⟨a91217, trivial, trivial, trivial⟩

theorem a91219 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2280.g91219 ⟨trivial, trivial, trivial⟩

theorem a91220 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2280.g91220 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91221 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2280.g91221 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91222 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2280.g91222 ⟨a91221, trivial, trivial, trivial, a91220, trivial⟩

theorem a91223 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2280.g91223 ⟨a91222, a91219, a91218, trivial⟩

theorem a91224 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2280.g91224 ⟨trivial, a91223, trivial⟩

theorem a91225 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2280.g91225 ⟨trivial, trivial, trivial, trivial⟩

theorem a91226 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2280.g91226 ⟨a91225, a91224, trivial⟩

theorem a91227 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2280.g91227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91228 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2280.g91228 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91229 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2280.g91229 ⟨trivial, trivial, trivial, trivial, a91228, trivial⟩

theorem a91230 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2280.g91230 ⟨a91229, trivial, a91227, trivial⟩

theorem a91231 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2280.g91231 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91232 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2280.g91232 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91233 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2280.g91233 ⟨trivial, a91232, trivial⟩

theorem a91234 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2280.g91234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91235 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2280.g91235 ⟨a91234, a91233, trivial, a91231, trivial⟩

theorem a91236 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2280.g91236 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91237 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2280.g91237 ⟨trivial, a91236, trivial⟩

theorem a91238 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2280.g91238 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91239 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2280.g91239 ⟨trivial, trivial, trivial, trivial, trivial, a91238, trivial⟩

theorem a91240 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2281.g91240 ⟨a91239, a91237, trivial, trivial, a91235, trivial⟩

theorem a91241 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2281.g91241 ⟨a91240, a91230, trivial⟩

theorem a91242 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2281.g91242 ⟨trivial, trivial, trivial⟩

theorem a91243 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2281.g91243 ⟨trivial, a91242, trivial⟩

theorem a91244 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2281.g91244 ⟨a91243, a91241, trivial⟩

theorem a91245 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2281.g91245 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91246 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2281.g91246 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91247 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2281.g91247 ⟨a91246, trivial, trivial, trivial, a91245, trivial⟩

theorem a91248 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2281.g91248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91249 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2281.g91249 ⟨trivial, a91248, trivial⟩

theorem a91250 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2281.g91250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91251 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2281.g91251 ⟨trivial, trivial, trivial, trivial, trivial, a91250, trivial⟩

theorem a91252 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2281.g91252 ⟨a91251, a91249, a91247, trivial⟩

theorem a91253 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2281.g91253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2281.g91254 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91255 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2281.g91255 ⟨trivial, a91254, trivial⟩

theorem a91256 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2281.g91256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91257 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2281.g91257 ⟨a91256, a91255, a91253, trivial⟩

theorem a91258 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2281.g91258 ⟨trivial, a91257, trivial⟩

theorem a91259 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2281.g91259 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91260 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2281.g91260 ⟨trivial, trivial, trivial⟩

theorem a91261 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2281.g91261 ⟨trivial, a91260, trivial, a91259, trivial⟩

theorem a91262 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2281.g91262 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91263 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2281.g91263 ⟨trivial, a91262, trivial⟩

theorem a91264 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2281.g91264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91265 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2281.g91265 ⟨a91264, a91263, trivial, trivial, trivial, trivial, a91261, trivial⟩

theorem a91266 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2281.g91266 ⟨a91265, a91258, trivial, a91252, trivial⟩

theorem a91267 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2281.g91267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91268 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2281.g91268 ⟨a91267, trivial, trivial, trivial, trivial⟩

theorem a91269 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2281.g91269 ⟨trivial, a91268, trivial⟩

theorem a91270 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2281.g91270 ⟨trivial, a91269, trivial⟩

theorem a91271 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2281.g91271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2281.g91272 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91273 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2281.g91273 ⟨trivial, a91272, trivial⟩

theorem a91274 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2281.g91274 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91275 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2281.g91275 ⟨trivial, trivial, trivial, trivial, trivial, a91274, trivial⟩

theorem a91276 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2281.g91276 ⟨a91275, a91273, a91271, trivial⟩

theorem a91277 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2281.g91277 ⟨trivial, a91276, trivial⟩

theorem a91278 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2281.g91278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91279 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2281.g91279 ⟨trivial, trivial, trivial, a91278, trivial⟩

theorem a91280 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2282.g91280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91281 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2282.g91281 ⟨trivial, a91280, trivial⟩

theorem a91282 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2282.g91282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91283 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2282.g91283 ⟨a91282, a91281, trivial, trivial, a91279, trivial⟩

theorem a91284 : GoodAt (mkPar 12 5) tab12 [3, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2282.g91284 ⟨trivial, trivial, trivial⟩

theorem a91285 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2282.g91285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91286 : GoodAt (mkPar 12 5) tab12 [4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2282.g91286 ⟨trivial, a91285, trivial⟩

theorem a91287 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2282.g91287 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91288 : GoodAt (mkPar 12 5) tab12 [5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2282.g91288 ⟨trivial, trivial, trivial, trivial, a91287, trivial⟩

theorem a91289 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2282.g91289 ⟨a91288, a91286, a91284, trivial, trivial, a91283, trivial⟩

theorem a91290 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2282.g91290 ⟨a91289, a91277, a91270, trivial, trivial, a91266, trivial⟩

theorem a91291 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2282.g91291 ⟨a91290, a91244, a91226, trivial, trivial, a91216, trivial⟩

theorem a91292 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2282.g91292 ⟨a91291, a91169, trivial, trivial⟩

theorem a91293 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2282.g91293 ⟨trivial, trivial, trivial⟩

theorem a91294 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2282.g91294 ⟨trivial, a91293, trivial⟩

theorem a91295 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2282.g91295 ⟨trivial, a91294, trivial⟩

theorem a91296 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2282.g91296 ⟨trivial, trivial, trivial⟩

theorem a91297 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2282.g91297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91298 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2282.g91298 ⟨a91297, trivial, a91296, trivial⟩

theorem a91299 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2282.g91299 ⟨trivial, trivial, trivial⟩

theorem a91300 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2282.g91300 ⟨trivial, trivial, trivial⟩

theorem a91301 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2282.g91301 ⟨trivial, a91300, trivial⟩

theorem a91302 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2282.g91302 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91303 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2282.g91303 ⟨trivial, trivial, trivial, trivial, trivial, a91302, trivial⟩

theorem a91304 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2282.g91304 ⟨a91303, a91301, a91299, trivial, trivial, a91298, trivial⟩

theorem a91305 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2282.g91305 ⟨a91304, a91295, trivial, trivial⟩

theorem a91306 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2282.g91306 ⟨trivial, trivial, trivial⟩

theorem a91307 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2282.g91307 ⟨a91306, a91305, trivial⟩

theorem a91308 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2282.g91308 ⟨a91307, a91292, trivial⟩

theorem a91309 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2282.g91309 ⟨trivial, trivial, trivial⟩

theorem a91310 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2282.g91310 ⟨trivial, a91309, trivial⟩

theorem a91311 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2282.g91311 ⟨trivial, a91310, trivial⟩

theorem a91312 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2282.g91312 ⟨trivial, trivial, trivial⟩

theorem a91313 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2282.g91313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91314 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2282.g91314 ⟨a91313, trivial, a91312, trivial⟩

theorem a91315 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2282.g91315 ⟨trivial, trivial, trivial, trivial⟩

theorem a91316 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2282.g91316 ⟨trivial, a91315, trivial⟩

theorem a91317 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2282.g91317 ⟨trivial, a91316, trivial⟩

theorem a91318 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2282.g91318 ⟨trivial, trivial, trivial⟩

theorem a91319 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2282.g91319 ⟨a91318, trivial⟩

theorem a91320 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2283.g91320 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91321 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2283.g91321 ⟨trivial, trivial, trivial, trivial, trivial, a91320, trivial⟩

theorem a91322 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2283.g91322 ⟨a91321, a91319, a91317, trivial, trivial, a91314, trivial⟩

theorem a91323 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2283.g91323 ⟨a91322, a91311, trivial, trivial⟩

theorem a91324 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2283.g91324 ⟨trivial, trivial, trivial⟩

theorem a91325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91325 ⟨trivial, a91324, trivial⟩

theorem a91326 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91326 ⟨trivial, a91325, trivial⟩

theorem a91327 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2283.g91327 ⟨trivial, trivial, trivial⟩

theorem a91328 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2283.g91328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91329 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2283.g91329 ⟨a91328, trivial, a91327, trivial⟩

theorem a91330 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2283.g91330 ⟨trivial, trivial, trivial⟩

theorem a91331 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2283.g91331 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91332 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2283.g91332 ⟨trivial, trivial, trivial, trivial, trivial, a91331, trivial⟩

theorem a91333 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block2283.g91333 ⟨a91332, trivial, a91330, trivial, trivial, a91329, trivial⟩

theorem a91334 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2283.g91334 ⟨a91333, a91326, trivial, trivial⟩

theorem a91335 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91335 ⟨trivial, a91334, trivial⟩

theorem a91336 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2283.g91336 ⟨trivial, trivial, trivial, trivial⟩

theorem a91337 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2283.g91337 ⟨trivial, trivial, a91336, trivial⟩

theorem a91338 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2283.g91338 ⟨a91337, a91335, a91323, trivial⟩

theorem a91339 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2283.g91339 ⟨a91338, a91308, trivial⟩

theorem a91340 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2283.g91340 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91341 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2283.g91341 ⟨a91340, trivial, trivial, trivial⟩

theorem a91342 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91342 ⟨trivial, a91341, trivial⟩

theorem a91343 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91343 ⟨trivial, a91342, trivial⟩

theorem a91344 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91344 ⟨trivial, a91343, trivial⟩

theorem a91345 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2283.g91345 ⟨trivial, trivial, trivial⟩

theorem a91346 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91346 ⟨trivial, a91345, trivial⟩

theorem a91347 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91347 ⟨trivial, a91346, trivial⟩

theorem a91348 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2283.g91348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91349 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91349 ⟨trivial, a91348, trivial⟩

theorem a91350 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91350 ⟨trivial, a91349, trivial⟩

theorem a91351 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91351 ⟨trivial, a91350, trivial⟩

theorem a91352 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2283.g91352 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91353 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2283.g91353 ⟨a91352, trivial, trivial, trivial, a91351, trivial⟩

theorem a91354 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2283.g91354 ⟨a91353, a91347, trivial, a91344, trivial⟩

theorem a91355 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2283.g91355 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91356 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91356 ⟨trivial, a91355, trivial⟩

theorem a91357 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2283.g91357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91358 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2283.g91358 ⟨a91357, a91356, trivial, trivial, trivial, trivial⟩

theorem a91359 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2283.g91359 ⟨trivial, a91358, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
