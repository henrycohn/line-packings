module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0056
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0057
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0058
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0059
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0013

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a2240 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0056.g2240 ⟨trivial, trivial, a2239, trivial⟩

theorem a2241 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0056.g2241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2242 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0056.g2242 ⟨a2241, trivial, trivial, trivial, trivial⟩

theorem a2243 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0056.g2243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2244 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0056.g2244 ⟨a2243, a2242, trivial⟩

theorem a2245 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2245 ⟨trivial, a2244, trivial⟩

theorem a2246 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0056.g2246 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2247 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2247 ⟨trivial, a2246, trivial⟩

theorem a2248 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0056.g2248 ⟨trivial, trivial, trivial, trivial⟩

theorem a2249 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2249 ⟨trivial, a2248, trivial⟩

theorem a2250 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0056.g2250 ⟨trivial, a2249, trivial, trivial, trivial, trivial, a2247, trivial⟩

theorem a2251 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0056.g2251 ⟨a2250, a2245, trivial, trivial⟩

theorem a2252 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0056.g2252 ⟨trivial, trivial, trivial⟩

theorem a2253 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2253 ⟨trivial, a2252, trivial⟩

theorem a2254 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0056.g2254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2255 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0056.g2255 ⟨a2254, a2253, trivial, trivial⟩

theorem a2256 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2256 ⟨trivial, a2255, trivial⟩

theorem a2257 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0056.g2257 ⟨trivial, trivial, trivial⟩

theorem a2258 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2258 ⟨trivial, a2257, trivial⟩

theorem a2259 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0056.g2259 ⟨trivial, a2258, trivial, trivial, trivial⟩

theorem a2260 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0056.g2260 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2261 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2261 ⟨trivial, a2260, trivial⟩

theorem a2262 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0056.g2262 ⟨trivial, a2261, trivial, trivial, trivial, a2259, trivial⟩

theorem a2263 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0056.g2263 ⟨a2262, a2256, a2251, trivial⟩

theorem a2264 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2264 ⟨trivial, a2263, trivial⟩

theorem a2265 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0056.g2265 ⟨trivial, trivial, trivial⟩

theorem a2266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2266 ⟨trivial, a2265, trivial⟩

theorem a2267 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0056.g2267 ⟨trivial, a2266, trivial, trivial⟩

theorem a2268 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0056.g2268 ⟨trivial, trivial, trivial, a2267, trivial⟩

theorem a2269 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0056.g2269 ⟨trivial, trivial, trivial, trivial⟩

theorem a2270 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0056.g2270 ⟨trivial, trivial, a2269, trivial⟩

theorem a2271 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0056.g2271 ⟨trivial, trivial, trivial, trivial⟩

theorem a2272 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0056.g2272 ⟨trivial, trivial, trivial⟩

theorem a2273 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2273 ⟨trivial, a2272, trivial⟩

theorem a2274 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0056.g2274 ⟨trivial, a2273, trivial, trivial, trivial⟩

theorem a2275 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0056.g2275 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2276 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2276 ⟨trivial, a2275, trivial⟩

theorem a2277 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0056.g2277 ⟨trivial, a2276, trivial, a2274, trivial⟩

theorem a2278 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2278 ⟨trivial, a2277, trivial⟩

theorem a2279 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0056.g2279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2280 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 46 Block0057.g2280 ⟨a2279, a2278, a2271, trivial, a2270, trivial, trivial, trivial, a2268, trivial⟩

theorem a2281 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0057.g2281 ⟨a2280, a2264, a2240, a2237, trivial, trivial, a2235, trivial⟩

theorem a2282 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0057.g2282 ⟨a2281, a2225, trivial, trivial⟩

theorem a2283 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2283 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2284 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0057.g2284 ⟨a2283, trivial, trivial⟩

theorem a2285 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2285 ⟨trivial, a2284, trivial⟩

theorem a2286 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2286 ⟨trivial, a2285, trivial⟩

theorem a2287 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0057.g2287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2288 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0057.g2288 ⟨a2287, a2286, trivial, trivial⟩

theorem a2289 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0057.g2289 ⟨a2288, trivial⟩

theorem a2290 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0057.g2290 ⟨a2289, a2282, trivial⟩

theorem a2291 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0057.g2291 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2292 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2292 ⟨trivial, a2291, trivial⟩

theorem a2293 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0057.g2293 ⟨trivial, trivial, trivial, trivial, trivial, a2292, trivial⟩

theorem a2294 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0057.g2294 ⟨a2293, trivial, trivial⟩

theorem a2295 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0057.g2295 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2296 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0057.g2296 ⟨a2295, a2294, trivial⟩

theorem a2297 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2297 ⟨trivial, a2296, trivial⟩

theorem a2298 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0057.g2298 ⟨trivial, trivial, trivial⟩

theorem a2299 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2299 ⟨trivial, a2298, trivial⟩

theorem a2300 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0057.g2300 ⟨trivial, a2299, trivial, trivial⟩

theorem a2301 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0057.g2301 ⟨trivial, trivial, a2300, trivial⟩

theorem a2302 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2302 ⟨trivial, a2301, trivial⟩

theorem a2303 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0057.g2303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2304 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 31 Block0057.g2304 ⟨a2303, a2302, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2305 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0057.g2305 ⟨a2304, a2297, trivial, trivial⟩

theorem a2306 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2307 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0057.g2307 ⟨a2306, trivial, trivial⟩

theorem a2308 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2308 ⟨trivial, a2307, trivial⟩

theorem a2309 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0057.g2309 ⟨trivial, trivial, a2308, trivial⟩

theorem a2310 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0057.g2310 ⟨trivial, trivial, trivial, trivial⟩

theorem a2311 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0057.g2311 ⟨trivial, trivial, trivial, trivial⟩

theorem a2312 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2312 ⟨trivial, a2311, trivial⟩

theorem a2313 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0057.g2313 ⟨trivial, a2312, a2310, trivial⟩

theorem a2314 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0057.g2314 ⟨trivial, trivial, trivial, trivial⟩

theorem a2315 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0057.g2315 ⟨trivial, trivial, trivial, trivial⟩

theorem a2316 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 110 Block0057.g2316 ⟨trivial, trivial, a2315, trivial, trivial, trivial, a2314, trivial⟩

theorem a2317 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0057.g2317 ⟨a2316, a2313, trivial, trivial⟩

theorem a2318 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2319 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2319 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2320 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2320 ⟨trivial, a2319, trivial⟩

theorem a2321 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0058.g2321 ⟨trivial, a2320, trivial, trivial, trivial, a2318, trivial⟩

theorem a2322 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0058.g2322 ⟨a2321, trivial, a2317, trivial⟩

theorem a2323 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2323 ⟨trivial, a2322, trivial⟩

theorem a2324 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0058.g2324 ⟨trivial, trivial, trivial, trivial⟩

theorem a2325 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0058.g2325 ⟨trivial, trivial, trivial, a2324, trivial⟩

theorem a2326 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0058.g2326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2327 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0058.g2327 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2328 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2328 ⟨trivial, a2327, trivial⟩

theorem a2329 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0058.g2329 ⟨trivial, a2328, trivial, a2326, trivial⟩

theorem a2330 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2330 ⟨trivial, a2329, trivial⟩

theorem a2331 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0058.g2331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2332 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0058.g2332 ⟨a2331, a2330, trivial, trivial, trivial, trivial, trivial, a2325, trivial⟩

theorem a2333 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0058.g2333 ⟨a2332, a2323, a2309, trivial, trivial⟩

theorem a2334 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0058.g2334 ⟨a2333, trivial⟩

theorem a2335 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0058.g2335 ⟨trivial, trivial, trivial, trivial⟩

theorem a2336 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0058.g2336 ⟨trivial, a2335, trivial, trivial⟩

theorem a2337 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0058.g2337 ⟨trivial, trivial, a2336, trivial⟩

theorem a2338 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2338 ⟨trivial, a2337, trivial⟩

theorem a2339 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0058.g2339 ⟨trivial, a2338, trivial, trivial, trivial⟩

theorem a2340 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0058.g2340 ⟨a2339, trivial⟩

theorem a2341 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0058.g2341 ⟨a2340, a2334, trivial, trivial, a2305, trivial⟩

theorem a2342 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 2 Block0058.g2342 ⟨a2341, a2290, a2168, trivial, a2161, trivial⟩

theorem a2343 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0058.g2343 ⟨a2342, a2122, trivial, trivial⟩

theorem a2344 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0058.g2344 ⟨a2343, trivial, trivial⟩

theorem a2345 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0058.g2345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2346 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 31 Block0058.g2346 ⟨a2345, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2347 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0058.g2347 ⟨a2346, trivial, trivial, trivial⟩

theorem a2348 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0058.g2348 ⟨trivial, trivial, trivial⟩

theorem a2349 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0058.g2349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2350 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0058.g2350 ⟨a2349, trivial, trivial⟩

theorem a2351 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0058.g2351 ⟨trivial, trivial, a2350, trivial⟩

theorem a2352 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0058.g2352 ⟨trivial, trivial, trivial, trivial⟩

theorem a2353 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2353 ⟨trivial, a2352, trivial⟩

theorem a2354 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0058.g2354 ⟨trivial, trivial, trivial, trivial⟩

theorem a2355 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2355 ⟨trivial, a2354, trivial⟩

theorem a2356 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2356 ⟨trivial, a2355, trivial⟩

theorem a2357 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0058.g2357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2358 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0058.g2358 ⟨a2357, a2356, trivial, trivial⟩

theorem a2359 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2359 ⟨trivial, a2358, trivial⟩

theorem a2360 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2360 ⟨trivial, a2359, trivial⟩

theorem a2361 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0059.g2361 ⟨trivial, trivial, trivial, trivial⟩

theorem a2362 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0059.g2362 ⟨trivial, trivial, trivial, a2361, trivial⟩

theorem a2363 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0059.g2363 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2364 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0059.g2364 ⟨trivial, trivial, a2363, trivial⟩

theorem a2365 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2365 ⟨trivial, a2364, trivial⟩

theorem a2366 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 382 Block0059.g2366 ⟨trivial, a2365, trivial, trivial, trivial, trivial, trivial, trivial, a2362, trivial⟩

theorem a2367 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0059.g2367 ⟨a2366, a2360, a2353, trivial, trivial, a2351, trivial⟩

theorem a2368 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0059.g2368 ⟨a2367, trivial, trivial⟩

theorem a2369 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2369 ⟨trivial, a2368, trivial⟩

theorem a2370 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0059.g2370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2371 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0059.g2371 ⟨a2370, trivial, trivial, trivial, trivial⟩

theorem a2372 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 7, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0059.g2372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2373 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0059.g2373 ⟨a2372, trivial, trivial⟩

theorem a2374 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2374 ⟨trivial, a2373, trivial⟩

theorem a2375 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2375 ⟨trivial, a2374, trivial⟩

theorem a2376 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 7, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0059.g2376 ⟨trivial, trivial, trivial, trivial⟩

theorem a2377 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 7, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2377 ⟨trivial, a2376, trivial⟩

theorem a2378 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0059.g2378 ⟨trivial, a2377, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2379 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0059.g2379 ⟨a2378, a2375, trivial, trivial⟩

theorem a2380 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2380 ⟨trivial, a2379, trivial⟩

theorem a2381 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0059.g2381 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2382 : GoodAt (mkPar 12 5) tab12 [7, 8, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2382 ⟨trivial, a2381, trivial⟩

theorem a2383 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 383 Block0059.g2383 ⟨trivial, a2382, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2384 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 126 Block0059.g2384 ⟨a2383, a2380, trivial, trivial, trivial, trivial, trivial, trivial, a2371, trivial⟩

theorem a2385 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0059.g2385 ⟨a2384, a2369, a2348, trivial, trivial, a2347, trivial⟩

theorem a2386 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0059.g2386 ⟨a2385, trivial, trivial⟩

theorem a2387 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0059.g2387 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2388 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0059.g2388 ⟨a2387, trivial, trivial⟩

theorem a2389 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0059.g2389 ⟨trivial, trivial, a2388, trivial⟩

theorem a2390 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0059.g2390 ⟨trivial, trivial, trivial, trivial⟩

theorem a2391 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2391 ⟨trivial, a2390, trivial⟩

theorem a2392 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0059.g2392 ⟨trivial, trivial, trivial⟩

theorem a2393 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0059.g2393 ⟨trivial, trivial, trivial⟩

theorem a2394 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2394 ⟨trivial, a2393, trivial⟩

theorem a2395 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0059.g2395 ⟨trivial, a2394, trivial, trivial⟩

theorem a2396 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0059.g2396 ⟨trivial, trivial, trivial, a2395, trivial⟩

theorem a2397 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0059.g2397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2398 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0059.g2398 ⟨a2397, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a2396, trivial⟩

theorem a2399 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0059.g2399 ⟨a2398, a2392, a2391, trivial, trivial, a2389, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
