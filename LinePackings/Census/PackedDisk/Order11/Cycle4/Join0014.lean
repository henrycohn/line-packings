module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0056
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0057
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0058
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0059
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0013

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a2240 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2240 ⟨trivial, a2239, trivial⟩

theorem a2241 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2241 ⟨trivial, a2240, trivial⟩

theorem a2242 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0056.g2242 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2243 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0056.g2243 ⟨a2242, trivial, trivial, trivial, a2241, trivial⟩

theorem a2244 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0056.g2244 ⟨a2243, a2238, trivial, a2236, trivial⟩

theorem a2245 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0056.g2245 ⟨trivial, trivial, trivial⟩

theorem a2246 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0056.g2246 ⟨trivial, trivial, trivial, trivial⟩

theorem a2247 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0056.g2247 ⟨trivial, trivial, trivial, trivial⟩

theorem a2248 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0056.g2248 ⟨trivial, trivial, a2247, trivial⟩

theorem a2249 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0056.g2249 ⟨trivial, trivial, trivial, trivial⟩

theorem a2250 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0056.g2250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2251 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0056.g2251 ⟨a2250, trivial, trivial, trivial, trivial, a2249, trivial⟩

theorem a2252 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0056.g2252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2253 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2253 ⟨trivial, a2252, trivial⟩

theorem a2254 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0056.g2254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2255 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0056.g2255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2254, trivial⟩

theorem a2256 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0056.g2256 ⟨a2255, a2253, trivial, a2251, trivial⟩

theorem a2257 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2257 ⟨trivial, a2256, trivial⟩

theorem a2258 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0056.g2258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2259 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0056.g2259 ⟨trivial, trivial, trivial, a2258, trivial⟩

theorem a2260 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0056.g2260 ⟨trivial, trivial, trivial, trivial⟩

theorem a2261 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0056.g2261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2262 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0056.g2262 ⟨trivial, trivial, trivial, trivial, a2261, trivial⟩

theorem a2263 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2263 ⟨trivial, a2262, trivial⟩

theorem a2264 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0056.g2264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2265 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0056.g2265 ⟨a2264, a2263, a2260, trivial, trivial, trivial, a2259, trivial⟩

theorem a2266 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 3 Block0056.g2266 ⟨a2265, a2257, a2248, a2246, trivial, trivial, trivial⟩

theorem a2267 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0056.g2267 ⟨a2266, a2245, a2244, trivial, trivial⟩

theorem a2268 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0056.g2268 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2269 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0056.g2269 ⟨a2268, trivial, trivial, trivial⟩

theorem a2270 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0056.g2270 ⟨trivial, trivial, trivial⟩

theorem a2271 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0056.g2271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2272 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0056.g2272 ⟨a2271, trivial, trivial, trivial, a2270, trivial⟩

theorem a2273 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0056.g2273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2274 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0056.g2274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2273, trivial⟩

theorem a2275 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0056.g2275 ⟨a2274, trivial, a2272, trivial⟩

theorem a2276 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0056.g2276 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2277 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0056.g2277 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2278 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0056.g2278 ⟨a2277, trivial, trivial, a2276, trivial⟩

theorem a2279 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2279 ⟨trivial, a2278, trivial⟩

theorem a2280 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2280 ⟨trivial, a2279, trivial⟩

theorem a2281 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0057.g2281 ⟨trivial, trivial, trivial⟩

theorem a2282 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2283 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0057.g2283 ⟨a2282, trivial, trivial, trivial, a2281, trivial⟩

theorem a2284 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2284 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2285 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2285 ⟨trivial, a2284, trivial⟩

theorem a2286 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2287 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0057.g2287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2286, trivial⟩

theorem a2288 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0057.g2288 ⟨a2287, a2285, trivial, a2283, trivial⟩

theorem a2289 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2289 ⟨trivial, a2288, trivial⟩

theorem a2290 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2291 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0057.g2291 ⟨trivial, trivial, trivial, a2290, trivial⟩

theorem a2292 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0057.g2292 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2293 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2293 ⟨trivial, a2292, trivial⟩

theorem a2294 : GoodAt (mkPar 11 4) tab11 [4, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2294 ⟨trivial, a2293, trivial⟩

theorem a2295 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0057.g2295 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2296 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2296 ⟨trivial, a2295, trivial⟩

theorem a2297 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2298 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0057.g2298 ⟨a2297, a2296, a2294, trivial, trivial, trivial, a2291, trivial⟩

theorem a2299 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0057.g2299 ⟨a2298, a2289, a2280, trivial, trivial, trivial, a2275, trivial⟩

theorem a2300 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0057.g2300 ⟨a2299, a2269, trivial, trivial⟩

theorem a2301 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0057.g2301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2302 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0057.g2302 ⟨a2301, trivial, trivial, trivial⟩

theorem a2303 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2303 ⟨trivial, a2302, trivial⟩

theorem a2304 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0057.g2304 ⟨a2303, a2300, trivial⟩

theorem a2305 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2306 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0057.g2306 ⟨a2305, trivial, trivial, trivial, trivial⟩

theorem a2307 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0057.g2307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2308 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0057.g2308 ⟨trivial, trivial, a2307, trivial⟩

theorem a2309 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2309 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2310 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2311 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0057.g2311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2312 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0057.g2312 ⟨trivial, trivial, trivial, a2311, trivial⟩

theorem a2313 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2313 ⟨trivial, a2312, trivial⟩

theorem a2314 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0057.g2314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2315 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0057.g2315 ⟨a2314, a2313, a2310, a2309, trivial, trivial, trivial, a2308, trivial⟩

theorem a2316 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0057.g2316 ⟨a2315, trivial, a2306, trivial, trivial⟩

theorem a2317 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2317 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2318 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2319 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0057.g2319 ⟨trivial, trivial, trivial⟩

theorem a2320 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0058.g2320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2321 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0058.g2321 ⟨a2320, trivial, trivial, trivial, trivial, a2319, trivial⟩

theorem a2322 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0058.g2322 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2323 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0058.g2323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2322, trivial⟩

theorem a2324 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0058.g2324 ⟨a2323, trivial, a2321, trivial⟩

theorem a2325 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2325 ⟨trivial, a2324, trivial⟩

theorem a2326 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0058.g2326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2327 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0058.g2327 ⟨trivial, trivial, a2326, trivial⟩

theorem a2328 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0058.g2328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2329 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0058.g2329 ⟨trivial, trivial, trivial, a2328, trivial⟩

theorem a2330 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2330 ⟨trivial, a2329, trivial⟩

theorem a2331 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0058.g2331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2332 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0058.g2332 ⟨a2331, a2330, trivial, trivial, trivial, trivial, trivial, a2327, trivial⟩

theorem a2333 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0058.g2333 ⟨a2332, a2325, trivial, a2318, trivial, trivial⟩

theorem a2334 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2334 ⟨trivial, a2333, trivial⟩

theorem a2335 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0058.g2335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2336 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0058.g2336 ⟨trivial, trivial, a2335, trivial⟩

theorem a2337 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2337 ⟨trivial, a2336, trivial⟩

theorem a2338 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0058.g2338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2339 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0058.g2339 ⟨a2338, a2337, trivial, trivial, trivial, trivial⟩

theorem a2340 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0058.g2340 ⟨trivial, trivial, trivial, trivial⟩

theorem a2341 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 6, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0058.g2341 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2342 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0058.g2342 ⟨trivial, trivial, trivial, a2341, trivial⟩

theorem a2343 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2343 ⟨trivial, a2342, trivial⟩

theorem a2344 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0058.g2344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2345 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0058.g2345 ⟨a2344, a2343, trivial, trivial, trivial, trivial, trivial⟩

theorem a2346 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2346 ⟨trivial, a2345, trivial⟩

theorem a2347 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0058.g2347 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2348 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0058.g2348 ⟨a2347, a2346, a2340, trivial, trivial, trivial, trivial, a2339, trivial⟩

theorem a2349 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 10 Block0058.g2349 ⟨a2348, a2334, trivial, a2317, trivial, a2316, trivial⟩

theorem a2350 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0058.g2350 ⟨a2349, a2304, a2267, trivial⟩

theorem a2351 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0058.g2351 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2352 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0058.g2352 ⟨a2351, trivial, trivial, trivial, trivial⟩

theorem a2353 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0058.g2353 ⟨trivial, trivial, trivial, trivial⟩

theorem a2354 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2354 ⟨trivial, a2353, trivial⟩

theorem a2355 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0058.g2355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2356 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0058.g2356 ⟨a2355, a2354, a2352, trivial⟩

theorem a2357 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0058.g2357 ⟨a2356, trivial⟩

theorem a2358 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0058.g2358 ⟨a2357, a2350, trivial⟩

theorem a2359 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0058.g2359 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2360 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0059.g2360 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2361 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2361 ⟨trivial, a2360, trivial⟩

theorem a2362 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2362 ⟨trivial, a2361, trivial⟩

theorem a2363 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2363 ⟨trivial, a2362, trivial⟩

theorem a2364 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0059.g2364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2365 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0059.g2365 ⟨a2364, a2363, trivial, a2359, trivial⟩

theorem a2366 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0059.g2366 ⟨trivial, trivial, trivial, trivial⟩

theorem a2367 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0059.g2367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2368 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0059.g2368 ⟨trivial, trivial, trivial, a2367, trivial⟩

theorem a2369 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2369 ⟨trivial, a2368, trivial⟩

theorem a2370 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0059.g2370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2371 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 15 Block0059.g2371 ⟨a2370, a2369, a2366, trivial, trivial, trivial, trivial, trivial⟩

theorem a2372 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0059.g2372 ⟨a2371, trivial, a2365, trivial, trivial⟩

theorem a2373 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0059.g2373 ⟨trivial, trivial, trivial⟩

theorem a2374 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0059.g2374 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2375 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2375 ⟨trivial, a2374, trivial⟩

theorem a2376 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 79 Block0059.g2376 ⟨trivial, a2375, a2373, trivial, trivial, trivial, trivial, trivial⟩

theorem a2377 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0059.g2377 ⟨a2376, trivial, trivial, trivial⟩

theorem a2378 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2378 ⟨trivial, a2377, trivial⟩

theorem a2379 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0059.g2379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2380 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0059.g2380 ⟨trivial, trivial, trivial, trivial⟩

theorem a2381 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2381 ⟨trivial, a2380, trivial⟩

theorem a2382 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0059.g2382 ⟨trivial, a2381, trivial, trivial, trivial, trivial⟩

theorem a2383 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2383 ⟨trivial, a2382, trivial⟩

theorem a2384 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0059.g2384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2385 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0059.g2385 ⟨a2384, a2383, trivial, trivial, trivial, a2379, trivial⟩

theorem a2386 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0059.g2386 ⟨a2385, a2378, a2372, trivial⟩

theorem a2387 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0059.g2387 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2388 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0059.g2388 ⟨trivial, trivial, trivial, trivial⟩

theorem a2389 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0059.g2389 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2390 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2390 ⟨trivial, a2389, trivial⟩

theorem a2391 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0059.g2391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2392 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0059.g2392 ⟨a2391, a2390, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2393 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 9 Block0059.g2393 ⟨a2392, trivial, a2388, a2387, trivial, trivial⟩

theorem a2394 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0059.g2394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2395 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0059.g2395 ⟨a2394, trivial, trivial, trivial⟩

theorem a2396 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0059.g2396 ⟨trivial, trivial, a2395, trivial⟩

theorem a2397 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0059.g2397 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2398 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0059.g2398 ⟨trivial, trivial, trivial, trivial⟩

theorem a2399 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0059.g2399 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
