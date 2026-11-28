module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0056
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0057
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0058
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0059
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0012
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0013

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a2240 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2240 ⟨trivial, a2239, trivial⟩

theorem a2241 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 5, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0056.g2241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2242 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0056.g2242 ⟨a2241, a2240, trivial, trivial, trivial, trivial, trivial, a2237, trivial⟩

theorem a2243 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0056.g2243 ⟨a2242, a2235, a2224, trivial, trivial⟩

theorem a2244 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2244 ⟨trivial, a2243, trivial⟩

theorem a2245 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0056.g2245 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2246 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2246 ⟨trivial, a2245, trivial⟩

theorem a2247 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2247 ⟨trivial, a2246, trivial⟩

theorem a2248 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0056.g2248 ⟨trivial, trivial, trivial, a2247, trivial⟩

theorem a2249 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2249 ⟨trivial, a2248, trivial⟩

theorem a2250 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0056.g2250 ⟨trivial, a2249, trivial, trivial, trivial, trivial⟩

theorem a2251 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0056.g2251 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2252 : GoodAt (mkPar 10 4) tab10 [1, 3, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2252 ⟨trivial, a2251, trivial⟩

theorem a2253 : GoodAt (mkPar 10 4) tab10 [3, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0056.g2253 ⟨trivial, a2252, trivial, trivial⟩

theorem a2254 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0056.g2254 ⟨trivial, trivial, trivial, trivial⟩

theorem a2255 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0056.g2255 ⟨trivial, trivial, trivial, a2254, trivial⟩

theorem a2256 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2256 ⟨trivial, a2255, trivial⟩

theorem a2257 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0056.g2257 ⟨trivial, a2256, trivial, trivial, trivial, trivial⟩

theorem a2258 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2258 ⟨trivial, a2257, trivial⟩

theorem a2259 : GoodAt (mkPar 10 4) tab10 [6, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0056.g2259 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2260 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0056.g2260 ⟨a2259, a2258, trivial, a2253, trivial, trivial, a2250, trivial⟩

theorem a2261 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0056.g2261 ⟨a2260, a2244, trivial, a2223, trivial, trivial, a2217, trivial⟩

theorem a2262 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0056.g2262 ⟨a2261, a2198, trivial, trivial, trivial, a2133, trivial⟩

theorem a2263 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0056.g2263 ⟨a2262, a2067, a1996, trivial⟩

theorem a2264 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0056.g2264 ⟨trivial, trivial, trivial, trivial⟩

theorem a2265 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2265 ⟨trivial, a2264, trivial⟩

theorem a2266 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2266 ⟨trivial, a2265, trivial⟩

theorem a2267 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0056.g2267 ⟨a2266, trivial⟩

theorem a2268 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0056.g2268 ⟨trivial, trivial, trivial, trivial⟩

theorem a2269 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0056.g2269 ⟨a2268, trivial, trivial⟩

theorem a2270 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0056.g2270 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2271 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0056.g2271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2272 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0056.g2272 ⟨a2271, trivial, trivial, a2270, trivial⟩

theorem a2273 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0056.g2273 ⟨a2272, trivial, trivial, trivial⟩

theorem a2274 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0056.g2274 ⟨a2273, a2269, trivial⟩

theorem a2275 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0056.g2275 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2276 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0056.g2276 ⟨a2275, trivial, trivial, trivial⟩

theorem a2277 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0056.g2277 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2278 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0056.g2278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2279 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0056.g2279 ⟨trivial, a2278, trivial⟩

theorem a2280 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2281 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0057.g2281 ⟨a2280, a2279, trivial, trivial, a2277, trivial⟩

theorem a2282 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0057.g2282 ⟨a2281, a2276, trivial⟩

theorem a2283 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2284 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2284 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2285 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2285 ⟨trivial, a2284, trivial⟩

theorem a2286 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2287 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0057.g2287 ⟨a2286, a2285, a2283, trivial⟩

theorem a2288 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2288 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2289 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2289 ⟨trivial, a2288, trivial⟩

theorem a2290 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2291 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0057.g2291 ⟨trivial, trivial, trivial, trivial, a2290, trivial⟩

theorem a2292 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0057.g2292 ⟨a2291, a2289, trivial, trivial, a2287, trivial⟩

theorem a2293 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0057.g2293 ⟨a2292, trivial, trivial, a2282, trivial⟩

theorem a2294 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0057.g2294 ⟨a2293, a2274, trivial⟩

theorem a2295 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0057.g2295 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2296 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0057.g2296 ⟨a2295, trivial, trivial⟩

theorem a2297 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2298 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0057.g2298 ⟨a2297, trivial, trivial⟩

theorem a2299 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0057.g2299 ⟨trivial, trivial, trivial, trivial⟩

theorem a2300 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2300 ⟨trivial, a2299, trivial⟩

theorem a2301 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2302 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0057.g2302 ⟨a2301, a2300, trivial, trivial, a2298, trivial⟩

theorem a2303 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0057.g2303 ⟨a2302, a2296, trivial⟩

theorem a2304 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0057.g2304 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2305 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0057.g2305 ⟨a2304, trivial, trivial⟩

theorem a2306 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0057.g2306 ⟨trivial, trivial, trivial, trivial⟩

theorem a2307 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0057.g2307 ⟨trivial, trivial, trivial, trivial⟩

theorem a2308 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2308 ⟨trivial, a2307, trivial⟩

theorem a2309 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2309 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2310 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0057.g2310 ⟨a2309, a2308, trivial, trivial, a2306, trivial⟩

theorem a2311 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0057.g2311 ⟨a2310, a2305, trivial⟩

theorem a2312 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2312 ⟨trivial, a2311, trivial⟩

theorem a2313 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2314 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0057.g2314 ⟨a2313, trivial, trivial⟩

theorem a2315 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2316 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0057.g2316 ⟨a2315, trivial, trivial⟩

theorem a2317 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0057.g2317 ⟨trivial, a2316, trivial⟩

theorem a2318 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0057.g2318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2319 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0057.g2319 ⟨a2318, a2317, a2314, trivial⟩

theorem a2320 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0058.g2320 ⟨trivial, trivial, trivial, trivial⟩

theorem a2321 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0058.g2321 ⟨trivial, trivial, trivial, trivial⟩

theorem a2322 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2322 ⟨trivial, a2321, trivial⟩

theorem a2323 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0058.g2323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2324 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0058.g2324 ⟨a2323, a2322, a2320, trivial⟩

theorem a2325 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2325 ⟨trivial, a2324, trivial⟩

theorem a2326 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0058.g2326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2327 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0058.g2327 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2328 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2328 ⟨trivial, a2327, trivial⟩

theorem a2329 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0058.g2329 ⟨trivial, a2328, trivial, trivial, trivial, trivial, a2326, trivial⟩

theorem a2330 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0058.g2330 ⟨a2329, a2325, trivial, trivial, trivial, a2319, trivial⟩

theorem a2331 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0058.g2331 ⟨a2330, a2312, a2303, trivial⟩

theorem a2332 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0058.g2332 ⟨trivial, trivial, trivial⟩

theorem a2333 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2333 ⟨trivial, a2332, trivial⟩

theorem a2334 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0058.g2334 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2335 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0058.g2335 ⟨a2334, trivial, trivial, trivial⟩

theorem a2336 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0058.g2336 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2337 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0058.g2337 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2338 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2338 ⟨trivial, a2337, trivial⟩

theorem a2339 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0058.g2339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2340 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0058.g2340 ⟨a2339, a2338, trivial, trivial, a2336, trivial⟩

theorem a2341 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0058.g2341 ⟨a2340, a2335, trivial⟩

theorem a2342 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2342 ⟨trivial, a2341, trivial⟩

theorem a2343 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0058.g2343 ⟨trivial, trivial, trivial, trivial⟩

theorem a2344 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2344 ⟨trivial, a2343, trivial⟩

theorem a2345 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0058.g2345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2346 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0058.g2346 ⟨a2345, a2344, trivial, trivial⟩

theorem a2347 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0058.g2347 ⟨trivial, trivial, trivial, trivial⟩

theorem a2348 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0058.g2348 ⟨trivial, trivial, trivial, trivial⟩

theorem a2349 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2349 ⟨trivial, a2348, trivial⟩

theorem a2350 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0058.g2350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2351 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0058.g2351 ⟨a2350, a2349, a2347, trivial⟩

theorem a2352 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2352 ⟨trivial, a2351, trivial⟩

theorem a2353 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0058.g2353 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2354 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0058.g2354 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2355 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2355 ⟨trivial, a2354, trivial⟩

theorem a2356 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0058.g2356 ⟨trivial, a2355, trivial, trivial, trivial, trivial, a2353, trivial⟩

theorem a2357 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0058.g2357 ⟨a2356, a2352, trivial, a2346, trivial⟩

theorem a2358 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0058.g2358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2359 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0058.g2359 ⟨trivial, a2358, trivial⟩

theorem a2360 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2360 ⟨trivial, a2359, trivial⟩

theorem a2361 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0059.g2361 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2362 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0059.g2362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2363 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2363 ⟨trivial, a2362, trivial⟩

theorem a2364 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0059.g2364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2365 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0059.g2365 ⟨a2364, a2363, a2361, trivial⟩

theorem a2366 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2366 ⟨trivial, a2365, trivial⟩

theorem a2367 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0059.g2367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2368 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0059.g2368 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2369 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2369 ⟨trivial, a2368, trivial⟩

theorem a2370 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0059.g2370 ⟨trivial, a2369, trivial, trivial, a2367, trivial⟩

theorem a2371 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0059.g2371 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2372 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2372 ⟨trivial, a2371, trivial⟩

theorem a2373 : GoodAt (mkPar 10 4) tab10 [5, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0059.g2373 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2374 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0059.g2374 ⟨a2373, a2372, trivial, trivial, trivial, a2370, trivial⟩

theorem a2375 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0059.g2375 ⟨a2374, a2366, a2360, trivial, trivial, a2357, trivial⟩

theorem a2376 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0059.g2376 ⟨a2375, a2342, a2333, trivial, a2331, trivial⟩

theorem a2377 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0059.g2377 ⟨a2376, a2294, trivial⟩

theorem a2378 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0059.g2378 ⟨trivial, trivial, trivial⟩

theorem a2379 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0059.g2379 ⟨trivial, trivial, trivial, trivial⟩

theorem a2380 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0059.g2380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2381 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0059.g2381 ⟨a2380, trivial, trivial, trivial, a2379, trivial⟩

theorem a2382 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0059.g2382 ⟨a2381, a2378, trivial⟩

theorem a2383 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2383 ⟨trivial, a2382, trivial⟩

theorem a2384 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0059.g2384 ⟨a2383, a2377, trivial⟩

theorem a2385 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0059.g2385 ⟨trivial, trivial, trivial, trivial⟩

theorem a2386 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0059.g2386 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2387 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0059.g2387 ⟨trivial, trivial, trivial, a2386, trivial⟩

theorem a2388 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0059.g2388 ⟨a2387, trivial, a2385, trivial⟩

theorem a2389 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0059.g2389 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2390 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0059.g2390 ⟨trivial, a2389, trivial⟩

theorem a2391 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0059.g2391 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2392 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0059.g2392 ⟨trivial, trivial, trivial, trivial, a2391, trivial⟩

theorem a2393 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0059.g2393 ⟨a2392, a2390, trivial, trivial, trivial⟩

theorem a2394 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0059.g2394 ⟨a2393, a2388, trivial⟩

theorem a2395 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0059.g2395 ⟨trivial, trivial, trivial⟩

theorem a2396 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0059.g2396 ⟨trivial, trivial, trivial, trivial⟩

theorem a2397 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0059.g2397 ⟨trivial, trivial, trivial, trivial, trivial, a2396, trivial⟩

theorem a2398 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0059.g2398 ⟨a2397, trivial, trivial, a2395, trivial⟩

theorem a2399 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0059.g2399 ⟨a2398, a2394, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
