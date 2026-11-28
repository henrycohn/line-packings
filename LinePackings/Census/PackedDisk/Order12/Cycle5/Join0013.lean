module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0052
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0053
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0054
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0055
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0012

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a2080 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0052.g2080 ⟨a2079, a2078, trivial, trivial, trivial⟩

theorem a2081 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2081 ⟨trivial, a2080, trivial⟩

theorem a2082 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0052.g2082 ⟨trivial, trivial, trivial⟩

theorem a2083 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2083 ⟨trivial, a2082, trivial⟩

theorem a2084 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0052.g2084 ⟨trivial, a2083, trivial, trivial, trivial, trivial⟩

theorem a2085 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0052.g2085 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2086 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2086 ⟨trivial, a2085, trivial⟩

theorem a2087 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0052.g2087 ⟨trivial, a2086, trivial, trivial, trivial, a2084, trivial⟩

theorem a2088 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0052.g2088 ⟨a2087, a2081, a2074, trivial⟩

theorem a2089 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0052.g2089 ⟨trivial, trivial, trivial⟩

theorem a2090 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0052.g2090 ⟨a2089, a2088, trivial⟩

theorem a2091 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0052.g2091 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2092 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2092 ⟨trivial, a2091, trivial⟩

theorem a2093 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2093 ⟨trivial, a2092, trivial⟩

theorem a2094 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0052.g2094 ⟨trivial, a2093, trivial, trivial, trivial⟩

theorem a2095 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0052.g2095 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2096 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2096 ⟨trivial, a2095, trivial⟩

theorem a2097 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0052.g2097 ⟨trivial, a2096, trivial, trivial, a2094, trivial⟩

theorem a2098 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0052.g2098 ⟨trivial, trivial, trivial, trivial⟩

theorem a2099 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2099 ⟨trivial, a2098, trivial⟩

theorem a2100 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0052.g2100 ⟨trivial, a2099, trivial, trivial, trivial, trivial⟩

theorem a2101 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0052.g2101 ⟨trivial, trivial, trivial, trivial⟩

theorem a2102 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2102 ⟨trivial, a2101, trivial⟩

theorem a2103 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0052.g2103 ⟨trivial, a2102, trivial, trivial, trivial, trivial⟩

theorem a2104 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2104 ⟨trivial, a2103, trivial⟩

theorem a2105 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0052.g2105 ⟨trivial, a2104, trivial, a2100, trivial⟩

theorem a2106 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2106 ⟨trivial, a2105, trivial⟩

theorem a2107 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0052.g2107 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2108 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0052.g2108 ⟨a2107, trivial⟩

theorem a2109 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 63 Block0052.g2109 ⟨a2108, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2110 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0052.g2110 ⟨a2109, a2106, trivial, trivial, trivial, trivial, trivial, a2097, trivial⟩

theorem a2111 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0052.g2111 ⟨a2110, a2090, trivial, a2062, trivial, trivial, trivial, a2059, trivial⟩

theorem a2112 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0052.g2112 ⟨a2111, a2036, a1973, trivial, trivial, a1969, trivial⟩

theorem a2113 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0052.g2113 ⟨a2112, trivial, trivial⟩

theorem a2114 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0052.g2114 ⟨trivial, trivial, trivial, trivial⟩

theorem a2115 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0052.g2115 ⟨trivial, trivial, trivial, trivial⟩

theorem a2116 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2116 ⟨trivial, a2115, trivial⟩

theorem a2117 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0052.g2117 ⟨trivial, a2116, trivial⟩

theorem a2118 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0052.g2118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2119 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0052.g2119 ⟨a2118, a2117, trivial, trivial, trivial, a2114, trivial⟩

theorem a2120 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0053.g2120 ⟨a2119, trivial, trivial⟩

theorem a2121 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0053.g2121 ⟨trivial, a2120, trivial⟩

theorem a2122 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0053.g2122 ⟨a2121, a2113, trivial⟩

theorem a2123 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0053.g2123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2124 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0053.g2124 ⟨trivial, a2123, trivial⟩

theorem a2125 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0053.g2125 ⟨trivial, trivial, trivial, trivial, trivial, a2124, trivial⟩

theorem a2126 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0053.g2126 ⟨a2125, trivial, trivial⟩

theorem a2127 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0053.g2127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2128 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0053.g2128 ⟨a2127, trivial, a2126, trivial⟩

theorem a2129 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0053.g2129 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2130 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0053.g2130 ⟨trivial, trivial, a2129, trivial⟩

theorem a2131 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0053.g2131 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2132 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0053.g2132 ⟨trivial, a2131, trivial⟩

theorem a2133 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0053.g2133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2134 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0053.g2134 ⟨a2133, a2132, trivial, trivial, trivial⟩

theorem a2135 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0053.g2135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2136 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0053.g2136 ⟨a2135, a2134, trivial⟩

theorem a2137 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0053.g2137 ⟨trivial, a2136, trivial⟩

theorem a2138 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0053.g2138 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2139 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0053.g2139 ⟨trivial, a2138, trivial⟩

theorem a2140 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0053.g2140 ⟨trivial, trivial, trivial, trivial⟩

theorem a2141 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0053.g2141 ⟨trivial, a2140, trivial⟩

theorem a2142 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0053.g2142 ⟨trivial, a2141, trivial, trivial, trivial, a2139, trivial⟩

theorem a2143 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0053.g2143 ⟨a2142, a2137, trivial, trivial⟩

theorem a2144 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0053.g2144 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2145 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0053.g2145 ⟨trivial, trivial, trivial, trivial, a2144, trivial⟩

theorem a2146 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0053.g2146 ⟨a2145, a2143, trivial⟩

theorem a2147 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0053.g2147 ⟨trivial, a2146, trivial⟩

theorem a2148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0053.g2148 ⟨trivial, trivial, trivial⟩

theorem a2149 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0053.g2149 ⟨trivial, a2148, trivial⟩

theorem a2150 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0053.g2150 ⟨trivial, a2149, trivial, trivial⟩

theorem a2151 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0053.g2151 ⟨trivial, trivial, trivial, a2150, trivial⟩

theorem a2152 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0053.g2152 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2153 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0053.g2153 ⟨trivial, a2152, trivial⟩

theorem a2154 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0053.g2154 ⟨trivial, a2153, trivial⟩

theorem a2155 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0053.g2155 ⟨trivial, a2154, trivial, trivial, trivial⟩

theorem a2156 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0053.g2156 ⟨trivial, trivial, a2155, trivial⟩

theorem a2157 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0053.g2157 ⟨trivial, a2156, trivial⟩

theorem a2158 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0053.g2158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2159 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 126 Block0053.g2159 ⟨a2158, a2157, trivial, trivial, trivial, trivial, trivial, trivial, a2151, trivial⟩

theorem a2160 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0054.g2160 ⟨a2159, a2147, a2130, trivial, trivial, a2128, trivial⟩

theorem a2161 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0054.g2161 ⟨a2160, trivial, trivial⟩

theorem a2162 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 2, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0054.g2162 ⟨trivial, trivial, trivial, trivial⟩

theorem a2163 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0054.g2163 ⟨trivial, trivial, a2162, trivial⟩

theorem a2164 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0054.g2164 ⟨trivial, a2163, trivial⟩

theorem a2165 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0054.g2165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2166 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0054.g2166 ⟨a2165, a2164, trivial, trivial, trivial⟩

theorem a2167 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0054.g2167 ⟨a2166, trivial⟩

theorem a2168 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0054.g2168 ⟨a2167, trivial, trivial⟩

theorem a2169 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0054.g2169 ⟨trivial, trivial, trivial⟩

theorem a2170 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0054.g2170 ⟨trivial, a2169, trivial⟩

theorem a2171 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0054.g2171 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2172 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0054.g2172 ⟨trivial, a2171, trivial⟩

theorem a2173 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0054.g2173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2172, trivial⟩

theorem a2174 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0054.g2174 ⟨a2173, a2170, trivial, trivial, trivial⟩

theorem a2175 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0054.g2175 ⟨trivial, trivial, trivial⟩

theorem a2176 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0054.g2176 ⟨trivial, a2175, trivial, trivial, trivial, trivial⟩

theorem a2177 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0054.g2177 ⟨trivial, trivial, trivial, trivial, trivial, a2176, trivial⟩

theorem a2178 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0054.g2178 ⟨a2177, a2174, trivial⟩

theorem a2179 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0054.g2179 ⟨trivial, trivial, trivial, trivial⟩

theorem a2180 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0054.g2180 ⟨trivial, a2179, trivial⟩

theorem a2181 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0054.g2181 ⟨trivial, a2180, trivial⟩

theorem a2182 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0054.g2182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2183 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0054.g2183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2184 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0054.g2184 ⟨a2183, a2182, trivial⟩

theorem a2185 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0054.g2185 ⟨trivial, a2184, trivial⟩

theorem a2186 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0054.g2186 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2187 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0054.g2187 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2188 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0054.g2188 ⟨trivial, a2187, trivial⟩

theorem a2189 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0054.g2189 ⟨trivial, a2188, a2186, trivial⟩

theorem a2190 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0054.g2190 ⟨trivial, trivial, trivial, trivial⟩

theorem a2191 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0054.g2191 ⟨trivial, a2190, trivial⟩

theorem a2192 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0054.g2192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2193 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0054.g2193 ⟨a2192, a2191, trivial, trivial, trivial, trivial, a2189, trivial⟩

theorem a2194 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0054.g2194 ⟨a2193, a2185, a2181, trivial, trivial, a2178, trivial⟩

theorem a2195 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0054.g2195 ⟨a2194, trivial, trivial⟩

theorem a2196 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0054.g2196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2197 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0054.g2197 ⟨a2196, trivial, trivial, trivial⟩

theorem a2198 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0054.g2198 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2199 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0054.g2199 ⟨trivial, trivial, trivial, trivial, trivial, a2198, trivial⟩

theorem a2200 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0055.g2200 ⟨a2199, a2197, trivial⟩

theorem a2201 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0055.g2201 ⟨trivial, a2200, trivial⟩

theorem a2202 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0055.g2202 ⟨trivial, trivial, trivial, trivial⟩

theorem a2203 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0055.g2203 ⟨trivial, trivial, trivial, trivial⟩

theorem a2204 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0055.g2204 ⟨trivial, a2203, trivial⟩

theorem a2205 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0055.g2205 ⟨trivial, a2204, trivial, trivial, trivial, trivial, trivial, a2202, trivial⟩

theorem a2206 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0055.g2206 ⟨a2205, a2201, trivial, trivial⟩

theorem a2207 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0055.g2207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2208 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0055.g2208 ⟨a2207, trivial, trivial⟩

theorem a2209 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0055.g2209 ⟨trivial, a2208, trivial⟩

theorem a2210 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0055.g2210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2211 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0055.g2211 ⟨a2210, a2209, trivial, trivial⟩

theorem a2212 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0055.g2212 ⟨trivial, a2211, trivial⟩

theorem a2213 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0055.g2213 ⟨trivial, trivial, trivial, trivial⟩

theorem a2214 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0055.g2214 ⟨trivial, a2213, trivial⟩

theorem a2215 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0055.g2215 ⟨trivial, a2214, trivial, trivial, trivial⟩

theorem a2216 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0055.g2216 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2217 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0055.g2217 ⟨trivial, a2216, trivial⟩

theorem a2218 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0055.g2218 ⟨trivial, a2217, trivial, trivial, trivial, trivial, a2215, trivial⟩

theorem a2219 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0055.g2219 ⟨a2218, a2212, trivial, trivial, a2206, trivial⟩

theorem a2220 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0055.g2220 ⟨a2219, a2195, trivial⟩

theorem a2221 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0055.g2221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2222 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0055.g2222 ⟨a2221, trivial, trivial⟩

theorem a2223 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0055.g2223 ⟨trivial, a2222, trivial⟩

theorem a2224 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0055.g2224 ⟨trivial, a2223, trivial⟩

theorem a2225 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0055.g2225 ⟨a2224, a2220, trivial⟩

theorem a2226 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0055.g2226 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2227 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0055.g2227 ⟨trivial, a2226, trivial⟩

theorem a2228 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0055.g2228 ⟨trivial, trivial, trivial⟩

theorem a2229 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0055.g2229 ⟨trivial, a2228, trivial⟩

theorem a2230 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0055.g2230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2231 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0055.g2231 ⟨a2230, a2229, trivial, trivial, trivial, trivial, a2227, trivial⟩

theorem a2232 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0055.g2232 ⟨a2231, trivial, trivial⟩

theorem a2233 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0055.g2233 ⟨trivial, trivial, trivial, trivial⟩

theorem a2234 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0055.g2234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2233, trivial⟩

theorem a2235 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0055.g2235 ⟨a2234, trivial, a2232, trivial⟩

theorem a2236 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0055.g2236 ⟨trivial, trivial, trivial, trivial⟩

theorem a2237 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0055.g2237 ⟨trivial, trivial, a2236, trivial⟩

theorem a2238 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0055.g2238 ⟨trivial, trivial, trivial, trivial⟩

theorem a2239 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0055.g2239 ⟨trivial, a2238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
