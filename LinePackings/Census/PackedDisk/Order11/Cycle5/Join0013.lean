module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0052
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0053
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0054
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0055
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0012

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a2080 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0052.g2080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2081 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 7 62 Block0052.g2081 ⟨a2080, trivial, trivial, trivial, trivial, trivial, a2079, trivial⟩

theorem a2082 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0052.g2082 ⟨a2081, a2078, trivial, trivial, a2076, trivial⟩

theorem a2083 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0052.g2083 ⟨a2082, a2075, trivial⟩

theorem a2084 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0052.g2084 ⟨trivial, a2083, trivial⟩

theorem a2085 : GoodAt (mkPar 11 5) tab11 [1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0052.g2085 ⟨a2084, a2071, trivial⟩

theorem a2086 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0052.g2086 ⟨trivial, trivial, trivial⟩

theorem a2087 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0052.g2087 ⟨trivial, a2086, trivial⟩

theorem a2088 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0052.g2088 ⟨trivial, trivial, trivial, trivial⟩

theorem a2089 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0052.g2089 ⟨trivial, trivial, trivial, trivial⟩

theorem a2090 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0052.g2090 ⟨trivial, a2089, trivial⟩

theorem a2091 : GoodAt (mkPar 11 5) tab11 [0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0052.g2091 ⟨trivial, a2090, a2088, trivial⟩

theorem a2092 : GoodAt (mkPar 11 5) tab11 [4, 3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0052.g2092 ⟨a2091, trivial⟩

theorem a2093 : GoodAt (mkPar 11 5) tab11 [3, 1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0052.g2093 ⟨trivial, a2092, trivial, trivial, trivial, trivial, trivial⟩

theorem a2094 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0052.g2094 ⟨a2093, a2087, trivial, trivial, trivial⟩

theorem a2095 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0052.g2095 ⟨a2094, trivial, trivial⟩

theorem a2096 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0052.g2096 ⟨a2095, trivial, trivial⟩

theorem a2097 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0052.g2097 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2098 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0052.g2098 ⟨trivial, trivial, a2097, trivial⟩

theorem a2099 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0052.g2099 ⟨a2098, trivial⟩

theorem a2100 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0052.g2100 ⟨trivial, a2099, trivial, trivial, trivial⟩

theorem a2101 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0052.g2101 ⟨a2100, trivial, trivial⟩

theorem a2102 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0052.g2102 ⟨a2101, trivial⟩

theorem a2103 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0052.g2103 ⟨trivial, a2102, trivial⟩

theorem a2104 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0052.g2104 ⟨trivial, a2103, trivial⟩

theorem a2105 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0052.g2105 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2106 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0052.g2106 ⟨a2105, a2104, trivial⟩

theorem a2107 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0052.g2107 ⟨trivial, trivial, trivial, trivial⟩

theorem a2108 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0052.g2108 ⟨a2107, trivial⟩

theorem a2109 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0052.g2109 ⟨trivial, a2108, trivial, trivial, trivial⟩

theorem a2110 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0052.g2110 ⟨a2109, trivial, trivial⟩

theorem a2111 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0052.g2111 ⟨a2110, trivial⟩

theorem a2112 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0052.g2112 ⟨trivial, a2111, trivial⟩

theorem a2113 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0052.g2113 ⟨trivial, a2112, trivial⟩

theorem a2114 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0052.g2114 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2115 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0052.g2115 ⟨a2114, a2113, trivial⟩

theorem a2116 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0052.g2116 ⟨trivial, a2115, trivial⟩

theorem a2117 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0052.g2117 ⟨trivial, trivial, trivial, trivial⟩

theorem a2118 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0052.g2118 ⟨trivial, trivial, trivial⟩

theorem a2119 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0052.g2119 ⟨trivial, a2118, trivial⟩

theorem a2120 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0053.g2120 ⟨trivial, a2119, trivial, trivial⟩

theorem a2121 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0053.g2121 ⟨trivial, a2120, trivial⟩

theorem a2122 : GoodAt (mkPar 11 5) tab11 [0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0053.g2122 ⟨trivial, trivial, trivial, trivial⟩

theorem a2123 : GoodAt (mkPar 11 5) tab11 [2, 4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0053.g2123 ⟨a2122, trivial⟩

theorem a2124 : GoodAt (mkPar 11 5) tab11 [4, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0053.g2124 ⟨trivial, a2123, trivial, trivial, trivial⟩

theorem a2125 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 239 Block0053.g2125 ⟨trivial, trivial, trivial, a2124, trivial, trivial, trivial, trivial, trivial⟩

theorem a2126 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0053.g2126 ⟨a2125, a2121, trivial, trivial, trivial, trivial, a2117, trivial⟩

theorem a2127 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0053.g2127 ⟨a2126, a2116, trivial, trivial, a2106, trivial⟩

theorem a2128 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0053.g2128 ⟨a2127, a2096, trivial⟩

theorem a2129 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0053.g2129 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2130 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0053.g2130 ⟨trivial, a2129, trivial⟩

theorem a2131 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0053.g2131 ⟨a2130, trivial⟩

theorem a2132 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0053.g2132 ⟨a2131, trivial, trivial⟩

theorem a2133 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0053.g2133 ⟨a2132, trivial⟩

theorem a2134 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0053.g2134 ⟨a2133, trivial⟩

theorem a2135 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0053.g2135 ⟨trivial, a2134, trivial⟩

theorem a2136 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0053.g2136 ⟨trivial, trivial, trivial⟩

theorem a2137 : GoodAt (mkPar 11 5) tab11 [4, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0053.g2137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2138 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0053.g2138 ⟨a2137, trivial, trivial, trivial, trivial, trivial⟩

theorem a2139 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0053.g2139 ⟨a2138, trivial, trivial, a2136, trivial⟩

theorem a2140 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0053.g2140 ⟨a2139, a2135, trivial⟩

theorem a2141 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0053.g2141 ⟨trivial, trivial, trivial⟩

theorem a2142 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0053.g2142 ⟨trivial, trivial, trivial⟩

theorem a2143 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0053.g2143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2144 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0053.g2144 ⟨a2143, a2142, a2141, trivial⟩

theorem a2145 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0053.g2145 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2146 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0053.g2146 ⟨a2145, trivial, trivial⟩

theorem a2147 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0053.g2147 ⟨trivial, a2146, trivial⟩

theorem a2148 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0053.g2148 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2149 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0053.g2149 ⟨trivial, trivial, trivial, trivial⟩

theorem a2150 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0053.g2150 ⟨trivial, a2149, trivial⟩

theorem a2151 : GoodAt (mkPar 11 5) tab11 [7, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0053.g2151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2152 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0053.g2152 ⟨a2151, a2150, trivial, trivial, trivial, trivial, trivial, a2148, trivial⟩

theorem a2153 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0053.g2153 ⟨a2152, a2147, trivial, trivial, a2144, trivial⟩

theorem a2154 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0053.g2154 ⟨a2153, a2140, trivial⟩

theorem a2155 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0053.g2155 ⟨trivial, trivial, trivial⟩

theorem a2156 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0053.g2156 ⟨trivial, a2155, trivial⟩

theorem a2157 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0053.g2157 ⟨a2156, a2154, trivial⟩

theorem a2158 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0053.g2158 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2159 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0053.g2159 ⟨a2158, trivial, trivial⟩

theorem a2160 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0054.g2160 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2161 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0054.g2161 ⟨a2160, trivial, trivial⟩

theorem a2162 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0054.g2162 ⟨trivial, a2161, trivial⟩

theorem a2163 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0054.g2163 ⟨trivial, trivial, trivial, trivial⟩

theorem a2164 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0054.g2164 ⟨trivial, a2163, trivial⟩

theorem a2165 : GoodAt (mkPar 11 5) tab11 [6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0054.g2165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2166 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block0054.g2166 ⟨a2165, a2164, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2167 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0054.g2167 ⟨a2166, a2162, a2159, trivial⟩

theorem a2168 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0054.g2168 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2169 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0054.g2169 ⟨a2168, trivial, trivial⟩

theorem a2170 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0054.g2170 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2171 : GoodAt (mkPar 11 5) tab11 [0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0054.g2171 ⟨a2170, trivial, trivial⟩

theorem a2172 : GoodAt (mkPar 11 5) tab11 [2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0054.g2172 ⟨trivial, a2171, trivial⟩

theorem a2173 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0054.g2173 ⟨trivial, a2172, trivial, a2169, trivial⟩

theorem a2174 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0054.g2174 ⟨trivial, trivial, trivial⟩

theorem a2175 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0054.g2175 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2176 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0054.g2176 ⟨a2175, a2174, trivial⟩

theorem a2177 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0054.g2177 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2178 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0054.g2178 ⟨a2177, trivial, trivial⟩

theorem a2179 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0054.g2179 ⟨trivial, a2178, trivial⟩

theorem a2180 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0054.g2180 ⟨trivial, trivial, trivial, trivial⟩

theorem a2181 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0054.g2181 ⟨trivial, a2180, trivial⟩

theorem a2182 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0054.g2182 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2183 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0054.g2183 ⟨a2182, a2181, trivial, trivial, trivial, trivial, trivial⟩

theorem a2184 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0054.g2184 ⟨a2183, a2179, a2176, trivial⟩

theorem a2185 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0054.g2185 ⟨trivial, a2184, trivial⟩

theorem a2186 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0054.g2186 ⟨trivial, trivial, trivial⟩

theorem a2187 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0054.g2187 ⟨trivial, a2186, trivial⟩

theorem a2188 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0054.g2188 ⟨trivial, a2187, trivial, trivial⟩

theorem a2189 : GoodAt (mkPar 11 5) tab11 [2, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0054.g2189 ⟨trivial, trivial, trivial⟩

theorem a2190 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0054.g2190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2191 : GoodAt (mkPar 11 5) tab11 [0, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0054.g2191 ⟨a2190, a2189, trivial, a2188, trivial⟩

theorem a2192 : GoodAt (mkPar 11 5) tab11 [0, 2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0054.g2192 ⟨trivial, trivial, trivial, trivial⟩

theorem a2193 : GoodAt (mkPar 11 5) tab11 [2, 5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0054.g2193 ⟨trivial, a2192, trivial⟩

theorem a2194 : GoodAt (mkPar 11 5) tab11 [5, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0054.g2194 ⟨trivial, a2193, trivial, trivial, trivial⟩

theorem a2195 : GoodAt (mkPar 11 5) tab11 [0, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0054.g2195 ⟨trivial, trivial, trivial, trivial⟩

theorem a2196 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0054.g2196 ⟨trivial, trivial, trivial, trivial⟩

theorem a2197 : GoodAt (mkPar 11 5) tab11 [2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0054.g2197 ⟨trivial, a2196, trivial⟩

theorem a2198 : GoodAt (mkPar 11 5) tab11 [3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0054.g2198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2199 : GoodAt (mkPar 11 5) tab11 [0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0054.g2199 ⟨a2198, a2197, trivial, a2195, trivial⟩

theorem a2200 : GoodAt (mkPar 11 5) tab11 [7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0055.g2200 ⟨trivial, a2199, trivial⟩

theorem a2201 : GoodAt (mkPar 11 5) tab11 [0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0055.g2201 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2202 : GoodAt (mkPar 11 5) tab11 [8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0055.g2202 ⟨trivial, a2201, trivial⟩

theorem a2203 : GoodAt (mkPar 11 5) tab11 [8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 767 Block0055.g2203 ⟨trivial, a2202, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2204 : GoodAt (mkPar 11 5) tab11 [6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block0055.g2204 ⟨a2203, a2200, trivial, a2194, trivial, trivial, trivial, trivial, a2191, trivial⟩

theorem a2205 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0055.g2205 ⟨a2204, a2185, trivial, a2173, trivial, trivial, a2167, trivial⟩

theorem a2206 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0055.g2206 ⟨a2205, a2157, a2128, trivial⟩

theorem a2207 : GoodAt (mkPar 11 5) tab11 [1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0055.g2207 ⟨trivial, trivial, trivial, trivial⟩

theorem a2208 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0055.g2208 ⟨a2207, trivial, trivial⟩

theorem a2209 : GoodAt (mkPar 11 5) tab11 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0055.g2209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2210 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0055.g2210 ⟨a2209, trivial, trivial, trivial, trivial⟩

theorem a2211 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0055.g2211 ⟨trivial, a2210, trivial⟩

theorem a2212 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0055.g2212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2213 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0055.g2213 ⟨a2212, a2211, trivial, trivial⟩

theorem a2214 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0055.g2214 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2215 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0055.g2215 ⟨a2214, a2213, trivial⟩

theorem a2216 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0055.g2216 ⟨a2215, trivial⟩

theorem a2217 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0055.g2217 ⟨trivial, a2216, trivial⟩

theorem a2218 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0055.g2218 ⟨a2217, trivial⟩

theorem a2219 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0055.g2219 ⟨a2218, trivial⟩

theorem a2220 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0055.g2220 ⟨trivial, trivial, trivial⟩

theorem a2221 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0055.g2221 ⟨trivial, a2220, trivial⟩

theorem a2222 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0055.g2222 ⟨trivial, a2221, trivial, trivial⟩

theorem a2223 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0055.g2223 ⟨trivial, a2222, trivial⟩

theorem a2224 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0055.g2224 ⟨trivial, trivial, trivial, trivial⟩

theorem a2225 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0055.g2225 ⟨trivial, a2224, trivial⟩

theorem a2226 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0055.g2226 ⟨trivial, a2225, trivial, trivial, trivial⟩

theorem a2227 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0055.g2227 ⟨a2226, trivial⟩

theorem a2228 : GoodAt (mkPar 11 5) tab11 [3, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0055.g2228 ⟨trivial, a2227, trivial, trivial, trivial, trivial⟩

theorem a2229 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0055.g2229 ⟨a2228, a2223, trivial, trivial, trivial⟩

theorem a2230 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0055.g2230 ⟨a2229, trivial, trivial⟩

theorem a2231 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0055.g2231 ⟨a2230, a2219, trivial⟩

theorem a2232 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0055.g2232 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2233 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0055.g2233 ⟨a2232, trivial, trivial⟩

theorem a2234 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0055.g2234 ⟨a2233, trivial⟩

theorem a2235 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0055.g2235 ⟨trivial, a2234, trivial⟩

theorem a2236 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0055.g2236 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2237 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0055.g2237 ⟨a2236, a2235, trivial⟩

theorem a2238 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0055.g2238 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2239 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0055.g2239 ⟨a2238, a2237, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
