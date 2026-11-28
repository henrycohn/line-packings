module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2128
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2129
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2130
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2131
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0531

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a85120 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2128.g85120 ⟨a85119, a85117, trivial⟩

theorem a85121 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2128.g85121 ⟨trivial, trivial, trivial, trivial⟩

theorem a85122 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2128.g85122 ⟨trivial, trivial, a85121, trivial⟩

theorem a85123 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2128.g85123 ⟨trivial, trivial, a85122, trivial⟩

theorem a85124 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2128.g85124 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85125 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2128.g85125 ⟨a85124, a85123, trivial⟩

theorem a85126 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2128.g85126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85127 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2128.g85127 ⟨a85126, a85125, trivial⟩

theorem a85128 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2128.g85128 ⟨trivial, trivial, trivial, trivial⟩

theorem a85129 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2128.g85129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85130 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2128.g85130 ⟨a85129, a85128, trivial⟩

theorem a85131 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2128.g85131 ⟨trivial, trivial, trivial, trivial⟩

theorem a85132 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2128.g85132 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85133 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2128.g85133 ⟨a85132, a85131, trivial⟩

theorem a85134 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2128.g85134 ⟨trivial, a85133, trivial⟩

theorem a85135 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2128.g85135 ⟨trivial, trivial, trivial, trivial⟩

theorem a85136 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2128.g85136 ⟨trivial, trivial, trivial, trivial, trivial, a85135, trivial⟩

theorem a85137 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2128.g85137 ⟨a85136, a85134, a85130, trivial⟩

theorem a85138 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2128.g85138 ⟨trivial, a85137, trivial⟩

theorem a85139 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2128.g85139 ⟨trivial, trivial, trivial, trivial⟩

theorem a85140 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2128.g85140 ⟨trivial, trivial, trivial, trivial⟩

theorem a85141 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2128.g85141 ⟨trivial, trivial, a85140, trivial⟩

theorem a85142 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2128.g85142 ⟨trivial, trivial, trivial, trivial⟩

theorem a85143 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2128.g85143 ⟨trivial, trivial, trivial, trivial⟩

theorem a85144 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2128.g85144 ⟨trivial, a85143, trivial⟩

theorem a85145 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2128.g85145 ⟨trivial, a85144, trivial, a85142, trivial⟩

theorem a85146 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2128.g85146 ⟨trivial, a85145, trivial⟩

theorem a85147 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 182 Block2128.g85147 ⟨trivial, a85146, trivial, trivial, a85141, trivial, trivial, a85139, trivial⟩

theorem a85148 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2128.g85148 ⟨a85147, a85138, trivial, trivial, trivial, a85127, trivial⟩

theorem a85149 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2128.g85149 ⟨a85148, a85120, trivial, trivial⟩

theorem a85150 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2128.g85150 ⟨trivial, trivial, trivial⟩

theorem a85151 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2128.g85151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85152 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2128.g85152 ⟨a85151, trivial, trivial, trivial, trivial⟩

theorem a85153 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2128.g85153 ⟨a85152, a85150, trivial, trivial⟩

theorem a85154 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2128.g85154 ⟨trivial, trivial, trivial, trivial⟩

theorem a85155 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2128.g85155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85156 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2128.g85156 ⟨a85155, trivial, trivial, trivial, a85154, trivial⟩

theorem a85157 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2128.g85157 ⟨a85156, a85153, trivial⟩

theorem a85158 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2128.g85158 ⟨trivial, trivial, trivial, trivial⟩

theorem a85159 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2128.g85159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2129.g85160 ⟨a85159, trivial, a85158, trivial⟩

theorem a85161 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2129.g85161 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85162 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2129.g85162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a85161, trivial⟩

theorem a85163 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2129.g85163 ⟨a85162, trivial, trivial, trivial, a85160, trivial⟩

theorem a85164 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2129.g85164 ⟨a85163, a85157, trivial⟩

theorem a85165 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2129.g85165 ⟨trivial, a85164, trivial⟩

theorem a85166 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2129.g85166 ⟨trivial, trivial, trivial⟩

theorem a85167 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2129.g85167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85168 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2129.g85168 ⟨a85167, trivial, a85166, trivial⟩

theorem a85169 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2129.g85169 ⟨trivial, trivial, trivial⟩

theorem a85170 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2129.g85170 ⟨trivial, a85169, trivial⟩

theorem a85171 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2129.g85171 ⟨trivial, a85170, trivial⟩

theorem a85172 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2129.g85172 ⟨trivial, trivial, trivial, trivial⟩

theorem a85173 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2129.g85173 ⟨trivial, a85172, trivial⟩

theorem a85174 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2129.g85174 ⟨trivial, trivial, trivial⟩

theorem a85175 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2129.g85175 ⟨trivial, a85174, trivial⟩

theorem a85176 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2129.g85176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85177 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2129.g85177 ⟨a85176, a85175, a85173, trivial⟩

theorem a85178 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2129.g85178 ⟨trivial, a85177, trivial⟩

theorem a85179 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2129.g85179 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85180 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2129.g85180 ⟨trivial, trivial, trivial⟩

theorem a85181 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2129.g85181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85182 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2129.g85182 ⟨trivial, a85181, trivial⟩

theorem a85183 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 366 Block2129.g85183 ⟨trivial, a85182, trivial, trivial, a85180, trivial, trivial, trivial, a85179, trivial⟩

theorem a85184 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2129.g85184 ⟨a85183, a85178, a85171, trivial, trivial, a85168, trivial⟩

theorem a85185 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2129.g85185 ⟨a85184, a85165, trivial, trivial⟩

theorem a85186 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2129.g85186 ⟨trivial, trivial, trivial⟩

theorem a85187 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2129.g85187 ⟨a85186, a85185, trivial⟩

theorem a85188 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2129.g85188 ⟨trivial, trivial, trivial⟩

theorem a85189 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2129.g85189 ⟨trivial, a85188, trivial⟩

theorem a85190 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2129.g85190 ⟨trivial, a85189, trivial, trivial, trivial⟩

theorem a85191 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2129.g85191 ⟨trivial, trivial, trivial, trivial⟩

theorem a85192 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2129.g85192 ⟨trivial, a85191, trivial⟩

theorem a85193 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2129.g85193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85194 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2129.g85194 ⟨a85193, a85192, trivial⟩

theorem a85195 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2129.g85195 ⟨trivial, a85194, trivial⟩

theorem a85196 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2129.g85196 ⟨trivial, trivial, trivial, trivial⟩

theorem a85197 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2129.g85197 ⟨trivial, a85196, trivial⟩

theorem a85198 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2129.g85198 ⟨trivial, a85197, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85199 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2129.g85199 ⟨a85198, a85195, a85190, trivial, trivial⟩

theorem a85200 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2130.g85200 ⟨trivial, trivial, trivial, trivial⟩

theorem a85201 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2130.g85201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85202 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2130.g85202 ⟨a85201, a85200, trivial⟩

theorem a85203 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2130.g85203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85204 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2130.g85204 ⟨a85203, trivial, a85202, trivial⟩

theorem a85205 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2130.g85205 ⟨trivial, a85204, trivial⟩

theorem a85206 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2130.g85206 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85207 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2130.g85207 ⟨trivial, a85206, trivial⟩

theorem a85208 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2130.g85208 ⟨trivial, a85207, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85209 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2130.g85209 ⟨a85208, a85205, trivial, trivial, trivial⟩

theorem a85210 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2130.g85210 ⟨trivial, a85209, trivial⟩

theorem a85211 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2130.g85211 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85212 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2130.g85212 ⟨trivial, trivial, trivial⟩

theorem a85213 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2130.g85213 ⟨trivial, a85212, trivial, trivial, trivial, trivial⟩

theorem a85214 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2130.g85214 ⟨trivial, a85213, trivial⟩

theorem a85215 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2130.g85215 ⟨trivial, a85214, trivial, trivial, trivial, trivial, trivial, a85211, trivial⟩

theorem a85216 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2130.g85216 ⟨a85215, a85210, trivial, trivial, trivial, a85199, trivial⟩

theorem a85217 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2130.g85217 ⟨a85216, a85187, a85149, trivial⟩

theorem a85218 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2130.g85218 ⟨trivial, trivial, trivial⟩

theorem a85219 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2130.g85219 ⟨trivial, a85218, trivial⟩

theorem a85220 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2130.g85220 ⟨trivial, a85219, trivial, trivial⟩

theorem a85221 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2130.g85221 ⟨trivial, trivial, trivial, trivial⟩

theorem a85222 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2130.g85222 ⟨trivial, a85221, trivial⟩

theorem a85223 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2130.g85223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85224 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2130.g85224 ⟨a85223, a85222, a85220, trivial⟩

theorem a85225 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2130.g85225 ⟨trivial, a85224, trivial⟩

theorem a85226 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2130.g85226 ⟨a85225, a85217, trivial⟩

theorem a85227 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2130.g85227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85228 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2130.g85228 ⟨trivial, trivial, a85227, trivial⟩

theorem a85229 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2130.g85229 ⟨trivial, trivial, a85228, trivial⟩

theorem a85230 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2130.g85230 ⟨trivial, a85229, trivial⟩

theorem a85231 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2130.g85231 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85232 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2130.g85232 ⟨a85231, a85230, trivial⟩

theorem a85233 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2130.g85233 ⟨trivial, a85232, trivial⟩

theorem a85234 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2130.g85234 ⟨trivial, trivial, trivial⟩

theorem a85235 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2130.g85235 ⟨trivial, trivial, trivial, trivial⟩

theorem a85236 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2130.g85236 ⟨trivial, a85235, trivial⟩

theorem a85237 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2130.g85237 ⟨trivial, a85236, trivial, trivial, trivial, trivial, a85234, trivial⟩

theorem a85238 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2130.g85238 ⟨a85237, a85233, trivial, trivial⟩

theorem a85239 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2130.g85239 ⟨trivial, trivial, trivial, trivial⟩

theorem a85240 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2131.g85240 ⟨trivial, a85239, trivial⟩

theorem a85241 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2131.g85241 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85242 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2131.g85242 ⟨a85241, a85240, trivial⟩

theorem a85243 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2131.g85243 ⟨trivial, a85242, trivial⟩

theorem a85244 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2131.g85244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85245 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2131.g85245 ⟨a85244, a85243, trivial, trivial⟩

theorem a85246 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2131.g85246 ⟨trivial, a85245, trivial⟩

theorem a85247 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2131.g85247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85248 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2131.g85248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85249 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2131.g85249 ⟨trivial, a85248, trivial⟩

theorem a85250 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2131.g85250 ⟨trivial, a85249, trivial, trivial, trivial, trivial, trivial, a85247, trivial⟩

theorem a85251 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2131.g85251 ⟨a85250, a85246, trivial, a85238, trivial⟩

theorem a85252 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2131.g85252 ⟨trivial, trivial, trivial, trivial⟩

theorem a85253 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2131.g85253 ⟨trivial, a85252, trivial⟩

theorem a85254 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2131.g85254 ⟨trivial, trivial, a85253, trivial⟩

theorem a85255 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2131.g85255 ⟨trivial, trivial, trivial, trivial⟩

theorem a85256 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2131.g85256 ⟨trivial, a85255, trivial⟩

theorem a85257 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2131.g85257 ⟨trivial, a85256, trivial⟩

theorem a85258 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2131.g85258 ⟨trivial, a85257, a85254, trivial⟩

theorem a85259 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2131.g85259 ⟨trivial, trivial, trivial, trivial⟩

theorem a85260 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2131.g85260 ⟨trivial, trivial, a85259, trivial⟩

theorem a85261 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2131.g85261 ⟨trivial, trivial, a85260, trivial⟩

theorem a85262 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2131.g85262 ⟨trivial, trivial, trivial⟩

theorem a85263 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2131.g85263 ⟨trivial, trivial, a85262, trivial⟩

theorem a85264 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2131.g85264 ⟨trivial, trivial, trivial, trivial⟩

theorem a85265 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2131.g85265 ⟨trivial, trivial, a85264, trivial⟩

theorem a85266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2131.g85266 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85267 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2131.g85267 ⟨a85266, a85265, trivial⟩

theorem a85268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2131.g85268 ⟨trivial, trivial, trivial, trivial⟩

theorem a85269 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2131.g85269 ⟨trivial, trivial, trivial, trivial, trivial, a85268, trivial⟩

theorem a85270 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2131.g85270 ⟨a85269, a85267, trivial⟩

theorem a85271 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2131.g85271 ⟨trivial, a85270, trivial⟩

theorem a85272 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2131.g85272 ⟨trivial, trivial, trivial⟩

theorem a85273 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2131.g85273 ⟨trivial, trivial, trivial, trivial⟩

theorem a85274 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2131.g85274 ⟨trivial, a85273, trivial⟩

theorem a85275 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2131.g85275 ⟨trivial, a85274, trivial, trivial, trivial, trivial, a85272, trivial⟩

theorem a85276 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2131.g85276 ⟨a85275, a85271, a85263, trivial, trivial⟩

theorem a85277 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2131.g85277 ⟨trivial, trivial, trivial, trivial⟩

theorem a85278 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2131.g85278 ⟨trivial, trivial, trivial⟩

theorem a85279 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2131.g85279 ⟨trivial, a85278, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
