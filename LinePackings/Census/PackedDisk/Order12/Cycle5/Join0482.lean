module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1928
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1929
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1930
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1931
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0481

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a77120 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1928.g77120 ⟨a77119, a77118, trivial, trivial⟩

theorem a77121 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1928.g77121 ⟨a77120, a77116, trivial⟩

theorem a77122 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1928.g77122 ⟨trivial, trivial, trivial, trivial⟩

theorem a77123 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1928.g77123 ⟨trivial, a77122, trivial⟩

theorem a77124 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1928.g77124 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77125 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1928.g77125 ⟨trivial, trivial, trivial, a77124, trivial⟩

theorem a77126 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1928.g77126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77127 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1928.g77127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77128 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 39 Block1928.g77128 ⟨a77127, trivial, a77126, a77125, trivial, trivial, trivial, trivial⟩

theorem a77129 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1928.g77129 ⟨a77128, trivial, trivial, a77123, trivial⟩

theorem a77130 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1928.g77130 ⟨a77129, a77121, trivial⟩

theorem a77131 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1928.g77131 ⟨trivial, trivial, trivial⟩

theorem a77132 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1928.g77132 ⟨trivial, a77131, trivial⟩

theorem a77133 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1928.g77133 ⟨trivial, a77132, trivial, trivial⟩

theorem a77134 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1928.g77134 ⟨trivial, a77133, trivial⟩

theorem a77135 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1928.g77135 ⟨trivial, trivial, trivial⟩

theorem a77136 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1928.g77136 ⟨trivial, a77135, trivial⟩

theorem a77137 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1928.g77137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77138 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1928.g77138 ⟨a77137, a77136, a77134, trivial⟩

theorem a77139 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1928.g77139 ⟨trivial, trivial, trivial⟩

theorem a77140 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1928.g77140 ⟨trivial, a77139, trivial⟩

theorem a77141 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1928.g77141 ⟨trivial, a77140, trivial, trivial, trivial⟩

theorem a77142 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1928.g77142 ⟨trivial, trivial, trivial⟩

theorem a77143 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1928.g77143 ⟨trivial, a77142, trivial⟩

theorem a77144 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1928.g77144 ⟨trivial, a77143, trivial⟩

theorem a77145 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1928.g77145 ⟨trivial, trivial, trivial, trivial⟩

theorem a77146 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1928.g77146 ⟨trivial, trivial, trivial, a77145, trivial⟩

theorem a77147 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1928.g77147 ⟨trivial, trivial, trivial, trivial⟩

theorem a77148 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1928.g77148 ⟨trivial, a77147, trivial⟩

theorem a77149 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1928.g77149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77150 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block1928.g77150 ⟨a77149, a77148, trivial, trivial, trivial, trivial, trivial, trivial, a77146, trivial⟩

theorem a77151 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1928.g77151 ⟨a77150, a77144, a77141, trivial, trivial, a77138, trivial⟩

theorem a77152 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1928.g77152 ⟨a77151, a77130, trivial⟩

theorem a77153 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1928.g77153 ⟨trivial, trivial, trivial⟩

theorem a77154 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1928.g77154 ⟨trivial, a77153, trivial⟩

theorem a77155 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1928.g77155 ⟨a77154, a77152, trivial⟩

theorem a77156 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1928.g77156 ⟨trivial, trivial, trivial⟩

theorem a77157 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1928.g77157 ⟨trivial, a77156, trivial⟩

theorem a77158 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1928.g77158 ⟨trivial, a77157, trivial⟩

theorem a77159 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1928.g77159 ⟨trivial, trivial, trivial, trivial⟩

theorem a77160 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1929.g77160 ⟨a77159, a77158, trivial⟩

theorem a77161 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1929.g77161 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77162 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1929.g77162 ⟨a77161, a77160, trivial⟩

theorem a77163 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1929.g77163 ⟨trivial, trivial, trivial⟩

theorem a77164 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1929.g77164 ⟨trivial, a77163, trivial⟩

theorem a77165 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1929.g77165 ⟨trivial, trivial, trivial, trivial⟩

theorem a77166 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1929.g77166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a77165, trivial⟩

theorem a77167 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1929.g77167 ⟨a77166, a77164, a77162, trivial⟩

theorem a77168 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1929.g77168 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77169 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block1929.g77169 ⟨trivial, trivial, trivial, a77168, trivial, trivial⟩

theorem a77170 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1929.g77170 ⟨trivial, trivial, trivial, trivial⟩

theorem a77171 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1929.g77171 ⟨trivial, trivial, trivial⟩

theorem a77172 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1929.g77172 ⟨trivial, a77171, trivial⟩

theorem a77173 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1929.g77173 ⟨trivial, trivial, trivial⟩

theorem a77174 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1929.g77174 ⟨trivial, a77173, trivial⟩

theorem a77175 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1929.g77175 ⟨trivial, a77174, trivial⟩

theorem a77176 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1929.g77176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77177 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1929.g77177 ⟨a77176, a77175, a77172, trivial⟩

theorem a77178 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1929.g77178 ⟨trivial, a77177, trivial⟩

theorem a77179 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1929.g77179 ⟨trivial, a77178, trivial, a77170, trivial⟩

theorem a77180 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1929.g77180 ⟨trivial, trivial, trivial, trivial⟩

theorem a77181 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1929.g77181 ⟨trivial, a77180, trivial⟩

theorem a77182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1929.g77182 ⟨trivial, a77181, trivial⟩

theorem a77183 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1929.g77183 ⟨trivial, a77182, trivial⟩

theorem a77184 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1929.g77184 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77185 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1929.g77185 ⟨a77184, a77183, trivial⟩

theorem a77186 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1929.g77186 ⟨trivial, trivial, trivial⟩

theorem a77187 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1929.g77187 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77188 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1929.g77188 ⟨a77187, a77186, trivial⟩

theorem a77189 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1929.g77189 ⟨trivial, a77188, trivial⟩

theorem a77190 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1929.g77190 ⟨trivial, trivial, trivial, trivial⟩

theorem a77191 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1929.g77191 ⟨trivial, trivial, trivial, trivial⟩

theorem a77192 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1929.g77192 ⟨trivial, a77191, trivial⟩

theorem a77193 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1929.g77193 ⟨trivial, a77192, trivial, trivial, trivial, trivial, a77190, trivial⟩

theorem a77194 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1929.g77194 ⟨a77193, a77189, a77185, trivial⟩

theorem a77195 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1929.g77195 ⟨trivial, a77194, trivial⟩

theorem a77196 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1929.g77196 ⟨trivial, trivial, trivial, trivial⟩

theorem a77197 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1929.g77197 ⟨trivial, trivial, trivial, a77196, trivial⟩

theorem a77198 : GoodAt (mkPar 12 5) tab12 [4, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1929.g77198 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77199 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1929.g77199 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77200 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1930.g77200 ⟨trivial, a77199, trivial⟩

theorem a77201 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1930.g77201 ⟨trivial, a77200, trivial, trivial, trivial⟩

theorem a77202 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1930.g77202 ⟨trivial, trivial, trivial, trivial⟩

theorem a77203 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1930.g77203 ⟨trivial, trivial, trivial, trivial⟩

theorem a77204 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1930.g77204 ⟨trivial, a77203, trivial⟩

theorem a77205 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1930.g77205 ⟨trivial, a77204, trivial, a77202, trivial⟩

theorem a77206 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1930.g77206 ⟨trivial, a77205, trivial⟩

theorem a77207 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1930.g77207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77208 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 174 Block1930.g77208 ⟨a77207, a77206, trivial, a77201, trivial, a77198, trivial, trivial, trivial, a77197, trivial⟩

theorem a77209 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block1930.g77209 ⟨a77208, a77195, trivial, a77179, a77169, trivial, trivial, a77167, trivial⟩

theorem a77210 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1930.g77210 ⟨a77209, a77155, a77107, a77079, trivial⟩

theorem a77211 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1930.g77211 ⟨trivial, trivial, trivial⟩

theorem a77212 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1930.g77212 ⟨trivial, trivial, trivial⟩

theorem a77213 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1930.g77213 ⟨trivial, a77212, trivial⟩

theorem a77214 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1930.g77214 ⟨trivial, a77213, trivial, trivial, trivial, trivial⟩

theorem a77215 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1930.g77215 ⟨a77214, a77211, trivial⟩

theorem a77216 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1930.g77216 ⟨trivial, trivial, trivial⟩

theorem a77217 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1930.g77217 ⟨trivial, trivial, trivial⟩

theorem a77218 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1930.g77218 ⟨trivial, a77217, trivial⟩

theorem a77219 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1930.g77219 ⟨trivial, a77218, trivial, trivial, trivial, trivial⟩

theorem a77220 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1930.g77220 ⟨a77219, a77216, trivial⟩

theorem a77221 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1930.g77221 ⟨trivial, trivial, a77220, trivial⟩

theorem a77222 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1930.g77222 ⟨trivial, trivial, trivial⟩

theorem a77223 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1930.g77223 ⟨trivial, trivial, trivial⟩

theorem a77224 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1930.g77224 ⟨trivial, a77223, trivial⟩

theorem a77225 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1930.g77225 ⟨trivial, a77224, trivial, trivial, trivial, trivial⟩

theorem a77226 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1930.g77226 ⟨a77225, a77222, trivial⟩

theorem a77227 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1930.g77227 ⟨trivial, a77226, trivial⟩

theorem a77228 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block1930.g77228 ⟨trivial, a77227, a77221, a77215, trivial⟩

theorem a77229 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1930.g77229 ⟨trivial, trivial, trivial⟩

theorem a77230 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1930.g77230 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77231 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1930.g77231 ⟨a77230, a77229, trivial⟩

theorem a77232 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1930.g77232 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77233 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1930.g77233 ⟨a77232, trivial, trivial⟩

theorem a77234 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1930.g77234 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77235 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1930.g77235 ⟨a77234, a77233, trivial⟩

theorem a77236 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1930.g77236 ⟨trivial, a77235, trivial⟩

theorem a77237 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1930.g77237 ⟨trivial, trivial, trivial, trivial⟩

theorem a77238 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1930.g77238 ⟨trivial, a77237, trivial⟩

theorem a77239 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1930.g77239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77240 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1931.g77240 ⟨a77239, a77238, trivial, trivial, trivial, trivial⟩

theorem a77241 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1931.g77241 ⟨a77240, a77236, a77231, trivial⟩

theorem a77242 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1931.g77242 ⟨trivial, trivial, trivial, trivial⟩

theorem a77243 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1931.g77243 ⟨a77242, trivial, a77241, trivial⟩

theorem a77244 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1931.g77244 ⟨trivial, trivial, trivial, trivial⟩

theorem a77245 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1931.g77245 ⟨trivial, trivial, trivial⟩

theorem a77246 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1931.g77246 ⟨trivial, a77245, trivial, trivial, trivial, trivial⟩

theorem a77247 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1931.g77247 ⟨trivial, trivial, a77246, trivial⟩

theorem a77248 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1931.g77248 ⟨a77247, trivial⟩

theorem a77249 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1931.g77249 ⟨trivial, a77248, trivial, trivial, trivial⟩

theorem a77250 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1931.g77250 ⟨a77249, a77244, trivial⟩

theorem a77251 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1931.g77251 ⟨a77250, trivial⟩

theorem a77252 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1931.g77252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77253 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1931.g77253 ⟨trivial, trivial, a77252, trivial⟩

theorem a77254 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1931.g77254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77255 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1931.g77255 ⟨a77254, a77253, trivial⟩

theorem a77256 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1931.g77256 ⟨trivial, a77255, trivial⟩

theorem a77257 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1931.g77257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77258 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1931.g77258 ⟨trivial, trivial, trivial, trivial⟩

theorem a77259 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1931.g77259 ⟨trivial, a77258, trivial⟩

theorem a77260 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 43 Block1931.g77260 ⟨trivial, a77259, trivial, a77257, trivial, trivial, trivial⟩

theorem a77261 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1931.g77261 ⟨a77260, a77256, trivial, trivial⟩

theorem a77262 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1931.g77262 ⟨a77261, a77251, trivial⟩

theorem a77263 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1931.g77263 ⟨trivial, trivial, trivial⟩

theorem a77264 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1931.g77264 ⟨a77263, trivial⟩

theorem a77265 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1931.g77265 ⟨trivial, a77264, trivial⟩

theorem a77266 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1931.g77266 ⟨trivial, a77265, trivial, trivial, trivial⟩

theorem a77267 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1931.g77267 ⟨a77266, trivial, trivial, trivial⟩

theorem a77268 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1931.g77268 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77269 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1931.g77269 ⟨a77268, trivial⟩

theorem a77270 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1931.g77270 ⟨trivial, a77269, trivial⟩

theorem a77271 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1931.g77271 ⟨trivial, a77270, trivial⟩

theorem a77272 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1931.g77272 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77273 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1931.g77273 ⟨a77272, a77271, trivial, trivial, trivial⟩

theorem a77274 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1931.g77274 ⟨a77273, trivial, a77267, trivial⟩

theorem a77275 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1931.g77275 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77276 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1931.g77276 ⟨a77275, trivial⟩

theorem a77277 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1931.g77277 ⟨trivial, a77276, trivial⟩

theorem a77278 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1931.g77278 ⟨trivial, a77277, trivial⟩

theorem a77279 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1931.g77279 ⟨trivial, a77278, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
