module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1828
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1829
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1830
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1831
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0456

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a73120 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73120 ⟨trivial, a73119, trivial⟩

theorem a73121 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1828.g73121 ⟨trivial, trivial, trivial, trivial⟩

theorem a73122 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73122 ⟨trivial, a73121, trivial⟩

theorem a73123 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1828.g73123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73124 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1828.g73124 ⟨a73123, a73122, trivial, trivial, trivial, trivial, trivial⟩

theorem a73125 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1828.g73125 ⟨a73124, a73120, a73117, trivial⟩

theorem a73126 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1828.g73126 ⟨trivial, trivial, trivial⟩

theorem a73127 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1828.g73127 ⟨trivial, trivial, trivial, trivial⟩

theorem a73128 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73128 ⟨trivial, a73127, trivial⟩

theorem a73129 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1828.g73129 ⟨trivial, a73128, trivial, trivial, trivial, trivial⟩

theorem a73130 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1828.g73130 ⟨a73129, a73126, trivial⟩

theorem a73131 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73131 ⟨trivial, a73130, trivial⟩

theorem a73132 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1828.g73132 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73133 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1828.g73133 ⟨trivial, trivial, trivial, trivial⟩

theorem a73134 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73134 ⟨trivial, a73133, trivial⟩

theorem a73135 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1828.g73135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73136 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73136 ⟨trivial, a73135, trivial⟩

theorem a73137 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1828.g73137 ⟨trivial, a73136, trivial, trivial, trivial⟩

theorem a73138 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1828.g73138 ⟨a73137, trivial⟩

theorem a73139 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73139 ⟨trivial, a73138, trivial⟩

theorem a73140 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73140 ⟨trivial, a73139, trivial⟩

theorem a73141 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 239 Block1828.g73141 ⟨trivial, trivial, trivial, a73140, trivial, trivial, trivial, trivial, trivial⟩

theorem a73142 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1828.g73142 ⟨a73141, a73134, trivial, trivial, trivial, trivial, a73132, trivial⟩

theorem a73143 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1828.g73143 ⟨a73142, a73131, trivial, trivial, a73125, trivial⟩

theorem a73144 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1828.g73144 ⟨a73143, a73115, trivial⟩

theorem a73145 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1828.g73145 ⟨trivial, trivial, trivial⟩

theorem a73146 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73146 ⟨trivial, a73145, trivial⟩

theorem a73147 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73147 ⟨trivial, a73146, trivial⟩

theorem a73148 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1828.g73148 ⟨a73147, a73144, trivial⟩

theorem a73149 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1828.g73149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73150 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1828.g73150 ⟨a73149, trivial, trivial⟩

theorem a73151 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1828.g73151 ⟨a73150, trivial, trivial⟩

theorem a73152 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1828.g73152 ⟨trivial, trivial, trivial, trivial⟩

theorem a73153 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1828.g73153 ⟨trivial, trivial, a73152, trivial⟩

theorem a73154 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73154 ⟨trivial, a73153, trivial⟩

theorem a73155 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73155 ⟨trivial, a73154, trivial⟩

theorem a73156 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1828.g73156 ⟨trivial, trivial, trivial⟩

theorem a73157 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73157 ⟨trivial, a73156, trivial⟩

theorem a73158 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1828.g73158 ⟨trivial, a73157, trivial⟩

theorem a73159 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1828.g73159 ⟨trivial, trivial, trivial, trivial⟩

theorem a73160 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1829.g73160 ⟨trivial, a73159, trivial⟩

theorem a73161 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1829.g73161 ⟨trivial, a73160, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73162 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1829.g73162 ⟨a73161, a73158, trivial, trivial, a73155, trivial⟩

theorem a73163 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1829.g73163 ⟨a73162, a73151, trivial⟩

theorem a73164 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1829.g73164 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73165 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1829.g73165 ⟨a73164, trivial, trivial, trivial⟩

theorem a73166 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1829.g73166 ⟨a73165, trivial, trivial⟩

theorem a73167 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1829.g73167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73168 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1829.g73168 ⟨a73167, trivial, trivial, trivial, trivial, trivial⟩

theorem a73169 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1829.g73169 ⟨a73168, a73166, trivial⟩

theorem a73170 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1829.g73170 ⟨trivial, a73169, trivial⟩

theorem a73171 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1829.g73171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73172 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1829.g73172 ⟨a73171, trivial, trivial, trivial⟩

theorem a73173 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1829.g73173 ⟨trivial, trivial, trivial⟩

theorem a73174 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1829.g73174 ⟨trivial, a73173, trivial⟩

theorem a73175 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1829.g73175 ⟨trivial, a73174, trivial, trivial⟩

theorem a73176 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1829.g73176 ⟨trivial, a73175, trivial⟩

theorem a73177 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1829.g73177 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73178 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1829.g73178 ⟨a73177, a73176, trivial, trivial, trivial, trivial, a73172, trivial⟩

theorem a73179 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1829.g73179 ⟨a73178, a73170, a73163, trivial⟩

theorem a73180 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1829.g73180 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73181 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1829.g73181 ⟨a73180, trivial, trivial⟩

theorem a73182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1829.g73182 ⟨a73181, trivial⟩

theorem a73183 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1829.g73183 ⟨trivial, trivial, trivial, trivial⟩

theorem a73184 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1829.g73184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73185 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1829.g73185 ⟨a73184, a73183, trivial⟩

theorem a73186 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1829.g73186 ⟨trivial, a73185, trivial⟩

theorem a73187 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1829.g73187 ⟨trivial, trivial, trivial, trivial⟩

theorem a73188 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1829.g73188 ⟨trivial, a73187, trivial⟩

theorem a73189 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1829.g73189 ⟨trivial, a73188, trivial, trivial, trivial, trivial, trivial⟩

theorem a73190 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1829.g73190 ⟨a73189, a73186, trivial, trivial⟩

theorem a73191 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1829.g73191 ⟨a73190, a73182, trivial⟩

theorem a73192 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1829.g73192 ⟨trivial, trivial, trivial⟩

theorem a73193 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1829.g73193 ⟨trivial, trivial, trivial, trivial⟩

theorem a73194 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1829.g73194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73195 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1829.g73195 ⟨a73194, a73193, trivial⟩

theorem a73196 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1829.g73196 ⟨trivial, a73195, trivial⟩

theorem a73197 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1829.g73197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73198 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1829.g73198 ⟨a73197, a73196, trivial, trivial⟩

theorem a73199 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1829.g73199 ⟨trivial, a73198, trivial⟩

theorem a73200 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1830.g73200 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73201 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1830.g73201 ⟨trivial, a73200, trivial⟩

theorem a73202 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1830.g73202 ⟨trivial, a73201, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73203 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1830.g73203 ⟨a73202, a73199, trivial, trivial, a73192, trivial⟩

theorem a73204 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1830.g73204 ⟨a73203, a73191, trivial⟩

theorem a73205 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1830.g73205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73206 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1830.g73206 ⟨a73205, trivial, trivial, trivial, trivial⟩

theorem a73207 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1830.g73207 ⟨a73206, trivial, trivial⟩

theorem a73208 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1830.g73208 ⟨trivial, trivial, trivial, trivial⟩

theorem a73209 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1830.g73209 ⟨trivial, trivial, trivial⟩

theorem a73210 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1830.g73210 ⟨trivial, a73209, trivial⟩

theorem a73211 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1830.g73211 ⟨trivial, a73210, trivial, trivial⟩

theorem a73212 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1830.g73212 ⟨trivial, a73211, trivial⟩

theorem a73213 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1830.g73213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73214 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1830.g73214 ⟨a73213, a73212, trivial, trivial, a73208, trivial⟩

theorem a73215 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1830.g73215 ⟨a73214, a73207, trivial⟩

theorem a73216 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1830.g73216 ⟨trivial, a73215, trivial⟩

theorem a73217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1830.g73217 ⟨trivial, trivial, trivial⟩

theorem a73218 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1830.g73218 ⟨trivial, a73217, trivial⟩

theorem a73219 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1830.g73219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73220 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1830.g73220 ⟨a73219, a73218, trivial, trivial⟩

theorem a73221 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1830.g73221 ⟨trivial, trivial, trivial, trivial⟩

theorem a73222 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1830.g73222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73223 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1830.g73223 ⟨a73222, trivial, trivial, trivial⟩

theorem a73224 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1830.g73224 ⟨trivial, a73223, trivial⟩

theorem a73225 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1830.g73225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73226 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1830.g73226 ⟨a73225, a73224, a73221, trivial⟩

theorem a73227 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1830.g73227 ⟨trivial, a73226, trivial⟩

theorem a73228 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1830.g73228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73229 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1830.g73229 ⟨trivial, a73228, trivial⟩

theorem a73230 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1830.g73230 ⟨trivial, a73229, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73231 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1830.g73231 ⟨a73230, a73227, trivial, trivial, trivial, a73220, trivial⟩

theorem a73232 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1830.g73232 ⟨a73231, a73216, a73204, trivial⟩

theorem a73233 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1830.g73233 ⟨trivial, trivial, trivial, trivial⟩

theorem a73234 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1830.g73234 ⟨trivial, a73233, trivial⟩

theorem a73235 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1830.g73235 ⟨a73234, a73232, trivial⟩

theorem a73236 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1830.g73236 ⟨trivial, trivial, trivial, trivial⟩

theorem a73237 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1830.g73237 ⟨trivial, trivial, a73236, trivial⟩

theorem a73238 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1830.g73238 ⟨trivial, a73237, trivial⟩

theorem a73239 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1830.g73239 ⟨trivial, a73238, trivial⟩

theorem a73240 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1831.g73240 ⟨trivial, a73239, trivial⟩

theorem a73241 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1831.g73241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73242 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1831.g73242 ⟨a73241, a73240, trivial, trivial⟩

theorem a73243 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1831.g73243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73244 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1831.g73244 ⟨a73243, trivial, trivial, trivial⟩

theorem a73245 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1831.g73245 ⟨trivial, a73244, trivial⟩

theorem a73246 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1831.g73246 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73247 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1831.g73247 ⟨a73246, a73245, trivial, a73242, trivial⟩

theorem a73248 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1831.g73248 ⟨trivial, trivial, trivial, trivial⟩

theorem a73249 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1831.g73249 ⟨trivial, a73248, trivial⟩

theorem a73250 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1831.g73250 ⟨trivial, trivial, a73249, trivial⟩

theorem a73251 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1831.g73251 ⟨trivial, trivial, trivial, trivial⟩

theorem a73252 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1831.g73252 ⟨trivial, a73251, trivial⟩

theorem a73253 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1831.g73253 ⟨trivial, a73252, trivial⟩

theorem a73254 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1831.g73254 ⟨trivial, a73253, a73250, trivial⟩

theorem a73255 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1831.g73255 ⟨trivial, trivial, trivial⟩

theorem a73256 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1831.g73256 ⟨trivial, trivial, trivial⟩

theorem a73257 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1831.g73257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73258 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1831.g73258 ⟨a73257, a73256, trivial⟩

theorem a73259 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1831.g73259 ⟨trivial, a73258, trivial⟩

theorem a73260 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1831.g73260 ⟨trivial, trivial, trivial, trivial⟩

theorem a73261 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1831.g73261 ⟨trivial, a73260, trivial⟩

theorem a73262 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1831.g73262 ⟨trivial, a73261, trivial, trivial, trivial, trivial, trivial⟩

theorem a73263 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1831.g73263 ⟨a73262, a73259, a73255, trivial⟩

theorem a73264 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1831.g73264 ⟨trivial, trivial, trivial⟩

theorem a73265 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1831.g73265 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73266 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1831.g73266 ⟨a73265, a73264, trivial, trivial⟩

theorem a73267 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1831.g73267 ⟨trivial, a73266, trivial⟩

theorem a73268 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1831.g73268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73269 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1831.g73269 ⟨a73268, a73267, trivial, a73263, trivial⟩

theorem a73270 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1831.g73270 ⟨trivial, a73269, trivial⟩

theorem a73271 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1831.g73271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73272 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1831.g73272 ⟨trivial, trivial, trivial, trivial, a73271, trivial⟩

theorem a73273 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1831.g73273 ⟨trivial, trivial, trivial, trivial⟩

theorem a73274 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1831.g73274 ⟨trivial, trivial, trivial, trivial⟩

theorem a73275 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1831.g73275 ⟨trivial, a73274, trivial⟩

theorem a73276 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1831.g73276 ⟨trivial, a73275, a73273, trivial⟩

theorem a73277 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1831.g73277 ⟨trivial, trivial, trivial, trivial⟩

theorem a73278 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1831.g73278 ⟨trivial, a73277, trivial⟩

theorem a73279 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1831.g73279 ⟨trivial, a73278, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
