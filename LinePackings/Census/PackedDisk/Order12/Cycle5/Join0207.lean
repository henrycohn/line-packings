module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0828
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0829
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0830
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0831
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0053
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0107
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0135
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0147
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0164
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0177
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0186
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0193
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0202
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0203
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0204
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0206

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a33120 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0828.g33120 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33121 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0828.g33121 ⟨a33120, trivial⟩

theorem a33122 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 127 Block0828.g33122 ⟨a33121, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33123 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0828.g33123 ⟨a33122, a33119, a33103, a33099, trivial, a33092, trivial⟩

theorem a33124 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0828.g33124 ⟨trivial, a33123, trivial⟩

theorem a33125 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0828.g33125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33126 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 9, 8, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0828.g33126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33127 : GoodAt (mkPar 12 5) tab12 [5, 0, 9, 8, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0828.g33127 ⟨a33126, trivial⟩

theorem a33128 : GoodAt (mkPar 12 5) tab12 [0, 9, 8, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0828.g33128 ⟨a33127, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33129 : GoodAt (mkPar 12 5) tab12 [9, 8, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0828.g33129 ⟨a33128, trivial⟩

theorem a33130 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 510 Block0828.g33130 ⟨a33129, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a33125, trivial⟩

theorem a33131 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0828.g33131 ⟨a33130, a33124, a33081, a33079, trivial, trivial, trivial, trivial, a33078, trivial⟩

theorem a33132 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 0 Block0828.g33132 ⟨a33131, a33035, a32655, a32633, a32628, a32627, trivial⟩

theorem a33133 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0828.g33133 ⟨a33132, trivial⟩

theorem a33134 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0828.g33134 ⟨a33133, a32402, trivial, trivial, trivial, a30952, trivial⟩

theorem a33135 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0828.g33135 ⟨a33134, a29836, a28334, trivial, trivial, a26274, trivial⟩

theorem a33136 : GoodAt (mkPar 12 5) tab12 [3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0828.g33136 ⟨a33135, a23549, trivial, trivial, a21678, trivial⟩

theorem a33137 : GoodAt (mkPar 12 5) tab12 [1, 0] :=
  good_split _ _ 300 _ 4 0 Block0828.g33137 ⟨a33136, a17145, a17140, a17136, trivial⟩

theorem a33138 : GoodAt (mkPar 12 5) tab12 [0] :=
  good_split _ _ 300 _ 2 0 Block0828.g33138 ⟨a33137, a8489, trivial⟩

theorem a33139 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0828.g33139 ⟨trivial, trivial, trivial⟩

theorem a33140 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33140 ⟨trivial, a33139, trivial⟩

theorem a33141 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33141 ⟨trivial, a33140, trivial⟩

theorem a33142 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0828.g33142 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33143 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0828.g33143 ⟨a33142, trivial, trivial, trivial, a33141, trivial⟩

theorem a33144 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0828.g33144 ⟨a33143, trivial, trivial, trivial⟩

theorem a33145 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0828.g33145 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33146 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0828.g33146 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33147 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0828.g33147 ⟨a33146, a33145, trivial⟩

theorem a33148 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33148 ⟨trivial, a33147, trivial⟩

theorem a33149 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33149 ⟨trivial, a33148, trivial⟩

theorem a33150 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0828.g33150 ⟨trivial, trivial, trivial, trivial⟩

theorem a33151 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0828.g33151 ⟨trivial, trivial, trivial, trivial, a33150, trivial⟩

theorem a33152 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33152 ⟨trivial, a33151, trivial⟩

theorem a33153 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0828.g33153 ⟨trivial, trivial, trivial⟩

theorem a33154 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33154 ⟨trivial, a33153, trivial⟩

theorem a33155 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0828.g33155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33156 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0828.g33156 ⟨a33155, a33154, trivial, trivial, a33152, trivial⟩

theorem a33157 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0828.g33157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33158 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0828.g33158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a33157, trivial⟩

theorem a33159 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0828.g33159 ⟨a33158, trivial, a33156, trivial⟩

theorem a33160 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0829.g33160 ⟨trivial, trivial, trivial, trivial⟩

theorem a33161 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33161 ⟨trivial, a33160, trivial⟩

theorem a33162 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33162 ⟨trivial, a33161, trivial⟩

theorem a33163 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0829.g33163 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33164 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33164 ⟨trivial, a33163, trivial⟩

theorem a33165 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33165 ⟨trivial, a33164, trivial⟩

theorem a33166 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0829.g33166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33167 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0829.g33167 ⟨trivial, trivial, trivial, a33166, trivial⟩

theorem a33168 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0829.g33168 ⟨trivial, trivial, trivial, trivial⟩

theorem a33169 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33169 ⟨trivial, a33168, trivial⟩

theorem a33170 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0829.g33170 ⟨trivial, a33169, trivial, trivial, trivial, trivial, a33167, trivial⟩

theorem a33171 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0829.g33171 ⟨a33170, a33165, a33162, trivial, trivial, trivial, a33159, trivial⟩

theorem a33172 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0829.g33172 ⟨a33171, a33149, a33144, trivial, trivial⟩

theorem a33173 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0829.g33173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33174 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0829.g33174 ⟨a33173, trivial, trivial, trivial, trivial⟩

theorem a33175 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33175 ⟨trivial, a33174, trivial⟩

theorem a33176 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0829.g33176 ⟨a33175, a33172, trivial⟩

theorem a33177 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0829.g33177 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33178 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0829.g33178 ⟨a33177, trivial, trivial, trivial, trivial⟩

theorem a33179 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0829.g33179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33180 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0829.g33180 ⟨a33179, trivial, trivial, trivial, trivial⟩

theorem a33181 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33181 ⟨trivial, a33180, trivial⟩

theorem a33182 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0829.g33182 ⟨trivial, a33181, a33178, trivial⟩

theorem a33183 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0829.g33183 ⟨a33182, a33176, trivial⟩

theorem a33184 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0829.g33184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33185 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33185 ⟨trivial, a33184, trivial⟩

theorem a33186 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0829.g33186 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33187 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33187 ⟨trivial, a33186, trivial⟩

theorem a33188 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33188 ⟨trivial, a33187, trivial⟩

theorem a33189 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33189 ⟨trivial, a33188, trivial⟩

theorem a33190 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0829.g33190 ⟨trivial, trivial, trivial, trivial, trivial, a33189, trivial⟩

theorem a33191 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0829.g33191 ⟨a33190, a33185, trivial, trivial⟩

theorem a33192 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0829.g33192 ⟨trivial, trivial, trivial⟩

theorem a33193 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0829.g33193 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33194 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0829.g33194 ⟨trivial, trivial, trivial, trivial, a33193, trivial⟩

theorem a33195 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33195 ⟨trivial, a33194, trivial⟩

theorem a33196 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0829.g33196 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33197 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33197 ⟨trivial, a33196, trivial⟩

theorem a33198 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33198 ⟨trivial, a33197, trivial⟩

theorem a33199 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0829.g33199 ⟨trivial, a33198, trivial, trivial, a33195, trivial⟩

theorem a33200 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0830.g33200 ⟨trivial, trivial, a33199, trivial⟩

theorem a33201 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0830.g33201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33202 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0830.g33202 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33203 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33203 ⟨trivial, a33202, trivial⟩

theorem a33204 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0830.g33204 ⟨trivial, trivial, trivial, trivial, a33203, trivial⟩

theorem a33205 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0830.g33205 ⟨trivial, trivial, a33204, trivial⟩

theorem a33206 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33206 ⟨trivial, a33205, trivial⟩

theorem a33207 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0830.g33207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33208 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block0830.g33208 ⟨a33207, a33206, trivial, a33201, trivial, trivial, trivial, trivial, a33200, trivial⟩

theorem a33209 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 9 Block0830.g33209 ⟨a33208, trivial, a33192, a33191, trivial, trivial⟩

theorem a33210 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0830.g33210 ⟨trivial, trivial, trivial⟩

theorem a33211 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0830.g33211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33212 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0830.g33212 ⟨trivial, trivial, trivial⟩

theorem a33213 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0830.g33213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33214 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0830.g33214 ⟨a33213, trivial, trivial, trivial, a33212, trivial⟩

theorem a33215 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0830.g33215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33216 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0830.g33216 ⟨a33215, a33214, trivial⟩

theorem a33217 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33217 ⟨trivial, a33216, trivial⟩

theorem a33218 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0830.g33218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33219 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0830.g33219 ⟨trivial, trivial, a33218, trivial⟩

theorem a33220 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0830.g33220 ⟨trivial, trivial, trivial, trivial⟩

theorem a33221 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33221 ⟨trivial, a33220, trivial⟩

theorem a33222 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0830.g33222 ⟨trivial, a33221, trivial, trivial, trivial, trivial, trivial, a33219, trivial⟩

theorem a33223 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 5 Block0830.g33223 ⟨a33222, a33217, trivial, a33211, trivial, trivial⟩

theorem a33224 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33224 ⟨trivial, a33223, trivial⟩

theorem a33225 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0830.g33225 ⟨trivial, trivial, trivial, trivial⟩

theorem a33226 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0830.g33226 ⟨a33225, a33224, trivial⟩

theorem a33227 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0830.g33227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33228 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0830.g33228 ⟨a33227, trivial, trivial, trivial⟩

theorem a33229 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0830.g33229 ⟨trivial, trivial, trivial, trivial⟩

theorem a33230 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0830.g33230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33231 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33231 ⟨trivial, a33230, trivial⟩

theorem a33232 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0830.g33232 ⟨trivial, trivial, trivial, trivial, a33231, trivial⟩

theorem a33233 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0830.g33233 ⟨trivial, trivial, a33232, trivial⟩

theorem a33234 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0830.g33234 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33235 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33235 ⟨trivial, a33234, trivial⟩

theorem a33236 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33236 ⟨trivial, a33235, trivial⟩

theorem a33237 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0830.g33237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33238 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0830.g33238 ⟨a33237, a33236, trivial, trivial, trivial, trivial, trivial, a33233, trivial⟩

theorem a33239 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0830.g33239 ⟨a33238, a33229, a33228, trivial, trivial⟩

theorem a33240 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33240 ⟨trivial, a33239, trivial⟩

theorem a33241 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0831.g33241 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33242 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0831.g33242 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33243 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33243 ⟨trivial, a33242, trivial⟩

theorem a33244 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0831.g33244 ⟨trivial, trivial, trivial, trivial, a33243, trivial⟩

theorem a33245 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0831.g33245 ⟨trivial, trivial, a33244, trivial⟩

theorem a33246 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33246 ⟨trivial, a33245, trivial⟩

theorem a33247 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0831.g33247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33248 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 13 Block0831.g33248 ⟨a33247, a33246, trivial, trivial, a33241, trivial, trivial⟩

theorem a33249 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 6, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0831.g33249 ⟨trivial, trivial, trivial, trivial⟩

theorem a33250 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33250 ⟨trivial, a33249, trivial⟩

theorem a33251 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0831.g33251 ⟨trivial, a33250, trivial, trivial, trivial, trivial, trivial⟩

theorem a33252 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33252 ⟨trivial, a33251, trivial⟩

theorem a33253 : GoodAt (mkPar 12 5) tab12 [6, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33253 ⟨trivial, a33252, trivial⟩

theorem a33254 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0831.g33254 ⟨trivial, trivial, trivial⟩

theorem a33255 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33255 ⟨trivial, a33254, trivial⟩

theorem a33256 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0831.g33256 ⟨trivial, a33255, trivial, trivial, trivial, trivial⟩

theorem a33257 : GoodAt (mkPar 12 5) tab12 [7, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33257 ⟨trivial, a33256, trivial⟩

theorem a33258 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0831.g33258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33259 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 62 Block0831.g33259 ⟨a33258, a33257, a33253, trivial, trivial, trivial, trivial, trivial, a33248, trivial⟩

theorem a33260 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0831.g33260 ⟨a33259, a33240, a33226, a33210, trivial, trivial, trivial, a33209, trivial⟩

theorem a33261 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0831.g33261 ⟨a33260, a33183, trivial, trivial⟩

theorem a33262 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0831.g33262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33263 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0831.g33263 ⟨a33262, trivial, trivial, trivial, trivial⟩

theorem a33264 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33264 ⟨trivial, a33263, trivial⟩

theorem a33265 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33265 ⟨trivial, a33264, trivial⟩

theorem a33266 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0831.g33266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33267 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0831.g33267 ⟨a33266, a33265, trivial, trivial⟩

theorem a33268 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33268 ⟨trivial, a33267, trivial⟩

theorem a33269 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0831.g33269 ⟨a33268, a33261, trivial⟩

theorem a33270 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0831.g33270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33271 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0831.g33271 ⟨a33270, trivial, trivial, trivial, trivial⟩

theorem a33272 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0831.g33272 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33273 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0831.g33273 ⟨a33272, trivial, trivial, trivial, trivial⟩

theorem a33274 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33274 ⟨trivial, a33273, trivial⟩

theorem a33275 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0831.g33275 ⟨trivial, a33274, trivial, a33271, trivial⟩

theorem a33276 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0831.g33276 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33277 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33277 ⟨trivial, a33276, trivial⟩

theorem a33278 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0831.g33278 ⟨trivial, a33277, a33275, trivial⟩

theorem a33279 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0831.g33279 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
