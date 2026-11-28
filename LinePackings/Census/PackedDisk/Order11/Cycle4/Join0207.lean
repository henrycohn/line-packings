module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0828
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0829
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0830
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0831
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0206

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a33120 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0828.g33120 ⟨trivial, trivial, a33119, trivial⟩

theorem a33121 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0828.g33121 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33122 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 4 Block0828.g33122 ⟨a33121, trivial, a33120, a33118, trivial⟩

theorem a33123 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0828.g33123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33124 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0828.g33124 ⟨trivial, trivial, trivial, trivial, a33123, trivial⟩

theorem a33125 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0828.g33125 ⟨a33124, a33122, trivial⟩

theorem a33126 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33126 ⟨trivial, a33125, trivial⟩

theorem a33127 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0828.g33127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33128 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33128 ⟨trivial, a33127, trivial⟩

theorem a33129 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0828.g33129 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33130 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0828.g33130 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33131 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0828.g33131 ⟨trivial, trivial, a33130, trivial⟩

theorem a33132 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33132 ⟨trivial, a33131, trivial⟩

theorem a33133 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0828.g33133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33134 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 54 Block0828.g33134 ⟨a33133, a33132, trivial, trivial, a33129, trivial, trivial, a33128, trivial⟩

theorem a33135 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0828.g33135 ⟨a33134, a33126, a33117, trivial, trivial⟩

theorem a33136 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33136 ⟨trivial, a33135, trivial⟩

theorem a33137 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0828.g33137 ⟨trivial, trivial, trivial, trivial⟩

theorem a33138 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0828.g33138 ⟨trivial, trivial, a33137, trivial, trivial⟩

theorem a33139 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33139 ⟨trivial, a33138, trivial⟩

theorem a33140 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33140 ⟨trivial, a33139, trivial⟩

theorem a33141 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0828.g33141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33142 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0828.g33142 ⟨a33141, a33140, trivial, trivial, trivial⟩

theorem a33143 : GoodAt (mkPar 11 4) tab11 [2, 1, 4, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0828.g33143 ⟨trivial, trivial, trivial⟩

theorem a33144 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0828.g33144 ⟨trivial, a33143, trivial, trivial, trivial⟩

theorem a33145 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0828.g33145 ⟨trivial, trivial, trivial, a33144, trivial, trivial⟩

theorem a33146 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0828.g33146 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33147 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0828.g33147 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33148 : GoodAt (mkPar 11 4) tab11 [2, 5, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33148 ⟨trivial, a33147, trivial⟩

theorem a33149 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0828.g33149 ⟨trivial, a33148, trivial, a33146, trivial⟩

theorem a33150 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 7, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0828.g33150 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33151 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 7, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0828.g33151 ⟨trivial, trivial, a33150, trivial, trivial⟩

theorem a33152 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 7, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0828.g33152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33153 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 7, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0828.g33153 ⟨a33152, a33151, trivial⟩

theorem a33154 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33154 ⟨trivial, a33153, trivial⟩

theorem a33155 : GoodAt (mkPar 11 4) tab11 [4, 0, 7, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0828.g33155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33156 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0828.g33156 ⟨a33155, a33154, trivial, trivial, trivial, trivial⟩

theorem a33157 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0828.g33157 ⟨trivial, a33156, trivial⟩

theorem a33158 : GoodAt (mkPar 11 4) tab11 [8, 5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0828.g33158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33159 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 9 78 Block0828.g33159 ⟨a33158, a33157, trivial, a33149, a33145, trivial, trivial, trivial, a33142, trivial⟩

theorem a33160 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0829.g33160 ⟨a33159, a33136, a33116, a33104, trivial, a33095, trivial⟩

theorem a33161 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0829.g33161 ⟨a33160, a33083, trivial⟩

theorem a33162 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0829.g33162 ⟨trivial, trivial, trivial⟩

theorem a33163 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0829.g33163 ⟨trivial, a33162, trivial, trivial, trivial⟩

theorem a33164 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0829.g33164 ⟨a33163, trivial, trivial⟩

theorem a33165 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33165 ⟨trivial, a33164, trivial⟩

theorem a33166 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0829.g33166 ⟨trivial, trivial, a33165, trivial⟩

theorem a33167 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0829.g33167 ⟨trivial, trivial, trivial, trivial⟩

theorem a33168 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33168 ⟨trivial, a33167, trivial⟩

theorem a33169 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0829.g33169 ⟨trivial, a33168, trivial, trivial, trivial⟩

theorem a33170 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0829.g33170 ⟨a33169, trivial, trivial⟩

theorem a33171 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33171 ⟨trivial, a33170, trivial⟩

theorem a33172 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33172 ⟨trivial, a33171, trivial⟩

theorem a33173 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0829.g33173 ⟨trivial, a33172, a33166, trivial⟩

theorem a33174 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0829.g33174 ⟨trivial, trivial, trivial⟩

theorem a33175 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0829.g33175 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33176 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0829.g33176 ⟨a33175, a33174, trivial⟩

theorem a33177 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33177 ⟨trivial, a33176, trivial⟩

theorem a33178 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0829.g33178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33179 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0829.g33179 ⟨a33178, a33177, trivial, trivial, trivial, trivial⟩

theorem a33180 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0829.g33180 ⟨a33179, trivial, trivial⟩

theorem a33181 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0829.g33181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33182 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0829.g33182 ⟨a33181, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33183 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0829.g33183 ⟨a33182, trivial, trivial⟩

theorem a33184 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33184 ⟨trivial, a33183, trivial⟩

theorem a33185 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0829.g33185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33186 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0829.g33186 ⟨a33185, trivial, trivial⟩

theorem a33187 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0829.g33187 ⟨trivial, trivial, trivial, trivial⟩

theorem a33188 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33188 ⟨trivial, a33187, trivial⟩

theorem a33189 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0829.g33189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33190 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0829.g33190 ⟨a33189, a33188, trivial, trivial, a33186, trivial⟩

theorem a33191 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0829.g33191 ⟨a33190, a33184, a33180, trivial⟩

theorem a33192 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0829.g33192 ⟨trivial, trivial, trivial, trivial⟩

theorem a33193 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33193 ⟨trivial, a33192, trivial⟩

theorem a33194 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0829.g33194 ⟨a33193, trivial⟩

theorem a33195 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0829.g33195 ⟨trivial, trivial, trivial, trivial⟩

theorem a33196 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0829.g33196 ⟨trivial, trivial, trivial, trivial⟩

theorem a33197 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0829.g33197 ⟨trivial, a33196, trivial⟩

theorem a33198 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0829.g33198 ⟨trivial, a33197, a33195, trivial⟩

theorem a33199 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0829.g33199 ⟨a33198, a33194, a33191, trivial⟩

theorem a33200 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0830.g33200 ⟨trivial, trivial, trivial, trivial⟩

theorem a33201 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0830.g33201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33202 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0830.g33202 ⟨a33201, a33200, trivial⟩

theorem a33203 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0830.g33203 ⟨trivial, trivial, a33202, trivial⟩

theorem a33204 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0830.g33204 ⟨trivial, trivial, trivial, trivial⟩

theorem a33205 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0830.g33205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33206 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0830.g33206 ⟨a33205, trivial, trivial, trivial, trivial⟩

theorem a33207 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0830.g33207 ⟨a33206, a33204, trivial⟩

theorem a33208 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33208 ⟨trivial, a33207, trivial⟩

theorem a33209 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0830.g33209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33210 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0830.g33210 ⟨a33209, a33208, a33203, trivial⟩

theorem a33211 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0830.g33211 ⟨trivial, trivial, trivial⟩

theorem a33212 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0830.g33212 ⟨trivial, a33211, trivial, trivial, trivial⟩

theorem a33213 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0830.g33213 ⟨trivial, trivial, trivial, a33212, trivial⟩

theorem a33214 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0830.g33214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33215 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0830.g33215 ⟨a33214, trivial, trivial, trivial⟩

theorem a33216 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0830.g33216 ⟨trivial, trivial, a33215, trivial⟩

theorem a33217 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0830.g33217 ⟨trivial, trivial, trivial, trivial⟩

theorem a33218 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33218 ⟨trivial, a33217, trivial⟩

theorem a33219 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0830.g33219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33220 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0830.g33220 ⟨a33219, a33218, trivial, trivial⟩

theorem a33221 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33221 ⟨trivial, a33220, trivial⟩

theorem a33222 : GoodAt (mkPar 11 4) tab11 [3, 2, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0830.g33222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33223 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0830.g33223 ⟨a33222, a33221, a33216, trivial, trivial⟩

theorem a33224 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0830.g33224 ⟨trivial, trivial, trivial, trivial⟩

theorem a33225 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33225 ⟨trivial, a33224, trivial⟩

theorem a33226 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0830.g33226 ⟨trivial, trivial, a33225, trivial⟩

theorem a33227 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0830.g33227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33228 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0830.g33228 ⟨a33227, trivial, trivial, trivial, trivial, trivial⟩

theorem a33229 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0830.g33229 ⟨trivial, trivial, a33228, trivial⟩

theorem a33230 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0830.g33230 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33231 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0830.g33231 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33232 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0830.g33232 ⟨a33231, trivial, a33230, trivial⟩

theorem a33233 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0830.g33233 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33234 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0830.g33234 ⟨trivial, a33233, trivial⟩

theorem a33235 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0830.g33235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33236 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0830.g33236 ⟨a33235, a33234, trivial, trivial, trivial, trivial⟩

theorem a33237 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0830.g33237 ⟨a33236, a33232, a33229, trivial⟩

theorem a33238 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0830.g33238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33239 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0830.g33239 ⟨trivial, trivial, a33238, trivial⟩

theorem a33240 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0831.g33240 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33241 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0831.g33241 ⟨trivial, a33240, a33239, trivial⟩

theorem a33242 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0831.g33242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33243 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33243 ⟨trivial, a33242, trivial⟩

theorem a33244 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0831.g33244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33245 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0831.g33245 ⟨a33244, a33243, trivial, trivial, trivial, a33241, trivial⟩

theorem a33246 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0831.g33246 ⟨a33245, a33237, trivial⟩

theorem a33247 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33247 ⟨trivial, a33246, trivial⟩

theorem a33248 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0831.g33248 ⟨trivial, trivial, trivial, trivial⟩

theorem a33249 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0831.g33249 ⟨trivial, trivial, a33248, trivial⟩

theorem a33250 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0831.g33250 ⟨trivial, trivial, trivial, trivial⟩

theorem a33251 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33251 ⟨trivial, a33250, trivial⟩

theorem a33252 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0831.g33252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33253 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0831.g33253 ⟨a33252, a33251, a33249, trivial⟩

theorem a33254 : GoodAt (mkPar 11 4) tab11 [2, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0831.g33254 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33255 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0831.g33255 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33256 : GoodAt (mkPar 11 4) tab11 [1, 3, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0831.g33256 ⟨trivial, trivial, a33255, trivial⟩

theorem a33257 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0831.g33257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33258 : GoodAt (mkPar 11 4) tab11 [2, 3, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33258 ⟨trivial, a33257, trivial⟩

theorem a33259 : GoodAt (mkPar 11 4) tab11 [3, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0831.g33259 ⟨trivial, a33258, a33256, trivial, trivial⟩

theorem a33260 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0831.g33260 ⟨trivial, trivial, trivial, trivial⟩

theorem a33261 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0831.g33261 ⟨trivial, trivial, trivial, trivial⟩

theorem a33262 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0831.g33262 ⟨trivial, trivial, trivial, trivial⟩

theorem a33263 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33263 ⟨trivial, a33262, trivial⟩

theorem a33264 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0831.g33264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33265 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0831.g33265 ⟨a33264, a33263, a33261, trivial⟩

theorem a33266 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33266 ⟨trivial, a33265, trivial⟩

theorem a33267 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0831.g33267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33268 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0831.g33268 ⟨a33267, a33266, a33260, a33259, a33254, trivial, a33253, trivial⟩

theorem a33269 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 1 Block0831.g33269 ⟨a33268, a33247, a33226, a33223, a33213, trivial, trivial⟩

theorem a33270 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0831.g33270 ⟨a33269, a33210, trivial, trivial⟩

theorem a33271 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0831.g33271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33272 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0831.g33272 ⟨a33271, trivial, trivial, trivial⟩

theorem a33273 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0831.g33273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33274 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0831.g33274 ⟨a33273, trivial, trivial, trivial, trivial⟩

theorem a33275 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0831.g33275 ⟨a33274, a33272, trivial⟩

theorem a33276 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33276 ⟨trivial, a33275, trivial⟩

theorem a33277 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0831.g33277 ⟨trivial, a33276, trivial⟩

theorem a33278 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0831.g33278 ⟨trivial, trivial, trivial, trivial⟩

theorem a33279 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0831.g33279 ⟨a33278, a33277, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
