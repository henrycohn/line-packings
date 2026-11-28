module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1628
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1629
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1630
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1631
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0406

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a65120 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1628.g65120 ⟨a65119, a65115, trivial, a65110, trivial, trivial, trivial, a65108, trivial⟩

theorem a65121 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1628.g65121 ⟨a65120, a65101, trivial, trivial, trivial, a65095, trivial⟩

theorem a65122 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1628.g65122 ⟨a65121, a65089, a65081, trivial⟩

theorem a65123 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1628.g65123 ⟨trivial, trivial, trivial, trivial⟩

theorem a65124 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1628.g65124 ⟨trivial, a65123, trivial⟩

theorem a65125 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1628.g65125 ⟨a65124, trivial⟩

theorem a65126 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1628.g65126 ⟨trivial, a65125, trivial⟩

theorem a65127 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1628.g65127 ⟨a65126, trivial⟩

theorem a65128 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1628.g65128 ⟨a65127, trivial⟩

theorem a65129 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1628.g65129 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65130 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1628.g65130 ⟨a65129, trivial, trivial⟩

theorem a65131 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1628.g65131 ⟨trivial, a65130, trivial⟩

theorem a65132 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1628.g65132 ⟨trivial, trivial, trivial, trivial⟩

theorem a65133 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1628.g65133 ⟨trivial, trivial, trivial⟩

theorem a65134 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1628.g65134 ⟨trivial, a65133, trivial⟩

theorem a65135 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1628.g65135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65136 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1628.g65136 ⟨a65135, a65134, trivial, trivial, a65132, trivial⟩

theorem a65137 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1628.g65137 ⟨a65136, a65131, trivial⟩

theorem a65138 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1628.g65138 ⟨trivial, a65137, trivial⟩

theorem a65139 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1628.g65139 ⟨trivial, trivial, trivial⟩

theorem a65140 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1628.g65140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65141 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1628.g65141 ⟨a65140, trivial, trivial, trivial⟩

theorem a65142 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1628.g65142 ⟨trivial, a65141, trivial⟩

theorem a65143 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1628.g65143 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65144 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1628.g65144 ⟨a65143, trivial⟩

theorem a65145 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1628.g65145 ⟨trivial, a65144, trivial, trivial, trivial, trivial⟩

theorem a65146 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1628.g65146 ⟨a65145, a65142, trivial, trivial, a65139, trivial⟩

theorem a65147 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1628.g65147 ⟨a65146, a65138, trivial, trivial⟩

theorem a65148 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1628.g65148 ⟨a65147, a65128, trivial⟩

theorem a65149 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1628.g65149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65150 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1628.g65150 ⟨trivial, a65149, trivial⟩

theorem a65151 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1628.g65151 ⟨trivial, a65150, trivial, trivial, trivial, trivial⟩

theorem a65152 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1628.g65152 ⟨a65151, trivial, trivial, trivial, trivial⟩

theorem a65153 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1628.g65153 ⟨a65152, a65148, trivial⟩

theorem a65154 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1628.g65154 ⟨trivial, trivial, trivial⟩

theorem a65155 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1628.g65155 ⟨trivial, a65154, trivial⟩

theorem a65156 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1628.g65156 ⟨trivial, trivial, trivial⟩

theorem a65157 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1628.g65157 ⟨trivial, a65156, trivial⟩

theorem a65158 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1628.g65158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65159 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1628.g65159 ⟨a65158, a65157, trivial, trivial, trivial, a65155, trivial⟩

theorem a65160 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1629.g65160 ⟨a65159, trivial, trivial⟩

theorem a65161 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1629.g65161 ⟨trivial, trivial, trivial, trivial⟩

theorem a65162 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1629.g65162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65163 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block1629.g65163 ⟨a65162, trivial, trivial, trivial, trivial, a65161, trivial⟩

theorem a65164 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1629.g65164 ⟨a65163, trivial, a65160, trivial⟩

theorem a65165 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1629.g65165 ⟨trivial, trivial, trivial⟩

theorem a65166 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1629.g65166 ⟨trivial, a65165, trivial⟩

theorem a65167 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1629.g65167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65168 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1629.g65168 ⟨a65167, trivial, trivial, trivial, trivial, trivial⟩

theorem a65169 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1629.g65169 ⟨a65168, a65166, trivial⟩

theorem a65170 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1629.g65170 ⟨trivial, a65169, trivial⟩

theorem a65171 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1629.g65171 ⟨trivial, trivial, trivial⟩

theorem a65172 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1629.g65172 ⟨trivial, trivial, trivial, trivial⟩

theorem a65173 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1629.g65173 ⟨trivial, a65172, trivial⟩

theorem a65174 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1629.g65174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65175 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1629.g65175 ⟨a65174, a65173, trivial, trivial, trivial, a65171, trivial⟩

theorem a65176 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1629.g65176 ⟨a65175, a65170, trivial, trivial⟩

theorem a65177 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1629.g65177 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65178 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1629.g65178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65179 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1629.g65179 ⟨trivial, a65178, trivial⟩

theorem a65180 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1629.g65180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65181 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1629.g65181 ⟨a65180, a65179, trivial, trivial, a65177, trivial⟩

theorem a65182 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1629.g65182 ⟨a65181, a65176, trivial⟩

theorem a65183 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1629.g65183 ⟨trivial, trivial, trivial⟩

theorem a65184 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1629.g65184 ⟨a65183, a65182, trivial⟩

theorem a65185 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1629.g65185 ⟨trivial, trivial, trivial⟩

theorem a65186 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1629.g65186 ⟨trivial, a65185, trivial⟩

theorem a65187 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1629.g65187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65188 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1629.g65188 ⟨a65187, a65186, trivial, trivial⟩

theorem a65189 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1629.g65189 ⟨trivial, trivial, trivial, a65188, trivial⟩

theorem a65190 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1629.g65190 ⟨trivial, trivial, trivial⟩

theorem a65191 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1629.g65191 ⟨trivial, a65190, trivial⟩

theorem a65192 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1629.g65192 ⟨trivial, a65191, trivial, trivial, trivial⟩

theorem a65193 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1629.g65193 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65194 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1629.g65194 ⟨trivial, a65193, trivial⟩

theorem a65195 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1629.g65195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65196 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1629.g65196 ⟨a65195, a65194, a65192, trivial⟩

theorem a65197 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1629.g65197 ⟨trivial, a65196, trivial⟩

theorem a65198 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1629.g65198 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65199 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1629.g65199 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65200 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1630.g65200 ⟨trivial, a65199, trivial⟩

theorem a65201 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1630.g65201 ⟨trivial, a65200, trivial, trivial, trivial, trivial, trivial, a65198, trivial⟩

theorem a65202 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1630.g65202 ⟨a65201, a65197, trivial, trivial, trivial, trivial, a65189, trivial⟩

theorem a65203 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1630.g65203 ⟨a65202, a65184, trivial, trivial, a65164, trivial⟩

theorem a65204 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1630.g65204 ⟨a65203, a65153, trivial⟩

theorem a65205 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1630.g65205 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65206 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1630.g65206 ⟨a65205, trivial, trivial⟩

theorem a65207 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1630.g65207 ⟨trivial, a65206, trivial⟩

theorem a65208 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1630.g65208 ⟨a65207, a65204, trivial⟩

theorem a65209 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1630.g65209 ⟨trivial, trivial, trivial⟩

theorem a65210 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1630.g65210 ⟨trivial, a65209, trivial⟩

theorem a65211 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1630.g65211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65212 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1630.g65212 ⟨a65211, a65210, trivial, trivial⟩

theorem a65213 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1630.g65213 ⟨a65212, trivial, trivial⟩

theorem a65214 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1630.g65214 ⟨trivial, trivial, trivial⟩

theorem a65215 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1630.g65215 ⟨trivial, a65214, trivial⟩

theorem a65216 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1630.g65216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65217 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1630.g65217 ⟨a65216, a65215, a65213, trivial⟩

theorem a65218 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1630.g65218 ⟨trivial, trivial, trivial, trivial⟩

theorem a65219 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1630.g65219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65220 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1630.g65220 ⟨a65219, trivial, trivial, trivial, trivial, trivial⟩

theorem a65221 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1630.g65221 ⟨a65220, trivial, trivial⟩

theorem a65222 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1630.g65222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65223 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1630.g65223 ⟨a65222, trivial, a65221, trivial⟩

theorem a65224 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1630.g65224 ⟨trivial, a65223, trivial⟩

theorem a65225 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1630.g65225 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65226 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1630.g65226 ⟨trivial, trivial, trivial⟩

theorem a65227 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1630.g65227 ⟨trivial, a65226, trivial⟩

theorem a65228 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1630.g65228 ⟨trivial, a65227, trivial, trivial⟩

theorem a65229 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1630.g65229 ⟨trivial, trivial, trivial, a65228, trivial⟩

theorem a65230 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1630.g65230 ⟨trivial, a65229, trivial⟩

theorem a65231 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1630.g65231 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65232 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1630.g65232 ⟨a65231, a65230, trivial, trivial, trivial, trivial, a65225, trivial⟩

theorem a65233 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1630.g65233 ⟨a65232, a65224, a65218, a65217, trivial⟩

theorem a65234 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1630.g65234 ⟨trivial, trivial, trivial⟩

theorem a65235 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1630.g65235 ⟨trivial, a65234, trivial⟩

theorem a65236 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1630.g65236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65237 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1630.g65237 ⟨a65236, a65235, trivial, trivial, trivial⟩

theorem a65238 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1630.g65238 ⟨a65237, trivial, trivial⟩

theorem a65239 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1630.g65239 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65240 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1631.g65240 ⟨a65239, a65238, trivial⟩

theorem a65241 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1631.g65241 ⟨trivial, trivial, trivial⟩

theorem a65242 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1631.g65242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65243 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block1631.g65243 ⟨a65242, trivial, trivial, trivial, trivial, a65241, trivial⟩

theorem a65244 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1631.g65244 ⟨a65243, trivial, trivial⟩

theorem a65245 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1631.g65245 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65246 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1631.g65246 ⟨a65245, a65244, trivial⟩

theorem a65247 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1631.g65247 ⟨trivial, a65246, trivial⟩

theorem a65248 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1631.g65248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65249 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1631.g65249 ⟨a65248, trivial, trivial⟩

theorem a65250 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1631.g65250 ⟨trivial, trivial, a65249, trivial⟩

theorem a65251 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1631.g65251 ⟨trivial, trivial, trivial, trivial⟩

theorem a65252 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1631.g65252 ⟨trivial, trivial, trivial⟩

theorem a65253 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1631.g65253 ⟨trivial, a65252, trivial⟩

theorem a65254 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1631.g65254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65255 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1631.g65255 ⟨a65254, a65253, trivial, trivial⟩

theorem a65256 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1631.g65256 ⟨trivial, trivial, a65255, trivial⟩

theorem a65257 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1631.g65257 ⟨trivial, a65256, trivial⟩

theorem a65258 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1631.g65258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65259 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1631.g65259 ⟨a65258, a65257, a65251, trivial, trivial, a65250, trivial⟩

theorem a65260 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1631.g65260 ⟨a65259, a65247, a65240, trivial⟩

theorem a65261 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1631.g65261 ⟨trivial, trivial, trivial, trivial⟩

theorem a65262 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1631.g65262 ⟨trivial, a65261, trivial⟩

theorem a65263 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1631.g65263 ⟨a65262, a65260, trivial⟩

theorem a65264 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1631.g65264 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65265 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1631.g65265 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65266 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1631.g65266 ⟨trivial, a65265, trivial⟩

theorem a65267 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1631.g65267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65268 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1631.g65268 ⟨a65267, a65266, trivial, trivial, a65264, trivial⟩

theorem a65269 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1631.g65269 ⟨trivial, trivial, trivial, trivial⟩

theorem a65270 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1631.g65270 ⟨trivial, trivial, trivial, trivial⟩

theorem a65271 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1631.g65271 ⟨trivial, a65270, trivial⟩

theorem a65272 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1631.g65272 ⟨trivial, a65271, a65269, trivial⟩

theorem a65273 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1631.g65273 ⟨trivial, trivial, trivial, trivial⟩

theorem a65274 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1631.g65274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65275 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1631.g65275 ⟨a65274, a65273, trivial, trivial⟩

theorem a65276 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1631.g65276 ⟨trivial, trivial, a65275, trivial⟩

theorem a65277 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1631.g65277 ⟨trivial, a65276, trivial⟩

theorem a65278 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1631.g65278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65279 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1631.g65279 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
