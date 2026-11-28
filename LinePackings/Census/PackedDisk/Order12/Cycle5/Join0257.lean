module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1028
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1029
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1030
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1031
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0256

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a41120 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1028.g41120 ⟨trivial, a41119, trivial⟩

theorem a41121 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1028.g41121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41122 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1028.g41122 ⟨a41121, trivial, trivial⟩

theorem a41123 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1028.g41123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41124 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1028.g41124 ⟨a41123, trivial, trivial⟩

theorem a41125 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1028.g41125 ⟨trivial, a41124, trivial⟩

theorem a41126 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1028.g41126 ⟨trivial, a41125, a41122, trivial⟩

theorem a41127 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1028.g41127 ⟨trivial, trivial, trivial⟩

theorem a41128 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1028.g41128 ⟨trivial, trivial, trivial⟩

theorem a41129 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1028.g41129 ⟨trivial, a41128, trivial⟩

theorem a41130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1028.g41130 ⟨trivial, a41129, trivial⟩

theorem a41131 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1028.g41131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41132 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1028.g41132 ⟨a41131, a41130, trivial, trivial⟩

theorem a41133 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1028.g41133 ⟨trivial, trivial, trivial⟩

theorem a41134 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1028.g41134 ⟨trivial, a41133, trivial⟩

theorem a41135 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1028.g41135 ⟨trivial, a41134, trivial⟩

theorem a41136 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1028.g41136 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41137 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1028.g41137 ⟨a41136, a41135, trivial, trivial⟩

theorem a41138 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1028.g41138 ⟨trivial, a41137, trivial⟩

theorem a41139 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1028.g41139 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41140 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1028.g41140 ⟨a41139, a41138, trivial, a41132, trivial⟩

theorem a41141 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1028.g41141 ⟨trivial, a41140, trivial⟩

theorem a41142 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1028.g41142 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41143 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1028.g41143 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41144 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1028.g41144 ⟨trivial, a41143, trivial⟩

theorem a41145 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1028.g41145 ⟨trivial, a41144, trivial, trivial, trivial, trivial⟩

theorem a41146 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1028.g41146 ⟨trivial, a41145, trivial⟩

theorem a41147 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1028.g41147 ⟨trivial, a41146, trivial, trivial, trivial, trivial, a41142, trivial⟩

theorem a41148 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1028.g41148 ⟨a41147, a41141, a41127, trivial, trivial, a41126, trivial⟩

theorem a41149 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1028.g41149 ⟨a41148, a41120, trivial, trivial, a41086, trivial⟩

theorem a41150 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1028.g41150 ⟨a41149, trivial, trivial⟩

theorem a41151 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1028.g41151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41152 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1028.g41152 ⟨a41151, trivial, trivial, trivial, trivial, trivial⟩

theorem a41153 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1028.g41153 ⟨a41152, trivial, trivial⟩

theorem a41154 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1028.g41154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41155 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1028.g41155 ⟨a41154, trivial, trivial, trivial⟩

theorem a41156 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1028.g41156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41157 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block1028.g41157 ⟨a41156, trivial, trivial, trivial, trivial, a41155, trivial⟩

theorem a41158 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1028.g41158 ⟨a41157, a41153, trivial⟩

theorem a41159 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1028.g41159 ⟨trivial, a41158, trivial⟩

theorem a41160 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1029.g41160 ⟨trivial, trivial, trivial, trivial⟩

theorem a41161 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1029.g41161 ⟨trivial, trivial, trivial, trivial⟩

theorem a41162 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1029.g41162 ⟨trivial, trivial, trivial, trivial⟩

theorem a41163 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1029.g41163 ⟨trivial, a41162, trivial⟩

theorem a41164 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1029.g41164 ⟨trivial, trivial, trivial⟩

theorem a41165 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1029.g41165 ⟨trivial, a41164, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41166 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1029.g41166 ⟨a41165, a41163, trivial, a41161, trivial, trivial, a41160, trivial⟩

theorem a41167 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1029.g41167 ⟨a41166, a41159, trivial, trivial⟩

theorem a41168 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1029.g41168 ⟨trivial, trivial, trivial⟩

theorem a41169 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1029.g41169 ⟨trivial, trivial, trivial⟩

theorem a41170 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1029.g41170 ⟨trivial, a41169, trivial⟩

theorem a41171 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1029.g41171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41172 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1029.g41172 ⟨a41171, a41170, trivial, trivial, trivial, a41168, trivial⟩

theorem a41173 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1029.g41173 ⟨a41172, trivial, trivial⟩

theorem a41174 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1029.g41174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41175 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1029.g41175 ⟨a41174, trivial, trivial, trivial⟩

theorem a41176 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1029.g41176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41177 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block1029.g41177 ⟨a41176, trivial, trivial, trivial, trivial, a41175, trivial⟩

theorem a41178 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1029.g41178 ⟨a41177, trivial, a41173, trivial⟩

theorem a41179 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1029.g41179 ⟨trivial, a41178, trivial⟩

theorem a41180 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1029.g41180 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41181 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1029.g41181 ⟨trivial, trivial, trivial, trivial⟩

theorem a41182 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1029.g41182 ⟨trivial, trivial, trivial, a41181, trivial⟩

theorem a41183 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1029.g41183 ⟨trivial, a41182, trivial⟩

theorem a41184 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1029.g41184 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41185 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1029.g41185 ⟨trivial, a41184, trivial⟩

theorem a41186 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1029.g41186 ⟨trivial, a41185, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41187 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1029.g41187 ⟨a41186, a41183, trivial, trivial, trivial, a41180, trivial⟩

theorem a41188 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1029.g41188 ⟨a41187, a41179, trivial, trivial⟩

theorem a41189 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1029.g41189 ⟨trivial, a41188, trivial⟩

theorem a41190 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1029.g41190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41191 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1029.g41191 ⟨a41190, trivial, trivial⟩

theorem a41192 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1029.g41192 ⟨trivial, trivial, a41191, trivial⟩

theorem a41193 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1029.g41193 ⟨trivial, a41192, trivial⟩

theorem a41194 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1029.g41194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41195 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1029.g41195 ⟨a41194, a41193, trivial, trivial, trivial⟩

theorem a41196 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1029.g41196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41197 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1029.g41197 ⟨a41196, trivial, trivial⟩

theorem a41198 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1029.g41198 ⟨trivial, trivial, trivial, a41197, trivial⟩

theorem a41199 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1029.g41199 ⟨trivial, a41198, trivial⟩

theorem a41200 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1030.g41200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41201 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1030.g41201 ⟨a41200, a41199, trivial, trivial, trivial⟩

theorem a41202 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1030.g41202 ⟨trivial, a41201, trivial⟩

theorem a41203 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1030.g41203 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41204 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1030.g41204 ⟨trivial, a41203, trivial⟩

theorem a41205 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1030.g41205 ⟨trivial, a41204, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41206 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1030.g41206 ⟨a41205, a41202, trivial, trivial, trivial, trivial, a41195, trivial⟩

theorem a41207 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1030.g41207 ⟨a41206, a41189, trivial, trivial, a41167, trivial⟩

theorem a41208 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1030.g41208 ⟨a41207, a41150, trivial⟩

theorem a41209 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1030.g41209 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41210 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1030.g41210 ⟨a41209, trivial, trivial⟩

theorem a41211 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1030.g41211 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41212 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1030.g41212 ⟨a41211, a41210, trivial⟩

theorem a41213 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1030.g41213 ⟨trivial, a41212, trivial⟩

theorem a41214 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1030.g41214 ⟨a41213, a41208, trivial⟩

theorem a41215 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1030.g41215 ⟨trivial, trivial, trivial, trivial⟩

theorem a41216 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1030.g41216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1030.g41217 ⟨a41216, a41215, trivial⟩

theorem a41218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1030.g41218 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41219 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1030.g41219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41220 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1030.g41220 ⟨a41219, a41218, trivial⟩

theorem a41221 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1030.g41221 ⟨trivial, a41220, trivial⟩

theorem a41222 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1030.g41222 ⟨trivial, a41221, trivial⟩

theorem a41223 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1030.g41223 ⟨trivial, trivial, trivial, trivial⟩

theorem a41224 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1030.g41224 ⟨trivial, a41223, trivial⟩

theorem a41225 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1030.g41225 ⟨trivial, a41224, trivial⟩

theorem a41226 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block1030.g41226 ⟨trivial, trivial, a41225, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41227 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1030.g41227 ⟨a41226, a41222, trivial, trivial, a41217, trivial⟩

theorem a41228 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1030.g41228 ⟨a41227, trivial, trivial⟩

theorem a41229 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1030.g41229 ⟨trivial, trivial, trivial, trivial⟩

theorem a41230 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1030.g41230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41231 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1030.g41231 ⟨a41230, trivial, trivial, trivial, a41229, trivial⟩

theorem a41232 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1030.g41232 ⟨a41231, a41228, trivial⟩

theorem a41233 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1030.g41233 ⟨trivial, a41232, trivial⟩

theorem a41234 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1030.g41234 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41235 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1030.g41235 ⟨a41234, trivial, trivial⟩

theorem a41236 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1030.g41236 ⟨trivial, a41235, trivial⟩

theorem a41237 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1030.g41237 ⟨trivial, trivial, trivial, trivial⟩

theorem a41238 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1030.g41238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41239 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1030.g41239 ⟨a41238, trivial, trivial⟩

theorem a41240 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1031.g41240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41241 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1031.g41241 ⟨a41240, trivial, a41239, trivial⟩

theorem a41242 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41242 ⟨trivial, a41241, trivial⟩

theorem a41243 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1031.g41243 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41244 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41244 ⟨trivial, a41243, trivial⟩

theorem a41245 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1031.g41245 ⟨trivial, a41244, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41246 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1031.g41246 ⟨a41245, a41242, a41237, trivial, trivial, a41236, trivial⟩

theorem a41247 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1031.g41247 ⟨a41246, a41233, trivial, trivial⟩

theorem a41248 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1031.g41248 ⟨trivial, trivial, trivial, trivial⟩

theorem a41249 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1031.g41249 ⟨trivial, trivial, trivial⟩

theorem a41250 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1031.g41250 ⟨trivial, trivial, trivial⟩

theorem a41251 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41251 ⟨trivial, a41250, trivial⟩

theorem a41252 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41252 ⟨trivial, a41251, trivial⟩

theorem a41253 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1031.g41253 ⟨trivial, trivial, trivial, trivial⟩

theorem a41254 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41254 ⟨trivial, a41253, trivial⟩

theorem a41255 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41255 ⟨trivial, a41254, trivial⟩

theorem a41256 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block1031.g41256 ⟨trivial, trivial, a41255, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1031.g41257 ⟨a41256, a41252, trivial, trivial, a41249, trivial⟩

theorem a41258 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1031.g41258 ⟨a41257, trivial, trivial⟩

theorem a41259 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1031.g41259 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41260 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1031.g41260 ⟨a41259, a41258, trivial⟩

theorem a41261 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41261 ⟨trivial, a41260, trivial⟩

theorem a41262 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1031.g41262 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41263 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1031.g41263 ⟨a41262, trivial, trivial⟩

theorem a41264 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1031.g41264 ⟨trivial, trivial, a41263, trivial⟩

theorem a41265 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1031.g41265 ⟨trivial, trivial, trivial⟩

theorem a41266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41266 ⟨trivial, a41265, trivial⟩

theorem a41267 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1031.g41267 ⟨trivial, a41266, trivial, trivial⟩

theorem a41268 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41268 ⟨trivial, a41267, trivial⟩

theorem a41269 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41269 ⟨trivial, a41268, trivial⟩

theorem a41270 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1031.g41270 ⟨trivial, a41269, trivial, trivial⟩

theorem a41271 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1031.g41271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41272 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1031.g41272 ⟨a41271, trivial, trivial⟩

theorem a41273 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1031.g41273 ⟨trivial, trivial, a41272, trivial⟩

theorem a41274 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41274 ⟨trivial, a41273, trivial⟩

theorem a41275 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1031.g41275 ⟨trivial, trivial, trivial, trivial⟩

theorem a41276 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block1031.g41276 ⟨trivial, trivial, a41275, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41277 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1031.g41277 ⟨a41276, a41274, a41270, trivial, trivial, a41264, trivial⟩

theorem a41278 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1031.g41278 ⟨a41277, a41261, trivial, trivial⟩

theorem a41279 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1031.g41279 ⟨trivial, a41278, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
