module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1528
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1529
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1530
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1531
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0381

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a61120 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1528.g61120 ⟨a61119, a61118, trivial, trivial, trivial, trivial, trivial, a61113, trivial⟩

theorem a61121 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1528.g61121 ⟨a61120, a61111, a61093, trivial, trivial, a61091, trivial⟩

theorem a61122 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1528.g61122 ⟨a61121, a61083, a61057, trivial⟩

theorem a61123 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1528.g61123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61124 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1528.g61124 ⟨a61123, trivial, trivial, trivial⟩

theorem a61125 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1528.g61125 ⟨a61124, trivial⟩

theorem a61126 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1528.g61126 ⟨a61125, a61122, trivial⟩

theorem a61127 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1528.g61127 ⟨trivial, trivial, trivial⟩

theorem a61128 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1528.g61128 ⟨trivial, a61127, trivial, trivial, trivial, trivial⟩

theorem a61129 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1528.g61129 ⟨a61128, trivial, trivial⟩

theorem a61130 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1528.g61130 ⟨trivial, a61129, trivial⟩

theorem a61131 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1528.g61131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61132 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1528.g61132 ⟨a61131, trivial, trivial⟩

theorem a61133 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1528.g61133 ⟨trivial, a61132, trivial⟩

theorem a61134 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1528.g61134 ⟨trivial, a61133, trivial⟩

theorem a61135 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1528.g61135 ⟨trivial, trivial, trivial, trivial⟩

theorem a61136 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1528.g61136 ⟨trivial, a61135, trivial⟩

theorem a61137 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1528.g61137 ⟨trivial, a61136, trivial, trivial, trivial, trivial, trivial⟩

theorem a61138 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1528.g61138 ⟨a61137, a61134, a61130, trivial⟩

theorem a61139 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1528.g61139 ⟨trivial, trivial, trivial, trivial⟩

theorem a61140 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1528.g61140 ⟨trivial, a61139, trivial⟩

theorem a61141 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1528.g61141 ⟨trivial, a61140, trivial, trivial, trivial, trivial, trivial⟩

theorem a61142 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1528.g61142 ⟨a61141, trivial, trivial, trivial⟩

theorem a61143 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1528.g61143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61144 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1528.g61144 ⟨a61143, trivial, trivial, trivial⟩

theorem a61145 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1528.g61145 ⟨trivial, a61144, trivial⟩

theorem a61146 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1528.g61146 ⟨trivial, a61145, trivial⟩

theorem a61147 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1528.g61147 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61148 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1528.g61148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a61147, trivial⟩

theorem a61149 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1528.g61149 ⟨a61148, a61146, trivial, trivial⟩

theorem a61150 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1528.g61150 ⟨trivial, a61149, trivial⟩

theorem a61151 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1528.g61151 ⟨trivial, trivial, trivial, trivial⟩

theorem a61152 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1528.g61152 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61153 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1528.g61153 ⟨trivial, a61152, trivial⟩

theorem a61154 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1528.g61154 ⟨trivial, a61153, trivial, trivial, trivial, a61151, trivial⟩

theorem a61155 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1528.g61155 ⟨a61154, a61150, a61142, trivial⟩

theorem a61156 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1528.g61156 ⟨trivial, trivial, trivial, trivial⟩

theorem a61157 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1528.g61157 ⟨trivial, trivial, trivial, trivial⟩

theorem a61158 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1528.g61158 ⟨trivial, a61157, trivial⟩

theorem a61159 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1528.g61159 ⟨trivial, a61158, trivial, trivial⟩

theorem a61160 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1529.g61160 ⟨trivial, trivial, trivial, trivial⟩

theorem a61161 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1529.g61161 ⟨trivial, trivial, trivial, trivial⟩

theorem a61162 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 110 Block1529.g61162 ⟨trivial, trivial, a61161, trivial, trivial, trivial, a61160, trivial⟩

theorem a61163 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1529.g61163 ⟨a61162, a61159, trivial, trivial⟩

theorem a61164 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1529.g61164 ⟨trivial, trivial, trivial, trivial⟩

theorem a61165 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1529.g61165 ⟨trivial, a61164, trivial⟩

theorem a61166 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1529.g61166 ⟨trivial, a61165, trivial⟩

theorem a61167 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1529.g61167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61168 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1529.g61168 ⟨a61167, a61166, trivial, trivial⟩

theorem a61169 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1529.g61169 ⟨trivial, a61168, trivial⟩

theorem a61170 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1529.g61170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61171 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1529.g61171 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61172 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1529.g61172 ⟨trivial, a61171, trivial⟩

theorem a61173 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1529.g61173 ⟨trivial, a61172, trivial, trivial, trivial, a61170, trivial⟩

theorem a61174 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1529.g61174 ⟨a61173, a61169, a61163, trivial⟩

theorem a61175 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1529.g61175 ⟨trivial, a61174, trivial⟩

theorem a61176 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1529.g61176 ⟨trivial, trivial, trivial, trivial⟩

theorem a61177 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1529.g61177 ⟨trivial, trivial, trivial, trivial⟩

theorem a61178 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1529.g61178 ⟨trivial, a61177, trivial⟩

theorem a61179 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1529.g61179 ⟨trivial, a61178, trivial, a61176, trivial⟩

theorem a61180 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1529.g61180 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61181 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1529.g61181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61182 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1529.g61182 ⟨trivial, a61181, trivial⟩

theorem a61183 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1529.g61183 ⟨trivial, a61182, trivial, a61180, trivial⟩

theorem a61184 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1529.g61184 ⟨trivial, a61183, trivial⟩

theorem a61185 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1529.g61185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61186 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1529.g61186 ⟨a61185, a61184, trivial, trivial, trivial, trivial, a61179, trivial⟩

theorem a61187 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1529.g61187 ⟨a61186, a61175, a61156, a61155, trivial⟩

theorem a61188 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1529.g61188 ⟨a61187, trivial⟩

theorem a61189 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1529.g61189 ⟨trivial, trivial, trivial, trivial⟩

theorem a61190 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1529.g61190 ⟨trivial, trivial, trivial, trivial⟩

theorem a61191 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1529.g61191 ⟨trivial, trivial, a61190, trivial⟩

theorem a61192 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1529.g61192 ⟨trivial, a61191, trivial⟩

theorem a61193 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1529.g61193 ⟨trivial, a61192, trivial, a61189, trivial⟩

theorem a61194 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1529.g61194 ⟨a61193, trivial⟩

theorem a61195 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1529.g61195 ⟨a61194, a61188, trivial, trivial, a61138, trivial⟩

theorem a61196 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block1529.g61196 ⟨a61195, a61126, a61027, trivial, a61024, trivial⟩

theorem a61197 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1529.g61197 ⟨a61196, a60987, trivial, trivial⟩

theorem a61198 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1529.g61198 ⟨a61197, trivial, trivial⟩

theorem a61199 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1529.g61199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61200 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1530.g61200 ⟨a61199, trivial, trivial⟩

theorem a61201 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1530.g61201 ⟨a61200, trivial, trivial⟩

theorem a61202 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1530.g61202 ⟨trivial, a61201, trivial⟩

theorem a61203 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1530.g61203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61204 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1530.g61204 ⟨a61203, trivial, trivial, trivial, trivial, trivial⟩

theorem a61205 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1530.g61205 ⟨a61204, trivial, a61202, trivial⟩

theorem a61206 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1530.g61206 ⟨trivial, trivial, trivial⟩

theorem a61207 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1530.g61207 ⟨trivial, trivial, trivial, trivial⟩

theorem a61208 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1530.g61208 ⟨trivial, a61207, trivial⟩

theorem a61209 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1530.g61209 ⟨trivial, a61208, trivial⟩

theorem a61210 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1530.g61210 ⟨trivial, trivial, trivial, trivial⟩

theorem a61211 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1530.g61211 ⟨trivial, a61210, trivial⟩

theorem a61212 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1530.g61212 ⟨trivial, a61211, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61213 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1530.g61213 ⟨a61212, a61209, trivial, trivial, trivial⟩

theorem a61214 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1530.g61214 ⟨a61213, trivial, trivial⟩

theorem a61215 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1530.g61215 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61216 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1530.g61216 ⟨a61215, a61214, trivial⟩

theorem a61217 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1530.g61217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61218 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1530.g61218 ⟨a61217, trivial, trivial⟩

theorem a61219 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1530.g61219 ⟨trivial, trivial, a61218, trivial⟩

theorem a61220 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1530.g61220 ⟨trivial, trivial, trivial⟩

theorem a61221 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1530.g61221 ⟨trivial, a61220, trivial⟩

theorem a61222 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1530.g61222 ⟨trivial, a61221, trivial, trivial⟩

theorem a61223 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1530.g61223 ⟨trivial, a61222, trivial⟩

theorem a61224 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1530.g61224 ⟨trivial, a61223, trivial⟩

theorem a61225 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1530.g61225 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61226 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1530.g61226 ⟨trivial, trivial, trivial, trivial⟩

theorem a61227 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1530.g61227 ⟨trivial, a61226, trivial⟩

theorem a61228 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1530.g61228 ⟨trivial, a61227, trivial, trivial, trivial, trivial, trivial, a61225, trivial⟩

theorem a61229 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1530.g61229 ⟨a61228, a61224, trivial, trivial, a61219, trivial⟩

theorem a61230 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1530.g61230 ⟨a61229, a61216, trivial⟩

theorem a61231 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1530.g61231 ⟨trivial, a61230, trivial⟩

theorem a61232 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1530.g61232 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61233 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1530.g61233 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61234 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1530.g61234 ⟨a61233, trivial, trivial⟩

theorem a61235 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1530.g61235 ⟨trivial, a61234, trivial⟩

theorem a61236 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1530.g61236 ⟨trivial, trivial, trivial⟩

theorem a61237 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1530.g61237 ⟨trivial, a61236, trivial⟩

theorem a61238 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1530.g61238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61239 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1530.g61239 ⟨a61238, a61237, a61235, trivial⟩

theorem a61240 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1531.g61240 ⟨trivial, a61239, trivial⟩

theorem a61241 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1531.g61241 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61242 : GoodAt (mkPar 12 5) tab12 [7, 8, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1531.g61242 ⟨trivial, a61241, trivial⟩

theorem a61243 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1531.g61243 ⟨trivial, a61242, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61244 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 126 Block1531.g61244 ⟨a61243, a61240, trivial, trivial, trivial, trivial, trivial, trivial, a61232, trivial⟩

theorem a61245 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1531.g61245 ⟨a61244, a61231, a61206, trivial, trivial, a61205, trivial⟩

theorem a61246 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1531.g61246 ⟨a61245, trivial, trivial⟩

theorem a61247 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1531.g61247 ⟨trivial, trivial, trivial⟩

theorem a61248 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1531.g61248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a61247, trivial⟩

theorem a61249 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1531.g61249 ⟨a61248, trivial, trivial, trivial⟩

theorem a61250 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1531.g61250 ⟨a61249, trivial, trivial⟩

theorem a61251 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1531.g61251 ⟨trivial, a61250, trivial⟩

theorem a61252 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1531.g61252 ⟨trivial, trivial, trivial, trivial⟩

theorem a61253 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1531.g61253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61254 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1531.g61254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a61253, trivial⟩

theorem a61255 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1531.g61255 ⟨a61254, trivial, trivial, trivial, a61252, trivial⟩

theorem a61256 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1531.g61256 ⟨a61255, a61251, trivial⟩

theorem a61257 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1531.g61257 ⟨trivial, a61256, trivial⟩

theorem a61258 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1531.g61258 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1531.g61259 ⟨a61258, trivial, trivial⟩

theorem a61260 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1531.g61260 ⟨trivial, a61259, trivial⟩

theorem a61261 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1531.g61261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61262 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1531.g61262 ⟨a61261, trivial, a61260, trivial⟩

theorem a61263 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1531.g61263 ⟨trivial, a61262, trivial⟩

theorem a61264 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1531.g61264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61265 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 31 Block1531.g61265 ⟨a61264, a61263, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61266 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1531.g61266 ⟨a61265, a61257, trivial, trivial⟩

theorem a61267 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1531.g61267 ⟨trivial, trivial, trivial⟩

theorem a61268 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1531.g61268 ⟨trivial, trivial, trivial, trivial⟩

theorem a61269 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1531.g61269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61270 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1531.g61270 ⟨a61269, a61268, trivial, trivial, trivial⟩

theorem a61271 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1531.g61271 ⟨a61270, trivial, trivial⟩

theorem a61272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1531.g61272 ⟨trivial, trivial, trivial⟩

theorem a61273 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1531.g61273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61274 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1531.g61274 ⟨a61273, trivial, trivial, trivial, a61272, trivial⟩

theorem a61275 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1531.g61275 ⟨a61274, a61271, trivial⟩

theorem a61276 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1531.g61276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61277 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1531.g61277 ⟨a61276, trivial, trivial⟩

theorem a61278 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1531.g61278 ⟨trivial, trivial, a61277, trivial⟩

theorem a61279 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1531.g61279 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
