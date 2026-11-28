module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2428
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2429
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2430
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2431
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0606

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a97120 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2428.g97120 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97121 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2428.g97121 ⟨trivial, trivial, trivial, a97120, trivial, trivial⟩

theorem a97122 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2428.g97122 ⟨trivial, trivial, trivial, trivial⟩

theorem a97123 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2428.g97123 ⟨trivial, a97122, trivial⟩

theorem a97124 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 183 Block2428.g97124 ⟨trivial, a97123, trivial, trivial, a97121, trivial, trivial, trivial, trivial⟩

theorem a97125 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2428.g97125 ⟨a97124, a97119, a97114, trivial, trivial, a97110, trivial⟩

theorem a97126 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2428.g97126 ⟨a97125, a97108, trivial⟩

theorem a97127 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2428.g97127 ⟨trivial, trivial, trivial⟩

theorem a97128 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2428.g97128 ⟨trivial, trivial, trivial⟩

theorem a97129 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2428.g97129 ⟨trivial, a97128, trivial⟩

theorem a97130 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2428.g97130 ⟨trivial, a97129, trivial⟩

theorem a97131 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2428.g97131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97132 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2428.g97132 ⟨a97131, a97130, trivial, trivial, a97127, trivial⟩

theorem a97133 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2428.g97133 ⟨a97132, trivial, trivial⟩

theorem a97134 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2428.g97134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97135 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2428.g97135 ⟨a97134, a97133, trivial⟩

theorem a97136 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2428.g97136 ⟨trivial, trivial, trivial⟩

theorem a97137 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2428.g97137 ⟨trivial, trivial, trivial, trivial⟩

theorem a97138 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2428.g97138 ⟨trivial, a97137, trivial⟩

theorem a97139 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2428.g97139 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97140 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2428.g97140 ⟨trivial, a97139, trivial⟩

theorem a97141 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2428.g97141 ⟨trivial, a97140, trivial⟩

theorem a97142 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2428.g97142 ⟨trivial, a97141, trivial⟩

theorem a97143 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2428.g97143 ⟨trivial, trivial, trivial, trivial⟩

theorem a97144 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2428.g97144 ⟨trivial, a97143, trivial⟩

theorem a97145 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2428.g97145 ⟨trivial, a97144, trivial⟩

theorem a97146 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2428.g97146 ⟨trivial, trivial, a97145, trivial, trivial, trivial, trivial, trivial⟩

theorem a97147 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2428.g97147 ⟨a97146, a97142, trivial, trivial, a97138, trivial⟩

theorem a97148 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2428.g97148 ⟨a97147, trivial, trivial⟩

theorem a97149 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2428.g97149 ⟨trivial, trivial, trivial, trivial⟩

theorem a97150 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2428.g97150 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97151 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2428.g97151 ⟨a97150, trivial, trivial, trivial, a97149, trivial⟩

theorem a97152 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2428.g97152 ⟨a97151, a97148, trivial⟩

theorem a97153 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2428.g97153 ⟨trivial, a97152, trivial⟩

theorem a97154 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2428.g97154 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97155 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2428.g97155 ⟨a97154, a97153, a97136, a97135, trivial⟩

theorem a97156 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2428.g97156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97157 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2428.g97157 ⟨a97156, trivial, trivial, trivial⟩

theorem a97158 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2428.g97158 ⟨trivial, a97157, trivial⟩

theorem a97159 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2428.g97159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97160 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2429.g97160 ⟨a97159, a97158, trivial, trivial⟩

theorem a97161 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2429.g97161 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2429.g97162 ⟨a97161, a97160, trivial⟩

theorem a97163 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2429.g97163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97164 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2429.g97164 ⟨trivial, a97163, trivial⟩

theorem a97165 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2429.g97165 ⟨trivial, trivial, trivial, trivial⟩

theorem a97166 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2429.g97166 ⟨trivial, a97165, trivial⟩

theorem a97167 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2429.g97167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97168 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2429.g97168 ⟨a97167, a97166, trivial, trivial, trivial⟩

theorem a97169 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2429.g97169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97170 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2429.g97170 ⟨a97169, a97168, trivial⟩

theorem a97171 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2429.g97171 ⟨trivial, a97170, trivial⟩

theorem a97172 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2429.g97172 ⟨trivial, a97171, trivial, a97164, trivial⟩

theorem a97173 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2429.g97173 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97174 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2429.g97174 ⟨a97173, trivial, a97172, trivial⟩

theorem a97175 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2429.g97175 ⟨trivial, trivial, trivial, trivial⟩

theorem a97176 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2429.g97176 ⟨trivial, trivial, a97175, trivial⟩

theorem a97177 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2429.g97177 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97178 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2429.g97178 ⟨trivial, trivial, trivial, trivial⟩

theorem a97179 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2429.g97179 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97180 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2429.g97180 ⟨trivial, trivial, a97179, trivial⟩

theorem a97181 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2429.g97181 ⟨a97180, trivial⟩

theorem a97182 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2429.g97182 ⟨trivial, a97181, trivial, a97178, trivial⟩

theorem a97183 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2429.g97183 ⟨trivial, trivial, trivial, a97182, trivial⟩

theorem a97184 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2429.g97184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97185 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2429.g97185 ⟨trivial, a97184, trivial⟩

theorem a97186 : GoodAt (mkPar 12 5) tab12 [2, 5, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2429.g97186 ⟨trivial, a97185, trivial⟩

theorem a97187 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2429.g97187 ⟨trivial, a97186, trivial, trivial, trivial⟩

theorem a97188 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2429.g97188 ⟨trivial, trivial, trivial, trivial⟩

theorem a97189 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2429.g97189 ⟨trivial, a97188, trivial⟩

theorem a97190 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2429.g97190 ⟨trivial, a97189, trivial⟩

theorem a97191 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2429.g97191 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97192 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2429.g97192 ⟨a97191, a97190, a97187, a97183, a97177, trivial, trivial, a97176, trivial⟩

theorem a97193 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2429.g97193 ⟨a97192, a97174, trivial, trivial, a97162, trivial⟩

theorem a97194 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2429.g97194 ⟨a97193, trivial, trivial⟩

theorem a97195 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2429.g97195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97196 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2429.g97196 ⟨a97195, trivial, trivial⟩

theorem a97197 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2429.g97197 ⟨trivial, a97196, trivial⟩

theorem a97198 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2429.g97198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97199 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2429.g97199 ⟨a97198, a97197, trivial, trivial⟩

theorem a97200 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97200 ⟨trivial, a97199, trivial⟩

theorem a97201 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97201 ⟨trivial, a97200, trivial⟩

theorem a97202 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2430.g97202 ⟨trivial, trivial, trivial, trivial⟩

theorem a97203 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2430.g97203 ⟨trivial, trivial, a97202, trivial⟩

theorem a97204 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97204 ⟨trivial, a97203, trivial⟩

theorem a97205 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2430.g97205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97206 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block2430.g97206 ⟨a97205, a97204, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97207 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2430.g97207 ⟨a97206, a97201, trivial, trivial⟩

theorem a97208 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2430.g97208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97209 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2430.g97209 ⟨a97208, trivial, trivial⟩

theorem a97210 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97210 ⟨trivial, a97209, trivial⟩

theorem a97211 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2430.g97211 ⟨trivial, a97210, trivial, trivial, trivial⟩

theorem a97212 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2430.g97212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97213 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2430.g97213 ⟨a97212, trivial, trivial⟩

theorem a97214 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97214 ⟨trivial, a97213, trivial⟩

theorem a97215 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2430.g97215 ⟨trivial, trivial, trivial, trivial⟩

theorem a97216 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97216 ⟨trivial, a97215, trivial⟩

theorem a97217 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2430.g97217 ⟨trivial, a97216, trivial, trivial, trivial⟩

theorem a97218 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2430.g97218 ⟨trivial, trivial, trivial⟩

theorem a97219 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2430.g97219 ⟨trivial, a97218, trivial, trivial, trivial⟩

theorem a97220 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2430.g97220 ⟨trivial, trivial, trivial, a97219, trivial⟩

theorem a97221 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2430.g97221 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97222 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2430.g97222 ⟨trivial, trivial, trivial, trivial⟩

theorem a97223 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97223 ⟨trivial, a97222, trivial⟩

theorem a97224 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2430.g97224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97225 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block2430.g97225 ⟨a97224, a97223, trivial, a97221, a97220, trivial, trivial, trivial, a97217, trivial⟩

theorem a97226 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2430.g97226 ⟨a97225, a97214, a97211, trivial, trivial, a97207, trivial⟩

theorem a97227 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2430.g97227 ⟨a97226, a97194, trivial⟩

theorem a97228 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2430.g97228 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97229 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2430.g97229 ⟨a97228, trivial, trivial⟩

theorem a97230 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97230 ⟨trivial, a97229, trivial⟩

theorem a97231 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97231 ⟨trivial, a97230, trivial⟩

theorem a97232 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2430.g97232 ⟨a97231, a97227, trivial⟩

theorem a97233 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2430.g97233 ⟨trivial, trivial, trivial, trivial⟩

theorem a97234 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97234 ⟨trivial, a97233, trivial⟩

theorem a97235 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2430.g97235 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97236 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2430.g97236 ⟨trivial, trivial, trivial, trivial⟩

theorem a97237 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97237 ⟨trivial, a97236, trivial⟩

theorem a97238 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2430.g97238 ⟨trivial, a97237, trivial⟩

theorem a97239 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2430.g97239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97240 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2431.g97240 ⟨a97239, a97238, a97235, trivial, trivial, a97234, trivial⟩

theorem a97241 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2431.g97241 ⟨a97240, trivial, trivial⟩

theorem a97242 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2431.g97242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97243 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2431.g97243 ⟨a97242, trivial, trivial⟩

theorem a97244 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97244 ⟨trivial, a97243, trivial⟩

theorem a97245 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2431.g97245 ⟨trivial, trivial, trivial, trivial⟩

theorem a97246 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2431.g97246 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a97245, trivial⟩

theorem a97247 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2431.g97247 ⟨a97246, a97244, a97241, trivial⟩

theorem a97248 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2431.g97248 ⟨trivial, trivial, trivial⟩

theorem a97249 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2431.g97249 ⟨trivial, trivial, trivial, trivial⟩

theorem a97250 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97250 ⟨trivial, a97249, trivial⟩

theorem a97251 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2431.g97251 ⟨trivial, trivial, trivial⟩

theorem a97252 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97252 ⟨trivial, a97251, trivial⟩

theorem a97253 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2431.g97253 ⟨trivial, a97252, trivial, trivial⟩

theorem a97254 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97254 ⟨trivial, a97253, trivial⟩

theorem a97255 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97255 ⟨trivial, a97254, trivial⟩

theorem a97256 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2431.g97256 ⟨trivial, a97255, trivial, a97250, trivial⟩

theorem a97257 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2431.g97257 ⟨trivial, trivial, trivial, trivial⟩

theorem a97258 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97258 ⟨trivial, a97257, trivial⟩

theorem a97259 : GoodAt (mkPar 12 5) tab12 [3, 3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97259 ⟨trivial, a97258, trivial⟩

theorem a97260 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 20 Block2431.g97260 ⟨trivial, a97259, trivial, a97256, a97248, trivial⟩

theorem a97261 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2431.g97261 ⟨trivial, trivial, trivial, trivial⟩

theorem a97262 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2431.g97262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97263 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2431.g97263 ⟨a97262, trivial, trivial⟩

theorem a97264 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2431.g97264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97265 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2431.g97265 ⟨a97264, trivial, trivial⟩

theorem a97266 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97266 ⟨trivial, a97265, trivial⟩

theorem a97267 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2431.g97267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97268 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2431.g97268 ⟨a97267, a97266, a97263, trivial⟩

theorem a97269 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97269 ⟨trivial, a97268, trivial⟩

theorem a97270 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2431.g97270 ⟨trivial, a97269, trivial, a97261, trivial⟩

theorem a97271 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2431.g97271 ⟨trivial, trivial, trivial, trivial⟩

theorem a97272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97272 ⟨trivial, a97271, trivial⟩

theorem a97273 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2431.g97273 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97274 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2431.g97274 ⟨trivial, trivial, trivial, trivial⟩

theorem a97275 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97275 ⟨trivial, a97274, trivial⟩

theorem a97276 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2431.g97276 ⟨trivial, a97275, trivial⟩

theorem a97277 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2431.g97277 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97278 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2431.g97278 ⟨a97277, a97276, a97273, trivial, trivial, a97272, trivial⟩

theorem a97279 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2431.g97279 ⟨a97278, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
