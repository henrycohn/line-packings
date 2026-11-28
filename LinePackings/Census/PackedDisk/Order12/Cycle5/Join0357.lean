module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1428
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1429
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1430
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1431
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0356

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a57120 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1428.g57120 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57121 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1428.g57121 ⟨a57120, trivial, trivial⟩

theorem a57122 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57122 ⟨trivial, a57121, trivial⟩

theorem a57123 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1428.g57123 ⟨trivial, a57122, trivial, trivial, trivial⟩

theorem a57124 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1428.g57124 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57125 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57125 ⟨trivial, a57124, trivial⟩

theorem a57126 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1428.g57126 ⟨trivial, a57125, a57123, trivial⟩

theorem a57127 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57127 ⟨trivial, a57126, trivial⟩

theorem a57128 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1428.g57128 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57129 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57129 ⟨trivial, a57128, trivial⟩

theorem a57130 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1428.g57130 ⟨trivial, a57129, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57131 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1428.g57131 ⟨a57130, a57127, trivial, trivial, trivial, trivial, trivial, a57119, trivial⟩

theorem a57132 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1428.g57132 ⟨a57131, a57117, trivial, trivial, a57095, trivial⟩

theorem a57133 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1428.g57133 ⟨a57132, trivial, trivial⟩

theorem a57134 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1428.g57134 ⟨trivial, trivial, trivial, trivial⟩

theorem a57135 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1428.g57135 ⟨trivial, trivial, a57134, trivial⟩

theorem a57136 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1428.g57136 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57137 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57137 ⟨trivial, a57136, trivial⟩

theorem a57138 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57138 ⟨trivial, a57137, trivial⟩

theorem a57139 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1428.g57139 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57140 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1428.g57140 ⟨a57139, a57138, trivial, trivial, trivial, trivial, a57135, trivial⟩

theorem a57141 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1428.g57141 ⟨a57140, trivial, trivial⟩

theorem a57142 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1428.g57142 ⟨trivial, trivial, trivial, trivial⟩

theorem a57143 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57143 ⟨trivial, a57142, trivial⟩

theorem a57144 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57144 ⟨trivial, a57143, trivial⟩

theorem a57145 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1428.g57145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57146 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1428.g57146 ⟨a57145, a57144, trivial, trivial⟩

theorem a57147 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57147 ⟨trivial, a57146, trivial⟩

theorem a57148 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57148 ⟨trivial, a57147, trivial⟩

theorem a57149 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1428.g57149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57150 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1428.g57150 ⟨a57149, trivial, trivial⟩

theorem a57151 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57151 ⟨trivial, a57150, trivial⟩

theorem a57152 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1428.g57152 ⟨trivial, trivial, trivial, trivial⟩

theorem a57153 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1428.g57153 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57154 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57154 ⟨trivial, a57153, trivial⟩

theorem a57155 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1428.g57155 ⟨trivial, a57154, trivial⟩

theorem a57156 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 222 Block1428.g57156 ⟨trivial, trivial, a57155, trivial, trivial, trivial, trivial, a57152, trivial⟩

theorem a57157 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1428.g57157 ⟨a57156, a57151, a57148, trivial, trivial, a57141, trivial⟩

theorem a57158 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1428.g57158 ⟨a57157, trivial, trivial⟩

theorem a57159 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1428.g57159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1429.g57160 ⟨a57159, trivial, trivial⟩

theorem a57161 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1429.g57161 ⟨trivial, a57160, trivial⟩

theorem a57162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1429.g57162 ⟨trivial, a57161, trivial, trivial⟩

theorem a57163 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1429.g57163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57164 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1429.g57164 ⟨a57163, trivial, trivial, trivial, a57162, trivial⟩

theorem a57165 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1429.g57165 ⟨a57164, a57158, trivial⟩

theorem a57166 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1429.g57166 ⟨trivial, a57165, trivial⟩

theorem a57167 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1429.g57167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57168 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1429.g57168 ⟨a57167, trivial, trivial⟩

theorem a57169 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1429.g57169 ⟨trivial, trivial, a57168, trivial⟩

theorem a57170 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1429.g57170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57171 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1429.g57171 ⟨a57170, trivial, trivial⟩

theorem a57172 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1429.g57172 ⟨trivial, a57171, trivial⟩

theorem a57173 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1429.g57173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57174 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1429.g57174 ⟨a57173, a57172, trivial, trivial⟩

theorem a57175 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1429.g57175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57176 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1429.g57176 ⟨a57175, trivial, a57174, trivial⟩

theorem a57177 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1429.g57177 ⟨trivial, a57176, trivial⟩

theorem a57178 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1429.g57178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57179 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1429.g57179 ⟨trivial, a57178, trivial⟩

theorem a57180 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1429.g57180 ⟨trivial, a57179, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57181 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1429.g57181 ⟨a57180, a57177, trivial, trivial, trivial, a57169, trivial⟩

theorem a57182 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1429.g57182 ⟨a57181, a57166, trivial, trivial⟩

theorem a57183 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1429.g57183 ⟨trivial, trivial, trivial⟩

theorem a57184 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1429.g57184 ⟨trivial, a57183, trivial⟩

theorem a57185 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1429.g57185 ⟨a57184, trivial⟩

theorem a57186 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1429.g57186 ⟨trivial, trivial, trivial⟩

theorem a57187 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1429.g57187 ⟨trivial, trivial, trivial⟩

theorem a57188 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1429.g57188 ⟨trivial, a57187, trivial⟩

theorem a57189 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1429.g57189 ⟨trivial, a57188, a57186, trivial⟩

theorem a57190 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1429.g57190 ⟨a57189, a57185, trivial⟩

theorem a57191 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1429.g57191 ⟨trivial, trivial, trivial⟩

theorem a57192 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1429.g57192 ⟨trivial, trivial, trivial⟩

theorem a57193 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1429.g57193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57194 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1429.g57194 ⟨a57193, trivial, a57192, trivial⟩

theorem a57195 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1429.g57195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57196 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1429.g57196 ⟨trivial, trivial, trivial, trivial, trivial, a57195, trivial⟩

theorem a57197 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block1429.g57197 ⟨a57196, trivial, trivial, trivial, trivial, a57194, trivial⟩

theorem a57198 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1429.g57198 ⟨a57197, a57191, trivial, trivial⟩

theorem a57199 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1429.g57199 ⟨trivial, trivial, trivial⟩

theorem a57200 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1430.g57200 ⟨trivial, trivial, trivial⟩

theorem a57201 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1430.g57201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57202 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1430.g57202 ⟨a57201, trivial, a57200, trivial⟩

theorem a57203 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1430.g57203 ⟨trivial, trivial, trivial⟩

theorem a57204 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1430.g57204 ⟨trivial, a57203, trivial⟩

theorem a57205 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1430.g57205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57206 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1430.g57206 ⟨trivial, trivial, trivial, trivial, trivial, a57205, trivial⟩

theorem a57207 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1430.g57207 ⟨a57206, a57204, trivial, trivial, trivial, a57202, trivial⟩

theorem a57208 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1430.g57208 ⟨a57207, a57199, trivial, trivial⟩

theorem a57209 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1430.g57209 ⟨trivial, a57208, trivial⟩

theorem a57210 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1430.g57210 ⟨trivial, trivial, trivial, trivial⟩

theorem a57211 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1430.g57211 ⟨a57210, a57209, a57198, trivial⟩

theorem a57212 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1430.g57212 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57213 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1430.g57213 ⟨trivial, trivial, a57212, trivial⟩

theorem a57214 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1430.g57214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57215 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1430.g57215 ⟨trivial, trivial, trivial, trivial, a57214, trivial⟩

theorem a57216 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1430.g57216 ⟨trivial, a57215, trivial⟩

theorem a57217 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1430.g57217 ⟨trivial, trivial, a57216, trivial⟩

theorem a57218 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1430.g57218 ⟨trivial, trivial, trivial, trivial⟩

theorem a57219 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1430.g57219 ⟨trivial, a57218, trivial⟩

theorem a57220 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1430.g57220 ⟨trivial, a57219, trivial⟩

theorem a57221 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1430.g57221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57222 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1430.g57222 ⟨a57221, a57220, trivial, trivial, trivial, trivial, a57217, trivial⟩

theorem a57223 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1430.g57223 ⟨a57222, a57213, trivial, trivial⟩

theorem a57224 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1430.g57224 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57225 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1430.g57225 ⟨trivial, trivial, a57224, trivial⟩

theorem a57226 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1430.g57226 ⟨trivial, a57225, trivial⟩

theorem a57227 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1430.g57227 ⟨trivial, trivial, trivial⟩

theorem a57228 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1430.g57228 ⟨trivial, a57227, trivial⟩

theorem a57229 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1430.g57229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57230 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1430.g57230 ⟨a57229, a57228, trivial, trivial, trivial⟩

theorem a57231 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1430.g57231 ⟨trivial, trivial, trivial⟩

theorem a57232 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1430.g57232 ⟨trivial, a57231, trivial⟩

theorem a57233 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1430.g57233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57234 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1430.g57234 ⟨a57233, a57232, trivial, trivial, trivial⟩

theorem a57235 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1430.g57235 ⟨trivial, a57234, trivial⟩

theorem a57236 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1430.g57236 ⟨trivial, a57235, a57230, trivial⟩

theorem a57237 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1430.g57237 ⟨trivial, trivial, trivial, trivial⟩

theorem a57238 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1430.g57238 ⟨trivial, trivial, trivial, trivial⟩

theorem a57239 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1430.g57239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a57238, trivial⟩

theorem a57240 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1431.g57240 ⟨a57239, a57237, trivial, trivial⟩

theorem a57241 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1431.g57241 ⟨trivial, a57240, trivial⟩

theorem a57242 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1431.g57242 ⟨trivial, trivial, trivial⟩

theorem a57243 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1431.g57243 ⟨trivial, a57242, trivial⟩

theorem a57244 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1431.g57244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57245 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1431.g57245 ⟨a57244, a57243, trivial, trivial, trivial⟩

theorem a57246 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1431.g57246 ⟨trivial, trivial, trivial, trivial⟩

theorem a57247 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1431.g57247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57248 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1431.g57248 ⟨trivial, a57247, trivial⟩

theorem a57249 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1431.g57249 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57250 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1431.g57250 ⟨a57249, a57248, a57246, trivial, trivial, trivial, trivial, a57245, trivial⟩

theorem a57251 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1431.g57251 ⟨a57250, a57241, a57236, a57226, trivial, trivial, a57223, trivial⟩

theorem a57252 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1431.g57252 ⟨a57251, a57211, trivial, trivial⟩

theorem a57253 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1431.g57253 ⟨trivial, trivial, trivial, trivial⟩

theorem a57254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1431.g57254 ⟨trivial, a57253, trivial⟩

theorem a57255 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1431.g57255 ⟨a57254, trivial⟩

theorem a57256 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1431.g57256 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57257 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1431.g57257 ⟨trivial, trivial, trivial, a57256, trivial⟩

theorem a57258 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1431.g57258 ⟨trivial, trivial, trivial⟩

theorem a57259 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1431.g57259 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57260 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1431.g57260 ⟨trivial, a57259, trivial⟩

theorem a57261 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1431.g57261 ⟨trivial, trivial, a57260, trivial⟩

theorem a57262 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1431.g57262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a57261, trivial⟩

theorem a57263 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1431.g57263 ⟨a57262, a57258, trivial, trivial⟩

theorem a57264 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1431.g57264 ⟨trivial, a57263, trivial⟩

theorem a57265 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1431.g57265 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57266 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1431.g57266 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57267 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1431.g57267 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57268 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1431.g57268 ⟨trivial, a57267, trivial⟩

theorem a57269 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 366 Block1431.g57269 ⟨trivial, a57268, trivial, trivial, a57266, trivial, trivial, trivial, a57265, trivial⟩

theorem a57270 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1431.g57270 ⟨a57269, a57264, a57257, trivial, trivial⟩

theorem a57271 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1431.g57271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57272 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1431.g57272 ⟨a57271, trivial, trivial, trivial, trivial⟩

theorem a57273 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1431.g57273 ⟨trivial, a57272, trivial⟩

theorem a57274 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1431.g57274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57275 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1431.g57275 ⟨a57274, a57273, trivial, trivial, trivial⟩

theorem a57276 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1431.g57276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57277 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1431.g57277 ⟨a57276, trivial, trivial, trivial, trivial⟩

theorem a57278 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1431.g57278 ⟨trivial, a57277, trivial⟩

theorem a57279 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1431.g57279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
