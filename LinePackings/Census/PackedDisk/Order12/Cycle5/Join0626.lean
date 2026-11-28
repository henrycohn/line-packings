module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2504
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2505
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2506
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2507
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0625

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a100160 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2504.g100160 ⟨trivial, trivial, trivial⟩

theorem a100161 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2504.g100161 ⟨trivial, a100160, trivial⟩

theorem a100162 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2504.g100162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100163 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2504.g100163 ⟨a100162, a100161, trivial, trivial, trivial, trivial⟩

theorem a100164 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2504.g100164 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100165 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2504.g100165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100164, trivial⟩

theorem a100166 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2504.g100166 ⟨a100165, trivial, a100163, trivial⟩

theorem a100167 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2504.g100167 ⟨trivial, a100166, trivial⟩

theorem a100168 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2504.g100168 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100169 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2504.g100169 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100170 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2504.g100170 ⟨trivial, a100169, trivial⟩

theorem a100171 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2504.g100171 ⟨trivial, a100170, trivial, trivial, a100168, trivial⟩

theorem a100172 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2504.g100172 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100173 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2504.g100173 ⟨trivial, a100172, trivial⟩

theorem a100174 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2504.g100174 ⟨trivial, a100173, trivial⟩

theorem a100175 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2504.g100175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100176 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2504.g100176 ⟨trivial, trivial, trivial, a100175, trivial⟩

theorem a100177 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2504.g100177 ⟨trivial, a100176, trivial⟩

theorem a100178 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2504.g100178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100179 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2504.g100179 ⟨a100178, a100177, a100174, trivial, trivial, trivial, trivial, a100171, trivial⟩

theorem a100180 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2504.g100180 ⟨a100179, a100167, a100159, trivial, trivial, trivial, a100149, trivial⟩

theorem a100181 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2504.g100181 ⟨a100180, a100137, trivial, trivial⟩

theorem a100182 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2504.g100182 ⟨trivial, trivial, trivial⟩

theorem a100183 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2504.g100183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100184 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2504.g100184 ⟨a100183, a100182, trivial, trivial⟩

theorem a100185 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2504.g100185 ⟨trivial, a100184, trivial⟩

theorem a100186 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2504.g100186 ⟨a100185, a100181, trivial⟩

theorem a100187 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2504.g100187 ⟨trivial, trivial, trivial⟩

theorem a100188 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2504.g100188 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100189 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2504.g100189 ⟨a100188, a100187, trivial, trivial⟩

theorem a100190 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2504.g100190 ⟨trivial, trivial, trivial, trivial⟩

theorem a100191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2504.g100191 ⟨trivial, a100190, trivial⟩

theorem a100192 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2504.g100192 ⟨trivial, a100191, trivial⟩

theorem a100193 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2504.g100193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100194 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2504.g100194 ⟨a100193, a100192, trivial, trivial⟩

theorem a100195 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2504.g100195 ⟨trivial, a100194, trivial⟩

theorem a100196 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2504.g100196 ⟨trivial, a100195, a100189, trivial⟩

theorem a100197 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2504.g100197 ⟨a100196, a100186, trivial⟩

theorem a100198 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2504.g100198 ⟨trivial, trivial, trivial, trivial⟩

theorem a100199 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2504.g100199 ⟨trivial, trivial, trivial⟩

theorem a100200 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2505.g100200 ⟨trivial, a100199, trivial, a100198, trivial⟩

theorem a100201 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2505.g100201 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100202 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2505.g100202 ⟨a100201, a100200, trivial⟩

theorem a100203 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2505.g100203 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100204 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2505.g100204 ⟨trivial, a100203, trivial⟩

theorem a100205 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2505.g100205 ⟨trivial, trivial, a100204, trivial, trivial⟩

theorem a100206 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2505.g100206 ⟨trivial, trivial, trivial, a100205, trivial⟩

theorem a100207 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2505.g100207 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100208 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2505.g100208 ⟨trivial, a100207, trivial⟩

theorem a100209 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2505.g100209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100210 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2505.g100210 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100211 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2505.g100211 ⟨trivial, trivial, trivial, a100210, trivial⟩

theorem a100212 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2505.g100212 ⟨trivial, a100211, trivial⟩

theorem a100213 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2505.g100213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100214 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2505.g100214 ⟨a100213, a100212, a100209, a100208, trivial, trivial, trivial, a100206, trivial⟩

theorem a100215 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2505.g100215 ⟨a100214, trivial, a100202, trivial, trivial⟩

theorem a100216 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2505.g100216 ⟨trivial, trivial, trivial⟩

theorem a100217 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2505.g100217 ⟨trivial, trivial, trivial, trivial⟩

theorem a100218 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2505.g100218 ⟨trivial, trivial, a100217, trivial⟩

theorem a100219 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2505.g100219 ⟨trivial, trivial, trivial, trivial⟩

theorem a100220 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2505.g100220 ⟨trivial, a100219, trivial⟩

theorem a100221 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2505.g100221 ⟨trivial, a100220, a100218, trivial⟩

theorem a100222 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2505.g100222 ⟨trivial, trivial, trivial⟩

theorem a100223 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2505.g100223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100222, trivial⟩

theorem a100224 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2505.g100224 ⟨a100223, trivial, trivial, trivial, trivial⟩

theorem a100225 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2505.g100225 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100226 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2505.g100226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a100225, trivial⟩

theorem a100227 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2505.g100227 ⟨a100226, trivial, a100224, trivial⟩

theorem a100228 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2505.g100228 ⟨trivial, a100227, trivial⟩

theorem a100229 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2505.g100229 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100230 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2505.g100230 ⟨trivial, trivial, trivial, a100229, trivial⟩

theorem a100231 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2505.g100231 ⟨trivial, trivial, trivial, trivial⟩

theorem a100232 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2505.g100232 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100233 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2505.g100233 ⟨trivial, trivial, trivial, a100232, trivial⟩

theorem a100234 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2505.g100234 ⟨trivial, a100233, trivial⟩

theorem a100235 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2505.g100235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100236 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2505.g100236 ⟨a100235, a100234, trivial, a100231, trivial, trivial, trivial, a100230, trivial⟩

theorem a100237 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2505.g100237 ⟨a100236, a100228, a100221, trivial, trivial⟩

theorem a100238 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2505.g100238 ⟨trivial, a100237, trivial⟩

theorem a100239 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2505.g100239 ⟨trivial, trivial, trivial, trivial⟩

theorem a100240 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2506.g100240 ⟨a100239, a100238, trivial⟩

theorem a100241 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2506.g100241 ⟨trivial, trivial, trivial, trivial⟩

theorem a100242 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2506.g100242 ⟨trivial, trivial, trivial, trivial⟩

theorem a100243 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2506.g100243 ⟨trivial, a100242, trivial⟩

theorem a100244 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2506.g100244 ⟨trivial, a100243, trivial, a100241, trivial⟩

theorem a100245 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2506.g100245 ⟨trivial, trivial, trivial, trivial⟩

theorem a100246 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2506.g100246 ⟨trivial, a100245, trivial⟩

theorem a100247 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2506.g100247 ⟨trivial, a100246, a100244, trivial⟩

theorem a100248 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2506.g100248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100249 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2506.g100249 ⟨trivial, trivial, trivial, a100248, trivial⟩

theorem a100250 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2506.g100250 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100251 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2506.g100251 ⟨trivial, trivial, a100250, trivial⟩

theorem a100252 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2506.g100252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100253 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2506.g100253 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100254 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2506.g100254 ⟨trivial, trivial, a100253, trivial⟩

theorem a100255 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2506.g100255 ⟨trivial, a100254, trivial⟩

theorem a100256 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2506.g100256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100257 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2506.g100257 ⟨a100256, a100255, a100252, a100251, trivial, trivial, trivial, a100249, trivial⟩

theorem a100258 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2506.g100258 ⟨a100257, a100247, trivial, trivial⟩

theorem a100259 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2506.g100259 ⟨trivial, a100258, trivial⟩

theorem a100260 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2506.g100260 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100261 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2506.g100261 ⟨trivial, trivial, trivial, a100260, trivial⟩

theorem a100262 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2506.g100262 ⟨trivial, a100261, trivial⟩

theorem a100263 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2506.g100263 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100264 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2506.g100264 ⟨a100263, a100262, trivial, trivial, trivial, trivial⟩

theorem a100265 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2506.g100265 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100266 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2506.g100266 ⟨trivial, a100265, trivial⟩

theorem a100267 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2506.g100267 ⟨trivial, a100266, trivial, trivial, trivial, trivial⟩

theorem a100268 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2506.g100268 ⟨trivial, a100267, trivial⟩

theorem a100269 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2506.g100269 ⟨trivial, a100268, trivial⟩

theorem a100270 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2506.g100270 ⟨trivial, trivial, trivial, trivial⟩

theorem a100271 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2506.g100271 ⟨trivial, a100270, trivial⟩

theorem a100272 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2506.g100272 ⟨trivial, a100271, trivial, trivial, trivial⟩

theorem a100273 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2506.g100273 ⟨trivial, a100272, trivial⟩

theorem a100274 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2506.g100274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100275 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 62 Block2506.g100275 ⟨a100274, a100273, a100269, trivial, trivial, trivial, trivial, trivial, a100264, trivial⟩

theorem a100276 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2506.g100276 ⟨a100275, a100259, a100240, a100216, trivial, trivial, a100215, trivial⟩

theorem a100277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2506.g100277 ⟨a100276, a100197, trivial, trivial⟩

theorem a100278 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2506.g100278 ⟨trivial, trivial, trivial, trivial⟩

theorem a100279 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2506.g100279 ⟨trivial, a100278, trivial⟩

theorem a100280 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100280 ⟨trivial, a100279, trivial⟩

theorem a100281 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2507.g100281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100282 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2507.g100282 ⟨a100281, a100280, trivial, trivial⟩

theorem a100283 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100283 ⟨trivial, a100282, trivial⟩

theorem a100284 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100284 ⟨trivial, a100283, trivial⟩

theorem a100285 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2507.g100285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100286 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100286 ⟨trivial, a100285, trivial⟩

theorem a100287 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100287 ⟨trivial, a100286, trivial⟩

theorem a100288 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2507.g100288 ⟨trivial, trivial, a100287, trivial, trivial, trivial, trivial, trivial⟩

theorem a100289 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2507.g100289 ⟨a100288, a100284, trivial, trivial⟩

theorem a100290 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100290 ⟨trivial, a100289, trivial⟩

theorem a100291 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2507.g100291 ⟨a100290, a100277, trivial⟩

theorem a100292 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2507.g100292 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100293 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2507.g100293 ⟨a100292, trivial, trivial, trivial⟩

theorem a100294 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2507.g100294 ⟨trivial, trivial, trivial, trivial⟩

theorem a100295 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100295 ⟨trivial, a100294, trivial⟩

theorem a100296 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100296 ⟨trivial, a100295, trivial⟩

theorem a100297 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2507.g100297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100298 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2507.g100298 ⟨a100297, a100296, trivial, trivial⟩

theorem a100299 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100299 ⟨trivial, a100298, trivial⟩

theorem a100300 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2507.g100300 ⟨trivial, a100299, trivial, a100293, trivial⟩

theorem a100301 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2507.g100301 ⟨trivial, trivial, trivial, trivial⟩

theorem a100302 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100302 ⟨trivial, a100301, trivial⟩

theorem a100303 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100303 ⟨trivial, a100302, trivial⟩

theorem a100304 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2507.g100304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100305 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2507.g100305 ⟨a100304, a100303, trivial, trivial⟩

theorem a100306 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100306 ⟨trivial, a100305, trivial⟩

theorem a100307 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2507.g100307 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100308 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2507.g100308 ⟨a100307, a100306, a100300, trivial⟩

theorem a100309 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2507.g100309 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100310 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2507.g100310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100311 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100311 ⟨trivial, a100310, trivial⟩

theorem a100312 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2507.g100312 ⟨trivial, a100311, trivial, trivial, trivial⟩

theorem a100313 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2507.g100313 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100314 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100314 ⟨trivial, a100313, trivial⟩

theorem a100315 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2507.g100315 ⟨trivial, a100314, trivial, a100312, trivial⟩

theorem a100316 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2507.g100316 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100317 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2507.g100317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100318 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2507.g100318 ⟨a100317, trivial, trivial, trivial⟩

theorem a100319 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2507.g100319 ⟨trivial, a100318, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
