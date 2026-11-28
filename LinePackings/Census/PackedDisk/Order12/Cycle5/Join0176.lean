module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0704
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0705
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0706
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0707
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0172
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0174
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0175

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a28160 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0704.g28160 ⟨trivial, a28159, trivial⟩

theorem a28161 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0704.g28161 ⟨a28160, a28156, trivial⟩

theorem a28162 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0704.g28162 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28163 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0704.g28163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28164 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0704.g28164 ⟨trivial, trivial, trivial, trivial⟩

theorem a28165 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0704.g28165 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28166 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0704.g28166 ⟨trivial, trivial, trivial, trivial⟩

theorem a28167 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0704.g28167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28168 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 9 Block0704.g28168 ⟨a28167, trivial, a28166, a28165, trivial, trivial⟩

theorem a28169 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0704.g28169 ⟨trivial, a28168, trivial⟩

theorem a28170 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0704.g28170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28171 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 1 Block0704.g28171 ⟨a28170, a28169, a28164, a28163, a28162, trivial, trivial⟩

theorem a28172 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0704.g28172 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28173 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0704.g28173 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28174 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0704.g28174 ⟨trivial, trivial, a28173, trivial⟩

theorem a28175 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0704.g28175 ⟨trivial, trivial, trivial⟩

theorem a28176 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0704.g28176 ⟨trivial, a28175, trivial, trivial⟩

theorem a28177 : GoodAt (mkPar 12 5) tab12 [5, 0, 4, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0704.g28177 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28178 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 23 Block0704.g28178 ⟨a28177, trivial, a28176, trivial, trivial, trivial, trivial⟩

theorem a28179 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0704.g28179 ⟨trivial, a28178, trivial⟩

theorem a28180 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0704.g28180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28181 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 3 Block0704.g28181 ⟨a28180, a28179, a28174, a28172, trivial, trivial, trivial⟩

theorem a28182 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0704.g28182 ⟨trivial, a28181, trivial⟩

theorem a28183 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0704.g28183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28184 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0704.g28184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28185 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0704.g28185 ⟨a28184, trivial⟩

theorem a28186 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 62 Block0704.g28186 ⟨a28185, trivial, trivial, trivial, trivial, trivial, a28183, trivial⟩

theorem a28187 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0704.g28187 ⟨a28186, a28182, trivial, trivial, trivial, trivial, trivial, a28171, trivial⟩

theorem a28188 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0704.g28188 ⟨a28187, a28161, a28109, trivial, trivial, trivial, a28107, trivial⟩

theorem a28189 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0704.g28189 ⟨a28188, a28052, trivial, trivial, a27865, trivial⟩

theorem a28190 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0704.g28190 ⟨a28189, a27535, trivial⟩

theorem a28191 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0704.g28191 ⟨a28190, trivial⟩

theorem a28192 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0704.g28192 ⟨trivial, trivial, trivial⟩

theorem a28193 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0704.g28193 ⟨trivial, trivial, trivial, trivial⟩

theorem a28194 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0704.g28194 ⟨a28193, trivial, trivial⟩

theorem a28195 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0704.g28195 ⟨trivial, trivial, trivial, trivial⟩

theorem a28196 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0704.g28196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28197 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0704.g28197 ⟨a28196, a28195, trivial, trivial⟩

theorem a28198 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0704.g28198 ⟨trivial, a28197, trivial⟩

theorem a28199 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0704.g28199 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28200 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28200 ⟨trivial, a28199, trivial⟩

theorem a28201 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0705.g28201 ⟨trivial, a28200, trivial, trivial, trivial, trivial, trivial⟩

theorem a28202 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0705.g28202 ⟨a28201, a28198, trivial, trivial, trivial, trivial⟩

theorem a28203 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0705.g28203 ⟨a28202, a28194, a28192, trivial⟩

theorem a28204 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0705.g28204 ⟨trivial, trivial, trivial⟩

theorem a28205 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0705.g28205 ⟨trivial, trivial, trivial, trivial⟩

theorem a28206 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28206 ⟨trivial, a28205, trivial⟩

theorem a28207 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28207 ⟨trivial, a28206, trivial⟩

theorem a28208 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0705.g28208 ⟨trivial, trivial, trivial⟩

theorem a28209 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28209 ⟨trivial, a28208, trivial⟩

theorem a28210 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28210 ⟨trivial, a28209, trivial⟩

theorem a28211 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0705.g28211 ⟨trivial, trivial, trivial, trivial⟩

theorem a28212 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0705.g28212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a28211, trivial⟩

theorem a28213 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0705.g28213 ⟨a28212, a28210, trivial, trivial, trivial, a28207, trivial⟩

theorem a28214 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0705.g28214 ⟨a28213, a28204, trivial, trivial⟩

theorem a28215 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0705.g28215 ⟨trivial, trivial, trivial⟩

theorem a28216 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28216 ⟨trivial, a28215, trivial⟩

theorem a28217 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28217 ⟨trivial, a28216, trivial⟩

theorem a28218 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0705.g28218 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28219 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0705.g28219 ⟨a28218, trivial, trivial, trivial⟩

theorem a28220 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0705.g28220 ⟨trivial, trivial, trivial⟩

theorem a28221 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28221 ⟨trivial, a28220, trivial⟩

theorem a28222 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0705.g28222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28223 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0705.g28223 ⟨a28222, a28221, trivial, trivial, trivial, a28219, trivial⟩

theorem a28224 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0705.g28224 ⟨a28223, a28217, trivial, trivial⟩

theorem a28225 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28225 ⟨trivial, a28224, trivial⟩

theorem a28226 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0705.g28226 ⟨trivial, trivial, trivial, trivial⟩

theorem a28227 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0705.g28227 ⟨a28226, a28225, trivial⟩

theorem a28228 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0705.g28228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28229 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28229 ⟨trivial, a28228, trivial⟩

theorem a28230 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0705.g28230 ⟨trivial, trivial, trivial, trivial⟩

theorem a28231 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28231 ⟨trivial, a28230, trivial⟩

theorem a28232 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28232 ⟨trivial, a28231, trivial⟩

theorem a28233 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28233 ⟨trivial, a28232, trivial⟩

theorem a28234 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0705.g28234 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28235 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28235 ⟨trivial, a28234, trivial⟩

theorem a28236 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0705.g28236 ⟨trivial, trivial, a28235, trivial⟩

theorem a28237 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0705.g28237 ⟨trivial, trivial, trivial, trivial⟩

theorem a28238 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0705.g28238 ⟨trivial, a28237, trivial⟩

theorem a28239 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0705.g28239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28240 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0706.g28240 ⟨a28239, a28238, trivial, trivial, trivial, trivial, trivial, a28236, trivial⟩

theorem a28241 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0706.g28241 ⟨a28240, a28233, a28229, trivial, trivial⟩

theorem a28242 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0706.g28242 ⟨trivial, trivial, trivial⟩

theorem a28243 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0706.g28243 ⟨trivial, a28242, trivial⟩

theorem a28244 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0706.g28244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28245 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0706.g28245 ⟨a28244, a28243, trivial, trivial, trivial⟩

theorem a28246 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0706.g28246 ⟨trivial, a28245, trivial⟩

theorem a28247 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0706.g28247 ⟨trivial, a28246, trivial⟩

theorem a28248 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0706.g28248 ⟨trivial, trivial, trivial, trivial⟩

theorem a28249 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0706.g28249 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28250 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0706.g28250 ⟨a28249, a28248, trivial, trivial⟩

theorem a28251 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0706.g28251 ⟨trivial, a28250, trivial⟩

theorem a28252 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0706.g28252 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28253 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0706.g28253 ⟨trivial, trivial, trivial⟩

theorem a28254 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0706.g28254 ⟨trivial, a28253, trivial⟩

theorem a28255 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0706.g28255 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28256 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0706.g28256 ⟨trivial, a28255, trivial⟩

theorem a28257 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 158 Block0706.g28257 ⟨trivial, a28256, a28254, trivial, trivial, trivial, trivial, a28252, trivial⟩

theorem a28258 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0706.g28258 ⟨a28257, a28251, a28247, trivial, trivial, trivial, a28241, trivial⟩

theorem a28259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0706.g28259 ⟨a28258, a28227, a28214, trivial⟩

theorem a28260 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0706.g28260 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28261 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0706.g28261 ⟨a28260, trivial, trivial, trivial⟩

theorem a28262 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0706.g28262 ⟨trivial, a28261, trivial⟩

theorem a28263 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0706.g28263 ⟨a28262, a28259, trivial⟩

theorem a28264 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0706.g28264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28265 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0706.g28265 ⟨a28264, trivial, trivial, trivial⟩

theorem a28266 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0706.g28266 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28267 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0706.g28267 ⟨trivial, trivial, a28266, trivial⟩

theorem a28268 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0706.g28268 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28269 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0706.g28269 ⟨trivial, trivial, trivial, trivial⟩

theorem a28270 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0706.g28270 ⟨trivial, trivial, trivial⟩

theorem a28271 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 174 Block0706.g28271 ⟨trivial, a28270, trivial, a28269, trivial, trivial, trivial, a28268, trivial⟩

theorem a28272 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0706.g28272 ⟨a28271, a28267, a28265, trivial⟩

theorem a28273 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0706.g28273 ⟨trivial, trivial, trivial⟩

theorem a28274 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0706.g28274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28275 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0706.g28275 ⟨a28274, trivial, trivial, trivial⟩

theorem a28276 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0706.g28276 ⟨trivial, trivial, trivial, trivial⟩

theorem a28277 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0706.g28277 ⟨trivial, trivial, trivial⟩

theorem a28278 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0706.g28278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28279 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0706.g28279 ⟨a28278, a28277, trivial, trivial⟩

theorem a28280 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28280 ⟨trivial, a28279, trivial⟩

theorem a28281 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0707.g28281 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28282 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0707.g28282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28283 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28283 ⟨trivial, a28282, trivial⟩

theorem a28284 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0707.g28284 ⟨trivial, a28283, trivial, trivial, trivial, trivial, trivial, a28281, trivial⟩

theorem a28285 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0707.g28285 ⟨a28284, a28280, a28276, a28275, trivial⟩

theorem a28286 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28286 ⟨trivial, a28285, trivial⟩

theorem a28287 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0707.g28287 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28288 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0707.g28288 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28289 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28289 ⟨trivial, a28288, trivial⟩

theorem a28290 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0707.g28290 ⟨trivial, a28289, trivial, trivial, trivial, trivial, a28287, trivial⟩

theorem a28291 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0707.g28291 ⟨a28290, a28286, a28273, trivial, trivial, a28272, trivial⟩

theorem a28292 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0707.g28292 ⟨a28291, a28263, a28203, trivial⟩

theorem a28293 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0707.g28293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28294 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0707.g28294 ⟨a28293, trivial, trivial, trivial⟩

theorem a28295 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0707.g28295 ⟨trivial, trivial, trivial, trivial⟩

theorem a28296 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28296 ⟨trivial, a28295, trivial⟩

theorem a28297 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0707.g28297 ⟨trivial, a28296, trivial, trivial⟩

theorem a28298 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0707.g28298 ⟨trivial, trivial, trivial, trivial⟩

theorem a28299 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0707.g28299 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28300 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28300 ⟨trivial, a28299, trivial⟩

theorem a28301 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0707.g28301 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28302 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0707.g28302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a28301, trivial⟩

theorem a28303 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0707.g28303 ⟨a28302, a28300, a28298, trivial⟩

theorem a28304 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28304 ⟨trivial, a28303, trivial⟩

theorem a28305 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0707.g28305 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28306 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28306 ⟨trivial, a28305, trivial⟩

theorem a28307 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0707.g28307 ⟨trivial, a28306, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28308 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0707.g28308 ⟨a28307, a28304, a28297, a28294, trivial⟩

theorem a28309 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0707.g28309 ⟨trivial, trivial, trivial, trivial⟩

theorem a28310 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28310 ⟨trivial, a28309, trivial⟩

theorem a28311 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0707.g28311 ⟨trivial, a28310, trivial, trivial, trivial⟩

theorem a28312 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0707.g28312 ⟨trivial, trivial, trivial⟩

theorem a28313 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0707.g28313 ⟨trivial, trivial, trivial, trivial⟩

theorem a28314 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28314 ⟨trivial, a28313, trivial⟩

theorem a28315 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0707.g28315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28316 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0707.g28316 ⟨a28315, a28314, a28312, trivial, trivial⟩

theorem a28317 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28317 ⟨trivial, a28316, trivial⟩

theorem a28318 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0707.g28318 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28319 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 1, 0, 1, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0707.g28319 ⟨trivial, a28318, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
