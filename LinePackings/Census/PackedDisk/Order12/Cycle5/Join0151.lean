module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0604
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0605
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0606
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0607
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0150

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a24160 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0604.g24160 ⟨trivial, trivial, a24159, trivial⟩

theorem a24161 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0604.g24161 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24162 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0604.g24162 ⟨trivial, trivial, trivial, trivial⟩

theorem a24163 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0604.g24163 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24164 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0604.g24164 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24165 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0604.g24165 ⟨trivial, a24164, trivial⟩

theorem a24166 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0604.g24166 ⟨trivial, a24165, a24163, trivial⟩

theorem a24167 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0604.g24167 ⟨a24166, trivial⟩

theorem a24168 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0604.g24168 ⟨trivial, a24167, trivial, a24162, trivial⟩

theorem a24169 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0604.g24169 ⟨trivial, trivial, trivial, trivial⟩

theorem a24170 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0604.g24170 ⟨trivial, a24169, trivial⟩

theorem a24171 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0604.g24171 ⟨trivial, a24170, trivial, a24168, trivial⟩

theorem a24172 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0604.g24172 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24173 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0604.g24173 ⟨trivial, a24172, trivial⟩

theorem a24174 : GoodAt (mkPar 12 5) tab12 [2, 5, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0604.g24174 ⟨trivial, a24173, trivial⟩

theorem a24175 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0604.g24175 ⟨trivial, a24174, trivial, trivial, trivial⟩

theorem a24176 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0604.g24176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24177 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0604.g24177 ⟨trivial, trivial, trivial, a24176, trivial⟩

theorem a24178 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0604.g24178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24179 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 12 Block0604.g24179 ⟨trivial, trivial, a24178, a24177, trivial⟩

theorem a24180 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0604.g24180 ⟨trivial, a24179, trivial⟩

theorem a24181 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0604.g24181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24182 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0604.g24182 ⟨a24181, a24180, trivial, trivial, trivial⟩

theorem a24183 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0604.g24183 ⟨trivial, a24182, trivial⟩

theorem a24184 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0604.g24184 ⟨trivial, a24183, trivial⟩

theorem a24185 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0604.g24185 ⟨trivial, trivial, trivial⟩

theorem a24186 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0604.g24186 ⟨a24185, trivial⟩

theorem a24187 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 127 Block0604.g24187 ⟨a24186, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24188 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0604.g24188 ⟨a24187, a24184, a24175, a24171, a24161, trivial, trivial, a24160, trivial⟩

theorem a24189 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0604.g24189 ⟨a24188, a24156, trivial, trivial, a24140, trivial⟩

theorem a24190 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0604.g24190 ⟨a24189, trivial, trivial⟩

theorem a24191 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0604.g24191 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24192 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0604.g24192 ⟨a24191, trivial, trivial, trivial⟩

theorem a24193 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0604.g24193 ⟨trivial, a24192, trivial⟩

theorem a24194 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0604.g24194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24195 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0604.g24195 ⟨a24194, a24193, trivial, trivial⟩

theorem a24196 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0604.g24196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24197 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0604.g24197 ⟨a24196, a24195, trivial⟩

theorem a24198 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0604.g24198 ⟨trivial, a24197, trivial⟩

theorem a24199 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0604.g24199 ⟨trivial, trivial, trivial, trivial⟩

theorem a24200 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0605.g24200 ⟨trivial, trivial, trivial, trivial⟩

theorem a24201 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0605.g24201 ⟨trivial, trivial, a24200, trivial⟩

theorem a24202 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0605.g24202 ⟨trivial, a24201, trivial⟩

theorem a24203 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0605.g24203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24204 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 23 Block0605.g24204 ⟨a24203, a24202, trivial, a24199, trivial, trivial, trivial, trivial⟩

theorem a24205 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0605.g24205 ⟨a24204, a24198, trivial, trivial⟩

theorem a24206 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0605.g24206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24207 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0605.g24207 ⟨a24206, trivial, trivial⟩

theorem a24208 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0605.g24208 ⟨trivial, a24207, trivial⟩

theorem a24209 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0605.g24209 ⟨trivial, a24208, trivial, trivial, trivial⟩

theorem a24210 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0605.g24210 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24211 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0605.g24211 ⟨trivial, a24210, trivial⟩

theorem a24212 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0605.g24212 ⟨trivial, a24211, trivial, trivial, trivial⟩

theorem a24213 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0605.g24213 ⟨trivial, a24212, trivial⟩

theorem a24214 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0605.g24214 ⟨trivial, a24213, trivial⟩

theorem a24215 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0605.g24215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24216 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0605.g24216 ⟨a24215, a24214, trivial, trivial, trivial, trivial, trivial⟩

theorem a24217 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0605.g24217 ⟨a24216, trivial, trivial⟩

theorem a24218 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0605.g24218 ⟨trivial, a24217, trivial⟩

theorem a24219 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0605.g24219 ⟨trivial, trivial, trivial, trivial⟩

theorem a24220 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0605.g24220 ⟨trivial, trivial, a24219, trivial⟩

theorem a24221 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0605.g24221 ⟨trivial, a24220, trivial⟩

theorem a24222 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0605.g24222 ⟨trivial, a24221, trivial, trivial, trivial⟩

theorem a24223 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0605.g24223 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24224 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0605.g24224 ⟨trivial, a24223, trivial⟩

theorem a24225 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0605.g24225 ⟨trivial, a24224, trivial, trivial, trivial⟩

theorem a24226 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0605.g24226 ⟨trivial, trivial, trivial, a24225, trivial⟩

theorem a24227 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0605.g24227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24228 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0605.g24228 ⟨trivial, trivial, trivial, trivial⟩

theorem a24229 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0605.g24229 ⟨trivial, a24228, trivial⟩

theorem a24230 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0605.g24230 ⟨trivial, a24229, trivial⟩

theorem a24231 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0605.g24231 ⟨trivial, a24230, trivial, trivial⟩

theorem a24232 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0605.g24232 ⟨trivial, a24231, trivial⟩

theorem a24233 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0605.g24233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24234 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 78 Block0605.g24234 ⟨a24233, a24232, trivial, a24227, a24226, trivial, trivial, trivial, a24222, trivial⟩

theorem a24235 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0605.g24235 ⟨a24234, a24218, a24209, trivial, trivial, a24205, trivial⟩

theorem a24236 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0605.g24236 ⟨a24235, a24190, trivial⟩

theorem a24237 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0605.g24237 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24238 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0605.g24238 ⟨a24237, trivial, trivial⟩

theorem a24239 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0605.g24239 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24240 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0606.g24240 ⟨a24239, a24238, trivial⟩

theorem a24241 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0606.g24241 ⟨trivial, trivial, trivial⟩

theorem a24242 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24242 ⟨trivial, a24241, trivial⟩

theorem a24243 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0606.g24243 ⟨trivial, a24242, trivial, trivial⟩

theorem a24244 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24244 ⟨trivial, a24243, trivial⟩

theorem a24245 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24245 ⟨trivial, a24244, trivial⟩

theorem a24246 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0606.g24246 ⟨a24245, trivial⟩

theorem a24247 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0606.g24247 ⟨trivial, trivial, trivial⟩

theorem a24248 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24248 ⟨trivial, a24247, trivial⟩

theorem a24249 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0606.g24249 ⟨trivial, a24248, trivial, trivial⟩

theorem a24250 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24250 ⟨trivial, a24249, trivial⟩

theorem a24251 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0606.g24251 ⟨trivial, trivial, trivial⟩

theorem a24252 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24252 ⟨trivial, a24251, trivial⟩

theorem a24253 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0606.g24253 ⟨trivial, a24252, trivial, trivial⟩

theorem a24254 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24254 ⟨trivial, a24253, trivial⟩

theorem a24255 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24255 ⟨trivial, a24254, trivial⟩

theorem a24256 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0606.g24256 ⟨trivial, a24255, a24250, trivial⟩

theorem a24257 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0606.g24257 ⟨a24256, a24246, a24240, trivial⟩

theorem a24258 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0606.g24258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0606.g24259 ⟨a24258, trivial, trivial, trivial, trivial⟩

theorem a24260 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24260 ⟨trivial, a24259, trivial⟩

theorem a24261 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0606.g24261 ⟨trivial, trivial, trivial, trivial⟩

theorem a24262 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0606.g24262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24263 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0606.g24263 ⟨a24262, trivial, trivial, trivial, trivial, a24261, trivial⟩

theorem a24264 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0606.g24264 ⟨a24263, a24260, trivial, trivial⟩

theorem a24265 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0606.g24265 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24266 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0606.g24266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24267 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0606.g24267 ⟨a24266, trivial, trivial, trivial, trivial, a24265, trivial⟩

theorem a24268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0606.g24268 ⟨a24267, a24264, trivial⟩

theorem a24269 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0606.g24269 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24270 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24270 ⟨trivial, a24269, trivial⟩

theorem a24271 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0606.g24271 ⟨trivial, trivial, a24270, trivial⟩

theorem a24272 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0606.g24272 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24273 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0606.g24273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24274 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0606.g24274 ⟨a24273, a24272, trivial⟩

theorem a24275 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24275 ⟨trivial, a24274, trivial⟩

theorem a24276 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0606.g24276 ⟨trivial, a24275, a24271, trivial⟩

theorem a24277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0606.g24277 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24278 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0606.g24278 ⟨trivial, a24277, trivial⟩

theorem a24279 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0606.g24279 ⟨trivial, trivial, trivial, trivial⟩

theorem a24280 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0607.g24280 ⟨trivial, trivial, trivial, trivial⟩

theorem a24281 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0607.g24281 ⟨trivial, a24280, trivial⟩

theorem a24282 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0607.g24282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24283 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0607.g24283 ⟨a24282, a24281, trivial, trivial, trivial, trivial, a24279, trivial⟩

theorem a24284 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0607.g24284 ⟨a24283, a24278, trivial, trivial⟩

theorem a24285 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0607.g24285 ⟨trivial, trivial, trivial, trivial⟩

theorem a24286 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0607.g24286 ⟨trivial, a24285, trivial⟩

theorem a24287 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0607.g24287 ⟨trivial, a24286, trivial, trivial, trivial⟩

theorem a24288 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0607.g24288 ⟨trivial, trivial, trivial, trivial⟩

theorem a24289 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0607.g24289 ⟨trivial, a24288, trivial⟩

theorem a24290 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0607.g24290 ⟨trivial, a24289, trivial, trivial, trivial⟩

theorem a24291 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0607.g24291 ⟨trivial, a24290, trivial⟩

theorem a24292 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0607.g24292 ⟨trivial, a24291, trivial, trivial, trivial, a24287, trivial⟩

theorem a24293 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0607.g24293 ⟨a24292, a24284, trivial⟩

theorem a24294 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0607.g24294 ⟨trivial, a24293, trivial⟩

theorem a24295 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0607.g24295 ⟨trivial, trivial, trivial, trivial⟩

theorem a24296 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0607.g24296 ⟨trivial, trivial, a24295, trivial⟩

theorem a24297 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0607.g24297 ⟨trivial, trivial, trivial, trivial⟩

theorem a24298 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0607.g24298 ⟨trivial, trivial, trivial, trivial⟩

theorem a24299 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0607.g24299 ⟨trivial, trivial, a24298, trivial⟩

theorem a24300 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0607.g24300 ⟨trivial, trivial, trivial, trivial⟩

theorem a24301 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0607.g24301 ⟨trivial, a24300, trivial⟩

theorem a24302 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0607.g24302 ⟨trivial, a24301, a24299, trivial⟩

theorem a24303 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0607.g24303 ⟨trivial, trivial, trivial, trivial⟩

theorem a24304 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0607.g24304 ⟨trivial, a24303, trivial⟩

theorem a24305 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0607.g24305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24306 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0607.g24306 ⟨a24305, a24304, trivial, trivial, trivial⟩

theorem a24307 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0607.g24307 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24308 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0607.g24308 ⟨trivial, a24307, trivial⟩

theorem a24309 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0607.g24309 ⟨trivial, a24308, a24306, trivial⟩

theorem a24310 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0607.g24310 ⟨trivial, a24309, trivial⟩

theorem a24311 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0607.g24311 ⟨trivial, trivial, trivial, trivial⟩

theorem a24312 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0607.g24312 ⟨a24311, trivial⟩

theorem a24313 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 63 Block0607.g24313 ⟨a24312, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24314 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0607.g24314 ⟨a24313, a24310, trivial, a24302, a24297, trivial, trivial, a24296, trivial⟩

theorem a24315 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0607.g24315 ⟨a24314, a24294, a24276, trivial, trivial, a24268, trivial⟩

theorem a24316 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0607.g24316 ⟨a24315, trivial, trivial⟩

theorem a24317 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0607.g24317 ⟨trivial, trivial, trivial, trivial⟩

theorem a24318 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0607.g24318 ⟨trivial, trivial, trivial, trivial, trivial, a24317, trivial⟩

theorem a24319 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0607.g24319 ⟨a24318, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
