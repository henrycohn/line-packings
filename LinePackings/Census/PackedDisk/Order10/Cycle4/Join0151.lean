module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0604
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0605
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0606
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0607
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0150

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a24160 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0604.g24160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24159, trivial⟩

theorem a24161 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0604.g24161 ⟨a24160, a24158, trivial, trivial, trivial, trivial⟩

theorem a24162 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0604.g24162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24163 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0604.g24163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24164 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24164 ⟨trivial, a24163, trivial⟩

theorem a24165 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0604.g24165 ⟨trivial, a24164, trivial, trivial, trivial, trivial, a24162, trivial⟩

theorem a24166 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0604.g24166 ⟨a24165, trivial, a24161, trivial⟩

theorem a24167 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24167 ⟨trivial, a24166, trivial⟩

theorem a24168 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0604.g24168 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24169 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0604.g24169 ⟨trivial, trivial, a24168, trivial⟩

theorem a24170 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0604.g24170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24171 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0604.g24171 ⟨trivial, trivial, trivial, trivial⟩

theorem a24172 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0604.g24172 ⟨trivial, trivial, a24171, trivial⟩

theorem a24173 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0604.g24173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24174 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0604.g24174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24175 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24175 ⟨trivial, a24174, trivial⟩

theorem a24176 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0604.g24176 ⟨trivial, a24175, trivial, a24173, trivial⟩

theorem a24177 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24177 ⟨trivial, a24176, trivial⟩

theorem a24178 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0604.g24178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24179 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block0604.g24179 ⟨a24178, a24177, a24172, a24170, a24169, trivial⟩

theorem a24180 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0604.g24180 ⟨a24179, a24167, a24156, a24151, trivial⟩

theorem a24181 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0604.g24181 ⟨a24180, a24146, trivial⟩

theorem a24182 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0604.g24182 ⟨trivial, trivial, trivial⟩

theorem a24183 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0604.g24183 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24184 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0604.g24184 ⟨a24183, trivial, trivial, trivial, a24182, trivial⟩

theorem a24185 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0604.g24185 ⟨a24184, trivial, trivial, trivial, trivial⟩

theorem a24186 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0604.g24186 ⟨trivial, trivial, trivial⟩

theorem a24187 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24187 ⟨trivial, a24186, trivial⟩

theorem a24188 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0604.g24188 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24189 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0604.g24189 ⟨a24188, a24187, trivial, trivial, trivial, trivial⟩

theorem a24190 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0604.g24190 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24191 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24191 ⟨trivial, a24190, trivial⟩

theorem a24192 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0604.g24192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24193 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0604.g24193 ⟨trivial, trivial, trivial, trivial, trivial, a24192, trivial⟩

theorem a24194 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0604.g24194 ⟨a24193, a24191, trivial, trivial, trivial, a24189, trivial⟩

theorem a24195 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0604.g24195 ⟨a24194, trivial, a24185, trivial⟩

theorem a24196 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24196 ⟨trivial, a24195, trivial⟩

theorem a24197 : GoodAt (mkPar 10 4) tab10 [1, 1, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0604.g24197 ⟨trivial, trivial, trivial⟩

theorem a24198 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0604.g24198 ⟨trivial, a24197, trivial, trivial⟩

theorem a24199 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0604.g24199 ⟨a24198, a24196, trivial⟩

theorem a24200 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0605.g24200 ⟨trivial, trivial, trivial⟩

theorem a24201 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0605.g24201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24202 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0605.g24202 ⟨a24201, trivial⟩

theorem a24203 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0605.g24203 ⟨trivial, trivial, trivial, trivial, trivial, a24202, trivial⟩

theorem a24204 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block0605.g24204 ⟨a24203, trivial, a24200, trivial, trivial⟩

theorem a24205 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0605.g24205 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24206 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0605.g24206 ⟨trivial, trivial, trivial⟩

theorem a24207 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0605.g24207 ⟨trivial, a24206, trivial, trivial, trivial, a24205, trivial⟩

theorem a24208 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0605.g24208 ⟨a24207, trivial, trivial, a24204, trivial⟩

theorem a24209 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0605.g24209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24210 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0605.g24210 ⟨a24209, trivial, trivial, trivial, trivial, trivial⟩

theorem a24211 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0605.g24211 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24212 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24212 ⟨trivial, a24211, trivial⟩

theorem a24213 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0605.g24213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24214 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0605.g24214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24213, trivial⟩

theorem a24215 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0605.g24215 ⟨a24214, a24212, trivial, a24210, trivial⟩

theorem a24216 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24216 ⟨trivial, a24215, trivial⟩

theorem a24217 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24217 ⟨trivial, a24216, trivial⟩

theorem a24218 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0605.g24218 ⟨trivial, trivial, trivial⟩

theorem a24219 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24219 ⟨trivial, a24218, trivial⟩

theorem a24220 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0605.g24220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24221 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0605.g24221 ⟨a24220, a24219, trivial, trivial, trivial, trivial⟩

theorem a24222 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0605.g24222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24223 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0605.g24223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24222, trivial⟩

theorem a24224 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0605.g24224 ⟨a24223, trivial, a24221, trivial⟩

theorem a24225 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24225 ⟨trivial, a24224, trivial⟩

theorem a24226 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0605.g24226 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24227 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0605.g24227 ⟨trivial, trivial, trivial, trivial, a24226, trivial⟩

theorem a24228 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0605.g24228 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24229 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24229 ⟨trivial, a24228, trivial⟩

theorem a24230 : GoodAt (mkPar 10 4) tab10 [4, 6, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24230 ⟨trivial, a24229, trivial⟩

theorem a24231 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0605.g24231 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24232 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0605.g24232 ⟨trivial, trivial, trivial, a24231, trivial⟩

theorem a24233 : GoodAt (mkPar 10 4) tab10 [5, 6, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24233 ⟨trivial, a24232, trivial⟩

theorem a24234 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0605.g24234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24235 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0605.g24235 ⟨a24234, a24233, a24230, trivial, trivial, trivial, a24227, trivial⟩

theorem a24236 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0605.g24236 ⟨a24235, a24225, a24217, trivial, trivial, trivial, a24208, trivial⟩

theorem a24237 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0605.g24237 ⟨a24236, a24199, trivial, trivial⟩

theorem a24238 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0605.g24238 ⟨trivial, trivial, trivial, trivial⟩

theorem a24239 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24239 ⟨trivial, a24238, trivial⟩

theorem a24240 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24240 ⟨trivial, a24239, trivial⟩

theorem a24241 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0606.g24241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24242 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0606.g24242 ⟨a24241, a24240, trivial, trivial⟩

theorem a24243 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24243 ⟨trivial, a24242, trivial⟩

theorem a24244 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0606.g24244 ⟨a24243, a24237, trivial⟩

theorem a24245 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0606.g24245 ⟨trivial, trivial, trivial, trivial⟩

theorem a24246 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24246 ⟨trivial, a24245, trivial⟩

theorem a24247 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0606.g24247 ⟨trivial, a24246, trivial, trivial, trivial⟩

theorem a24248 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0606.g24248 ⟨trivial, trivial, trivial⟩

theorem a24249 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0606.g24249 ⟨trivial, a24248, a24247, trivial⟩

theorem a24250 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0606.g24250 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24251 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0606.g24251 ⟨trivial, trivial, trivial, a24250, trivial⟩

theorem a24252 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0606.g24252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24253 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0606.g24253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24254 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0606.g24254 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24255 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0606.g24255 ⟨trivial, trivial, a24254, trivial⟩

theorem a24256 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24256 ⟨trivial, a24255, trivial⟩

theorem a24257 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0606.g24257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24258 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0606.g24258 ⟨a24257, a24256, a24253, a24252, trivial, trivial, trivial, a24251, trivial⟩

theorem a24259 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0606.g24259 ⟨a24258, a24249, trivial, trivial⟩

theorem a24260 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0606.g24260 ⟨trivial, trivial, trivial⟩

theorem a24261 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24261 ⟨trivial, a24260, trivial⟩

theorem a24262 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0606.g24262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24263 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0606.g24263 ⟨a24262, a24261, trivial, trivial⟩

theorem a24264 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0606.g24264 ⟨trivial, trivial, a24263, trivial⟩

theorem a24265 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0606.g24265 ⟨trivial, trivial, trivial, trivial⟩

theorem a24266 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0606.g24266 ⟨trivial, trivial, trivial, trivial⟩

theorem a24267 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24267 ⟨trivial, a24266, trivial⟩

theorem a24268 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0606.g24268 ⟨trivial, a24267, a24265, trivial⟩

theorem a24269 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0606.g24269 ⟨trivial, trivial, trivial, trivial⟩

theorem a24270 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0606.g24270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24269, trivial⟩

theorem a24271 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0606.g24271 ⟨a24270, trivial, trivial, trivial, trivial⟩

theorem a24272 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0606.g24272 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24273 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0606.g24273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24272, trivial⟩

theorem a24274 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0606.g24274 ⟨a24273, trivial, a24271, trivial⟩

theorem a24275 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24275 ⟨trivial, a24274, trivial⟩

theorem a24276 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0606.g24276 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24277 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0606.g24277 ⟨trivial, trivial, trivial, trivial⟩

theorem a24278 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0606.g24278 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24279 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0606.g24279 ⟨trivial, trivial, trivial, a24278, trivial⟩

theorem a24280 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24280 ⟨trivial, a24279, trivial⟩

theorem a24281 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0607.g24281 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24282 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block0607.g24282 ⟨a24281, a24280, trivial, a24277, trivial, trivial, trivial, a24276, trivial⟩

theorem a24283 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0607.g24283 ⟨a24282, a24275, a24268, trivial, trivial⟩

theorem a24284 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0607.g24284 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24285 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24285 ⟨trivial, a24284, trivial⟩

theorem a24286 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0607.g24286 ⟨a24285, a24283, trivial⟩

theorem a24287 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0607.g24287 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24288 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0607.g24288 ⟨trivial, trivial, a24287, trivial⟩

theorem a24289 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24289 ⟨trivial, a24288, trivial⟩

theorem a24290 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0607.g24290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24291 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0607.g24291 ⟨a24290, a24289, trivial, trivial, trivial⟩

theorem a24292 : GoodAt (mkPar 10 4) tab10 [2, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0607.g24292 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24293 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0607.g24293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24294 : GoodAt (mkPar 10 4) tab10 [3, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0607.g24294 ⟨trivial, trivial, a24293, trivial⟩

theorem a24295 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0607.g24295 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24296 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0607.g24296 ⟨trivial, trivial, trivial, a24295, trivial⟩

theorem a24297 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24297 ⟨trivial, a24296, trivial⟩

theorem a24298 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0607.g24298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24299 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0607.g24299 ⟨a24298, a24297, trivial, trivial, trivial, trivial⟩

theorem a24300 : GoodAt (mkPar 10 4) tab10 [4, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24300 ⟨trivial, a24299, trivial⟩

theorem a24301 : GoodAt (mkPar 10 4) tab10 [5, 4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0607.g24301 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24302 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0607.g24302 ⟨a24301, a24300, a24294, a24292, trivial, a24291, trivial⟩

theorem a24303 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0607.g24303 ⟨a24302, a24286, a24264, trivial, a24259, trivial⟩

theorem a24304 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0607.g24304 ⟨a24303, a24244, a24181, trivial⟩

theorem a24305 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0607.g24305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24306 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0607.g24306 ⟨a24305, trivial, trivial⟩

theorem a24307 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0607.g24307 ⟨trivial, trivial, trivial, trivial⟩

theorem a24308 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24308 ⟨trivial, a24307, trivial⟩

theorem a24309 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24309 ⟨trivial, a24308, trivial⟩

theorem a24310 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0607.g24310 ⟨trivial, trivial, trivial⟩

theorem a24311 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0607.g24311 ⟨a24310, trivial⟩

theorem a24312 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0607.g24312 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24313 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0607.g24313 ⟨a24312, a24311, a24309, trivial, a24306, trivial⟩

theorem a24314 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0607.g24314 ⟨a24313, trivial, trivial⟩

theorem a24315 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0607.g24315 ⟨trivial, trivial, trivial⟩

theorem a24316 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24316 ⟨trivial, a24315, trivial⟩

theorem a24317 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0607.g24317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24318 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0607.g24318 ⟨a24317, a24316, trivial, trivial⟩

theorem a24319 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0607.g24319 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
