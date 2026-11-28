module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0604
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0605
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0606
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0607
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0150

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a24160 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24160 ⟨trivial, a24159, trivial⟩

theorem a24161 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0604.g24161 ⟨trivial, a24160, trivial, a24158, trivial⟩

theorem a24162 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0604.g24162 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24163 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0604.g24163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24164 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24164 ⟨trivial, a24163, trivial⟩

theorem a24165 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0604.g24165 ⟨trivial, a24164, trivial, trivial, a24162, trivial⟩

theorem a24166 : GoodAt (mkPar 11 4) tab11 [5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24166 ⟨trivial, a24165, trivial⟩

theorem a24167 : GoodAt (mkPar 11 4) tab11 [6, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0604.g24167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24168 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0604.g24168 ⟨a24167, a24166, trivial, trivial, trivial, trivial, a24161, trivial⟩

theorem a24169 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0604.g24169 ⟨a24168, a24156, trivial, a24142, trivial, trivial, a24139, trivial⟩

theorem a24170 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0604.g24170 ⟨a24169, a24119, a24073, a24072, trivial, a24068, trivial⟩

theorem a24171 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0604.g24171 ⟨a24170, a24009, trivial, trivial⟩

theorem a24172 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0604.g24172 ⟨trivial, trivial, trivial, trivial⟩

theorem a24173 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0604.g24173 ⟨trivial, trivial, trivial, trivial⟩

theorem a24174 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0604.g24174 ⟨a24173, a24172, trivial⟩

theorem a24175 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0604.g24175 ⟨trivial, trivial, trivial, trivial⟩

theorem a24176 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0604.g24176 ⟨a24175, a24174, trivial⟩

theorem a24177 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24177 ⟨trivial, a24176, trivial⟩

theorem a24178 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0604.g24178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24179 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24179 ⟨trivial, a24178, trivial⟩

theorem a24180 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24180 ⟨trivial, a24179, trivial⟩

theorem a24181 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0604.g24181 ⟨trivial, trivial, trivial⟩

theorem a24182 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0604.g24182 ⟨trivial, trivial, a24181, trivial⟩

theorem a24183 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24183 ⟨trivial, a24182, trivial⟩

theorem a24184 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0604.g24184 ⟨trivial, trivial, trivial, trivial⟩

theorem a24185 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0604.g24185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24184, trivial⟩

theorem a24186 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0604.g24186 ⟨a24185, a24183, trivial, trivial, trivial, a24180, trivial⟩

theorem a24187 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0604.g24187 ⟨a24186, a24177, trivial, trivial⟩

theorem a24188 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0604.g24188 ⟨trivial, trivial, trivial, trivial⟩

theorem a24189 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24189 ⟨trivial, a24188, trivial⟩

theorem a24190 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0604.g24190 ⟨a24189, a24187, trivial⟩

theorem a24191 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0604.g24191 ⟨a24190, a24171, trivial⟩

theorem a24192 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0604.g24192 ⟨trivial, trivial, trivial⟩

theorem a24193 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0604.g24193 ⟨trivial, trivial, trivial, trivial, a24192, trivial⟩

theorem a24194 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0604.g24194 ⟨a24193, trivial, trivial, trivial⟩

theorem a24195 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24195 ⟨trivial, a24194, trivial⟩

theorem a24196 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0604.g24196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24197 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0604.g24197 ⟨a24196, trivial, trivial, trivial, trivial⟩

theorem a24198 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0604.g24198 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24199 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0604.g24199 ⟨trivial, a24198, trivial⟩

theorem a24200 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0605.g24200 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24201 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0605.g24201 ⟨a24200, a24199, trivial, trivial, a24197, trivial⟩

theorem a24202 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0605.g24202 ⟨a24201, a24195, trivial, trivial⟩

theorem a24203 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0605.g24203 ⟨trivial, trivial, trivial, trivial⟩

theorem a24204 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24204 ⟨trivial, a24203, trivial⟩

theorem a24205 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0605.g24205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24206 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0605.g24206 ⟨a24205, a24204, trivial, trivial⟩

theorem a24207 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24207 ⟨trivial, a24206, trivial⟩

theorem a24208 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0605.g24208 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24209 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0605.g24209 ⟨trivial, trivial, trivial, trivial, trivial, a24208, trivial⟩

theorem a24210 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0605.g24210 ⟨a24209, a24207, trivial, trivial, trivial⟩

theorem a24211 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0605.g24211 ⟨a24210, a24202, trivial⟩

theorem a24212 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0605.g24212 ⟨trivial, trivial, trivial⟩

theorem a24213 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0605.g24213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24214 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0605.g24214 ⟨a24213, trivial, a24212, trivial⟩

theorem a24215 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0605.g24215 ⟨a24214, a24211, trivial⟩

theorem a24216 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0605.g24216 ⟨trivial, trivial, trivial⟩

theorem a24217 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0605.g24217 ⟨a24216, a24215, trivial⟩

theorem a24218 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0605.g24218 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24219 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0605.g24219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24220 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0605.g24220 ⟨a24219, trivial, trivial, trivial, trivial, trivial⟩

theorem a24221 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24221 ⟨trivial, a24220, trivial⟩

theorem a24222 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0605.g24222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24223 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0605.g24223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24224 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24224 ⟨trivial, a24223, trivial⟩

theorem a24225 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0605.g24225 ⟨trivial, a24224, trivial, trivial, trivial, trivial, a24222, trivial⟩

theorem a24226 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0605.g24226 ⟨a24225, a24221, a24218, trivial, trivial⟩

theorem a24227 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0605.g24227 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24228 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0605.g24228 ⟨a24227, a24226, trivial⟩

theorem a24229 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0605.g24229 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24230 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0605.g24230 ⟨a24229, a24228, trivial⟩

theorem a24231 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0605.g24231 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24232 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0605.g24232 ⟨a24231, trivial, trivial, trivial, trivial, trivial⟩

theorem a24233 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0605.g24233 ⟨trivial, a24232, trivial⟩

theorem a24234 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0605.g24234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24235 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0605.g24235 ⟨trivial, trivial, trivial, trivial, trivial, a24234, trivial⟩

theorem a24236 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0605.g24236 ⟨a24235, a24233, trivial, trivial, trivial⟩

theorem a24237 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0605.g24237 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24238 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0605.g24238 ⟨a24237, a24236, trivial⟩

theorem a24239 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0605.g24239 ⟨trivial, trivial, trivial⟩

theorem a24240 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24240 ⟨trivial, a24239, trivial⟩

theorem a24241 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0606.g24241 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24242 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0606.g24242 ⟨a24241, a24240, a24238, trivial⟩

theorem a24243 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24243 ⟨trivial, a24242, trivial⟩

theorem a24244 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0606.g24244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24245 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24245 ⟨trivial, a24244, trivial⟩

theorem a24246 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0606.g24246 ⟨trivial, a24245, trivial, trivial, trivial, trivial⟩

theorem a24247 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24247 ⟨trivial, a24246, trivial⟩

theorem a24248 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0606.g24248 ⟨trivial, trivial, a24247, trivial⟩

theorem a24249 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0606.g24249 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24250 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0606.g24250 ⟨trivial, trivial, a24249, trivial⟩

theorem a24251 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0606.g24251 ⟨trivial, trivial, trivial, a24250, trivial⟩

theorem a24252 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24252 ⟨trivial, a24251, trivial⟩

theorem a24253 : GoodAt (mkPar 11 4) tab11 [8, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0606.g24253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24254 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 9 126 Block0606.g24254 ⟨a24253, a24252, trivial, trivial, trivial, trivial, trivial, trivial, a24248, trivial⟩

theorem a24255 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0606.g24255 ⟨a24254, a24243, trivial, trivial, trivial, trivial, a24230, trivial⟩

theorem a24256 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0606.g24256 ⟨a24255, a24217, trivial, trivial⟩

theorem a24257 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0606.g24257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24258 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0606.g24258 ⟨a24257, trivial⟩

theorem a24259 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0606.g24259 ⟨a24258, trivial⟩

theorem a24260 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0606.g24260 ⟨trivial, trivial, trivial⟩

theorem a24261 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0606.g24261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24262 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0606.g24262 ⟨a24261, a24260, trivial, trivial, trivial⟩

theorem a24263 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0606.g24263 ⟨a24262, trivial⟩

theorem a24264 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24264 ⟨trivial, a24263, trivial⟩

theorem a24265 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0606.g24265 ⟨a24264, a24259, trivial⟩

theorem a24266 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0606.g24266 ⟨trivial, trivial, trivial⟩

theorem a24267 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0606.g24267 ⟨trivial, trivial, trivial, trivial⟩

theorem a24268 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0606.g24268 ⟨a24267, a24266, trivial⟩

theorem a24269 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0606.g24269 ⟨trivial, trivial, a24268, trivial⟩

theorem a24270 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0606.g24270 ⟨trivial, trivial, trivial, trivial⟩

theorem a24271 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24271 ⟨trivial, a24270, trivial⟩

theorem a24272 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0606.g24272 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24273 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0606.g24273 ⟨trivial, trivial, trivial, a24272, trivial⟩

theorem a24274 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0606.g24274 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24275 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0606.g24275 ⟨a24274, trivial, trivial, trivial, a24273, trivial⟩

theorem a24276 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0606.g24276 ⟨a24275, a24271, trivial, trivial, trivial⟩

theorem a24277 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0606.g24277 ⟨trivial, trivial, trivial, trivial⟩

theorem a24278 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0606.g24278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24279 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0606.g24279 ⟨trivial, a24278, trivial⟩

theorem a24280 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0607.g24280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24281 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0607.g24281 ⟨trivial, trivial, trivial, trivial, trivial, a24280, trivial⟩

theorem a24282 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0607.g24282 ⟨a24281, a24279, a24277, trivial, trivial⟩

theorem a24283 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0607.g24283 ⟨a24282, a24276, trivial⟩

theorem a24284 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0607.g24284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24285 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0607.g24285 ⟨a24284, trivial, trivial, trivial, trivial⟩

theorem a24286 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0607.g24286 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24287 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24287 ⟨trivial, a24286, trivial⟩

theorem a24288 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0607.g24288 ⟨trivial, a24287, trivial, trivial, trivial, trivial, trivial⟩

theorem a24289 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0607.g24289 ⟨a24288, a24285, trivial⟩

theorem a24290 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0607.g24290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24291 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0607.g24291 ⟨a24290, trivial, trivial, trivial⟩

theorem a24292 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24292 ⟨trivial, a24291, trivial⟩

theorem a24293 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0607.g24293 ⟨trivial, trivial, trivial, trivial⟩

theorem a24294 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0607.g24294 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24295 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24295 ⟨trivial, a24294, trivial⟩

theorem a24296 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0607.g24296 ⟨trivial, a24295, trivial, trivial, trivial, trivial, a24293, trivial⟩

theorem a24297 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0607.g24297 ⟨a24296, a24292, trivial, trivial, a24289, trivial⟩

theorem a24298 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0607.g24298 ⟨a24297, a24283, trivial⟩

theorem a24299 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0607.g24299 ⟨trivial, trivial, trivial⟩

theorem a24300 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24300 ⟨trivial, a24299, trivial⟩

theorem a24301 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0607.g24301 ⟨a24300, a24298, trivial⟩

theorem a24302 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0607.g24302 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24303 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0607.g24303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24304 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24304 ⟨trivial, a24303, trivial⟩

theorem a24305 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0607.g24305 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24306 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0607.g24306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24305, trivial⟩

theorem a24307 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0607.g24307 ⟨a24306, a24304, trivial, a24302, trivial, trivial⟩

theorem a24308 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0607.g24308 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24309 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0607.g24309 ⟨a24308, a24307, trivial⟩

theorem a24310 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0607.g24310 ⟨trivial, trivial, trivial⟩

theorem a24311 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0607.g24311 ⟨trivial, trivial, trivial, trivial⟩

theorem a24312 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0607.g24312 ⟨trivial, a24311, trivial⟩

theorem a24313 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0607.g24313 ⟨trivial, a24312, trivial, trivial, trivial, a24310, trivial⟩

theorem a24314 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0607.g24314 ⟨a24313, a24309, trivial⟩

theorem a24315 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0607.g24315 ⟨trivial, trivial, trivial, trivial⟩

theorem a24316 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0607.g24316 ⟨trivial, trivial, a24315, trivial⟩

theorem a24317 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0607.g24317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24318 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0607.g24318 ⟨a24317, trivial, trivial, trivial, trivial, trivial⟩

theorem a24319 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0607.g24319 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
