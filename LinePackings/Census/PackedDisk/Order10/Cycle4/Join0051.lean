module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0204
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0205
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0206
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0207
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0050

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a8160 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0204.g8160 ⟨trivial, trivial, trivial⟩

theorem a8161 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0204.g8161 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8162 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0204.g8162 ⟨a8161, trivial, a8160, trivial⟩

theorem a8163 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8163 ⟨trivial, a8162, trivial⟩

theorem a8164 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0204.g8164 ⟨trivial, trivial, trivial⟩

theorem a8165 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0204.g8165 ⟨trivial, a8164, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8166 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0204.g8166 ⟨a8165, a8163, trivial, trivial, trivial⟩

theorem a8167 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8167 ⟨trivial, a8166, trivial⟩

theorem a8168 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0204.g8168 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8169 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0204.g8169 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8170 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8170 ⟨trivial, a8169, trivial⟩

theorem a8171 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0204.g8171 ⟨trivial, a8170, trivial, trivial, trivial, trivial, a8168, trivial⟩

theorem a8172 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0204.g8172 ⟨a8171, a8167, trivial, trivial, trivial, a8159, trivial⟩

theorem a8173 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0204.g8173 ⟨a8172, a8155, a8128, trivial⟩

theorem a8174 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0204.g8174 ⟨trivial, trivial, trivial, trivial⟩

theorem a8175 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0204.g8175 ⟨trivial, trivial, trivial, trivial⟩

theorem a8176 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8176 ⟨trivial, a8175, trivial⟩

theorem a8177 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0204.g8177 ⟨trivial, a8176, a8174, trivial⟩

theorem a8178 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8178 ⟨trivial, a8177, trivial⟩

theorem a8179 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0204.g8179 ⟨a8178, a8173, trivial⟩

theorem a8180 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0204.g8180 ⟨trivial, trivial, trivial, trivial⟩

theorem a8181 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8181 ⟨trivial, a8180, trivial⟩

theorem a8182 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0204.g8182 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8183 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0204.g8183 ⟨a8182, a8181, trivial⟩

theorem a8184 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8184 ⟨trivial, a8183, trivial⟩

theorem a8185 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0204.g8185 ⟨trivial, trivial, trivial, trivial⟩

theorem a8186 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8186 ⟨trivial, a8185, trivial⟩

theorem a8187 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0204.g8187 ⟨trivial, a8186, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8188 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0204.g8188 ⟨a8187, a8184, trivial, trivial⟩

theorem a8189 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0204.g8189 ⟨trivial, trivial, trivial, trivial⟩

theorem a8190 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8190 ⟨trivial, a8189, trivial⟩

theorem a8191 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8191 ⟨trivial, a8190, trivial⟩

theorem a8192 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8192 ⟨trivial, a8191, trivial⟩

theorem a8193 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0204.g8193 ⟨trivial, trivial, trivial, trivial⟩

theorem a8194 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0204.g8194 ⟨trivial, trivial, trivial, trivial⟩

theorem a8195 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0204.g8195 ⟨trivial, trivial, trivial, trivial⟩

theorem a8196 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0204.g8196 ⟨trivial, a8195, trivial⟩

theorem a8197 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0204.g8197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8198 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0204.g8198 ⟨a8197, a8196, a8194, trivial, trivial, trivial, trivial, a8193, trivial⟩

theorem a8199 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0204.g8199 ⟨a8198, a8192, trivial, trivial⟩

theorem a8200 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0205.g8200 ⟨trivial, a8199, trivial⟩

theorem a8201 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0205.g8201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8202 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0205.g8202 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8203 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0205.g8203 ⟨trivial, a8202, trivial⟩

theorem a8204 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0205.g8204 ⟨trivial, a8203, trivial, trivial, trivial, trivial, trivial, a8201, trivial⟩

theorem a8205 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0205.g8205 ⟨a8204, a8200, trivial, a8188, trivial⟩

theorem a8206 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0205.g8206 ⟨trivial, trivial, trivial⟩

theorem a8207 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0205.g8207 ⟨trivial, trivial, trivial⟩

theorem a8208 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0205.g8208 ⟨trivial, trivial, trivial, trivial⟩

theorem a8209 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0205.g8209 ⟨trivial, trivial, trivial, trivial, trivial, a8208, trivial⟩

theorem a8210 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0205.g8210 ⟨a8209, a8207, trivial⟩

theorem a8211 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0205.g8211 ⟨trivial, a8210, trivial⟩

theorem a8212 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0205.g8212 ⟨trivial, trivial, trivial, trivial⟩

theorem a8213 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0205.g8213 ⟨trivial, a8212, trivial⟩

theorem a8214 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0205.g8214 ⟨trivial, a8213, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8215 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0205.g8215 ⟨a8214, a8211, trivial, trivial, trivial⟩

theorem a8216 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0205.g8216 ⟨trivial, trivial, trivial⟩

theorem a8217 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0205.g8217 ⟨trivial, a8216, trivial⟩

theorem a8218 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0205.g8218 ⟨trivial, a8217, trivial, trivial⟩

theorem a8219 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0205.g8219 ⟨trivial, trivial, trivial⟩

theorem a8220 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0205.g8220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8221 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0205.g8221 ⟨a8220, a8219, trivial⟩

theorem a8222 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0205.g8222 ⟨trivial, a8221, trivial⟩

theorem a8223 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0205.g8223 ⟨trivial, trivial, trivial, trivial⟩

theorem a8224 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0205.g8224 ⟨trivial, trivial, trivial, trivial⟩

theorem a8225 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0205.g8225 ⟨trivial, trivial, trivial, trivial⟩

theorem a8226 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0205.g8226 ⟨trivial, a8225, trivial⟩

theorem a8227 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block0205.g8227 ⟨trivial, a8226, a8224, trivial, trivial, trivial, trivial, a8223, trivial⟩

theorem a8228 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0205.g8228 ⟨a8227, a8222, a8218, trivial, trivial⟩

theorem a8229 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0205.g8229 ⟨trivial, a8228, trivial⟩

theorem a8230 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0205.g8230 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8231 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0205.g8231 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8232 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0205.g8232 ⟨trivial, a8231, trivial⟩

theorem a8233 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0205.g8233 ⟨trivial, a8232, trivial, trivial, trivial, trivial, a8230, trivial⟩

theorem a8234 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0205.g8234 ⟨a8233, a8229, trivial, a8215, trivial⟩

theorem a8235 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0205.g8235 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8236 : GoodAt (mkPar 10 4) tab10 [1, 4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0205.g8236 ⟨trivial, a8235, trivial⟩

theorem a8237 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0205.g8237 ⟨a8236, a8234, trivial⟩

theorem a8238 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0205.g8238 ⟨trivial, trivial, trivial⟩

theorem a8239 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0205.g8239 ⟨trivial, a8238, trivial, trivial, trivial⟩

theorem a8240 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0206.g8240 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8241 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0206.g8241 ⟨trivial, a8240, trivial⟩

theorem a8242 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0206.g8242 ⟨trivial, a8241, trivial, trivial, a8239, trivial⟩

theorem a8243 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0206.g8243 ⟨trivial, trivial, trivial, trivial⟩

theorem a8244 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0206.g8244 ⟨trivial, a8243, trivial⟩

theorem a8245 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0206.g8245 ⟨trivial, a8244, trivial, trivial, trivial, trivial⟩

theorem a8246 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 4, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0206.g8246 ⟨trivial, trivial, trivial, trivial⟩

theorem a8247 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0206.g8247 ⟨trivial, a8246, trivial⟩

theorem a8248 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0206.g8248 ⟨trivial, a8247, trivial, trivial, trivial, trivial⟩

theorem a8249 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0206.g8249 ⟨trivial, a8248, trivial⟩

theorem a8250 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0206.g8250 ⟨trivial, a8249, trivial, trivial, a8245, trivial⟩

theorem a8251 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0206.g8251 ⟨trivial, a8250, trivial⟩

theorem a8252 : GoodAt (mkPar 10 4) tab10 [5, 5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0206.g8252 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8253 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0206.g8253 ⟨a8252, a8251, trivial, trivial, trivial, a8242, trivial⟩

theorem a8254 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0206.g8254 ⟨a8253, a8237, a8206, trivial, trivial, a8205, trivial⟩

theorem a8255 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0206.g8255 ⟨a8254, a8179, trivial, trivial, a8105, trivial⟩

theorem a8256 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0206.g8256 ⟨a8255, a8031, trivial⟩

theorem a8257 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0206.g8257 ⟨trivial, trivial, trivial⟩

theorem a8258 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0206.g8258 ⟨trivial, a8257, trivial⟩

theorem a8259 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0206.g8259 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8260 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0206.g8260 ⟨a8259, a8258, trivial, trivial⟩

theorem a8261 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0206.g8261 ⟨a8260, trivial⟩

theorem a8262 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0206.g8262 ⟨trivial, trivial, trivial, trivial⟩

theorem a8263 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0206.g8263 ⟨trivial, a8262, trivial⟩

theorem a8264 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0206.g8264 ⟨trivial, a8263, trivial, trivial, trivial⟩

theorem a8265 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0206.g8265 ⟨a8264, a8261, trivial⟩

theorem a8266 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0206.g8266 ⟨trivial, trivial, trivial, trivial⟩

theorem a8267 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0206.g8267 ⟨trivial, trivial, trivial, trivial⟩

theorem a8268 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0206.g8268 ⟨trivial, trivial, a8267, trivial⟩

theorem a8269 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0206.g8269 ⟨trivial, a8268, trivial⟩

theorem a8270 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0206.g8270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8271 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0206.g8271 ⟨a8270, a8269, trivial, trivial, a8266, trivial⟩

theorem a8272 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0206.g8272 ⟨a8271, a8265, trivial⟩

theorem a8273 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0206.g8273 ⟨trivial, a8272, trivial⟩

theorem a8274 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0206.g8274 ⟨a8273, a8256, trivial⟩

theorem a8275 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0206.g8275 ⟨trivial, trivial, trivial, trivial⟩

theorem a8276 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0206.g8276 ⟨trivial, trivial, trivial, trivial⟩

theorem a8277 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0206.g8277 ⟨trivial, trivial, a8276, trivial⟩

theorem a8278 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0206.g8278 ⟨trivial, trivial, a8277, trivial⟩

theorem a8279 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0206.g8279 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8280 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0207.g8280 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8281 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0207.g8281 ⟨trivial, a8280, trivial⟩

theorem a8282 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0207.g8282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8283 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0207.g8283 ⟨a8282, a8281, trivial, a8279, trivial⟩

theorem a8284 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0207.g8284 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8285 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0207.g8285 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8286 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0207.g8286 ⟨trivial, a8285, trivial⟩

theorem a8287 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0207.g8287 ⟨trivial, a8286, trivial, trivial, trivial, trivial, a8284, trivial⟩

theorem a8288 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0207.g8288 ⟨a8287, trivial, a8283, trivial⟩

theorem a8289 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0207.g8289 ⟨trivial, a8288, trivial⟩

theorem a8290 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0207.g8290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8291 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0207.g8291 ⟨trivial, trivial, a8290, trivial⟩

theorem a8292 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0207.g8292 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8293 : GoodAt (mkPar 10 4) tab10 [2, 3, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0207.g8293 ⟨trivial, trivial, a8292, trivial⟩

theorem a8294 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0207.g8294 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8295 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0207.g8295 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8296 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0207.g8296 ⟨trivial, a8295, trivial⟩

theorem a8297 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0207.g8297 ⟨trivial, a8296, trivial, a8294, trivial⟩

theorem a8298 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0207.g8298 ⟨trivial, a8297, trivial⟩

theorem a8299 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0207.g8299 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8300 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0207.g8300 ⟨a8299, a8298, a8293, trivial, a8291, trivial⟩

theorem a8301 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0207.g8301 ⟨a8300, a8289, a8278, a8275, trivial⟩

theorem a8302 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0207.g8302 ⟨a8301, trivial⟩

theorem a8303 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0207.g8303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8304 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0207.g8304 ⟨trivial, trivial, a8303, trivial⟩

theorem a8305 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0207.g8305 ⟨trivial, a8304, trivial⟩

theorem a8306 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0207.g8306 ⟨trivial, a8305, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8307 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0207.g8307 ⟨a8306, trivial, trivial⟩

theorem a8308 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0207.g8308 ⟨trivial, trivial, trivial, trivial⟩

theorem a8309 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0207.g8309 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8310 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0207.g8310 ⟨a8309, trivial, a8308, trivial⟩

theorem a8311 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0207.g8311 ⟨trivial, a8310, trivial⟩

theorem a8312 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0207.g8312 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8313 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0207.g8313 ⟨trivial, a8312, trivial⟩

theorem a8314 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0207.g8314 ⟨trivial, a8313, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8315 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0207.g8315 ⟨a8314, a8311, trivial, trivial⟩

theorem a8316 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0207.g8316 ⟨trivial, a8315, trivial⟩

theorem a8317 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0207.g8317 ⟨trivial, trivial, trivial, trivial⟩

theorem a8318 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0207.g8318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8319 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0207.g8319 ⟨trivial, a8318, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
