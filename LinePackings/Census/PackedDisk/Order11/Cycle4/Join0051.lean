module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0204
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0205
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0206
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0207
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0050

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a8160 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0204.g8160 ⟨a8159, trivial, trivial, trivial⟩

theorem a8161 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0204.g8161 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8162 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0204.g8162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8163 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0204.g8163 ⟨a8162, trivial, a8161, trivial⟩

theorem a8164 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8164 ⟨trivial, a8163, trivial⟩

theorem a8165 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0204.g8165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8166 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0204.g8166 ⟨trivial, trivial, a8165, trivial⟩

theorem a8167 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0204.g8167 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8168 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8168 ⟨trivial, a8167, trivial⟩

theorem a8169 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0204.g8169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8170 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0204.g8170 ⟨a8169, a8168, trivial, trivial, trivial, trivial, a8166, trivial⟩

theorem a8171 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0204.g8171 ⟨a8170, a8164, a8160, a8158, trivial⟩

theorem a8172 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8172 ⟨trivial, a8171, trivial⟩

theorem a8173 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0204.g8173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8174 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0204.g8174 ⟨trivial, trivial, a8173, trivial⟩

theorem a8175 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0204.g8175 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8176 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0204.g8176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8177 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0204.g8177 ⟨trivial, trivial, a8176, trivial⟩

theorem a8178 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8178 ⟨trivial, a8177, trivial⟩

theorem a8179 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0204.g8179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8180 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0204.g8180 ⟨a8179, a8178, a8175, a8174, trivial⟩

theorem a8181 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0204.g8181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8182 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0204.g8182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8183 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8183 ⟨trivial, a8182, trivial⟩

theorem a8184 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0204.g8184 ⟨trivial, a8183, trivial, trivial, trivial, trivial⟩

theorem a8185 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8185 ⟨trivial, a8184, trivial⟩

theorem a8186 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0204.g8186 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8187 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0204.g8187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a8186, trivial⟩

theorem a8188 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0204.g8188 ⟨a8187, a8185, trivial, a8181, trivial, trivial, trivial, a8180, trivial⟩

theorem a8189 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 18 Block0204.g8189 ⟨a8188, a8172, trivial, a8154, a8150, trivial, a8148, trivial⟩

theorem a8190 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0204.g8190 ⟨a8189, a8119, a8083, trivial, trivial⟩

theorem a8191 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0204.g8191 ⟨trivial, trivial, trivial, trivial⟩

theorem a8192 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8192 ⟨trivial, a8191, trivial⟩

theorem a8193 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0204.g8193 ⟨trivial, trivial, trivial, trivial⟩

theorem a8194 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0204.g8194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a8193, trivial⟩

theorem a8195 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0204.g8195 ⟨a8194, a8192, trivial, trivial, trivial⟩

theorem a8196 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8196 ⟨trivial, a8195, trivial⟩

theorem a8197 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0204.g8197 ⟨a8196, a8190, trivial⟩

theorem a8198 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0204.g8198 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8199 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8199 ⟨trivial, a8198, trivial⟩

theorem a8200 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 2, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0205.g8200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8201 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0205.g8201 ⟨a8200, a8199, trivial, trivial, trivial, trivial⟩

theorem a8202 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0205.g8202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8203 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0205.g8203 ⟨a8202, trivial, a8201, trivial⟩

theorem a8204 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0205.g8204 ⟨trivial, trivial, trivial⟩

theorem a8205 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0205.g8205 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8206 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0205.g8206 ⟨a8205, a8204, a8203, trivial⟩

theorem a8207 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8207 ⟨trivial, a8206, trivial⟩

theorem a8208 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0205.g8208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8209 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0205.g8209 ⟨trivial, trivial, a8208, trivial⟩

theorem a8210 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0205.g8210 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8211 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0205.g8211 ⟨trivial, a8210, a8209, trivial⟩

theorem a8212 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0205.g8212 ⟨trivial, trivial, trivial, trivial⟩

theorem a8213 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0205.g8213 ⟨trivial, trivial, trivial, a8212, trivial⟩

theorem a8214 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8214 ⟨trivial, a8213, trivial⟩

theorem a8215 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0205.g8215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8216 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0205.g8216 ⟨a8215, a8214, trivial, trivial, trivial, trivial, trivial, a8211, trivial⟩

theorem a8217 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0205.g8217 ⟨a8216, a8207, trivial, trivial, trivial⟩

theorem a8218 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0205.g8218 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8219 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0205.g8219 ⟨trivial, trivial, a8218, trivial⟩

theorem a8220 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0205.g8220 ⟨trivial, trivial, trivial⟩

theorem a8221 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0205.g8221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8222 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0205.g8222 ⟨a8221, a8220, trivial, trivial, trivial⟩

theorem a8223 : GoodAt (mkPar 11 4) tab11 [1, 2, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8223 ⟨trivial, a8222, trivial⟩

theorem a8224 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0205.g8224 ⟨trivial, a8223, a8219, trivial⟩

theorem a8225 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0205.g8225 ⟨trivial, trivial, trivial⟩

theorem a8226 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8226 ⟨trivial, a8225, trivial⟩

theorem a8227 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8227 ⟨trivial, a8226, trivial⟩

theorem a8228 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0205.g8228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8229 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0205.g8229 ⟨a8228, a8227, trivial, trivial, trivial⟩

theorem a8230 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0205.g8230 ⟨trivial, trivial, trivial, trivial⟩

theorem a8231 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0205.g8231 ⟨a8230, trivial, a8229, trivial⟩

theorem a8232 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0205.g8232 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8233 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0205.g8233 ⟨trivial, trivial, trivial, trivial⟩

theorem a8234 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0205.g8234 ⟨trivial, trivial, a8233, trivial⟩

theorem a8235 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0205.g8235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8236 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0205.g8236 ⟨a8235, trivial, trivial, trivial, trivial, trivial⟩

theorem a8237 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0205.g8237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8238 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0205.g8238 ⟨a8237, trivial, trivial, a8236, trivial⟩

theorem a8239 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0205.g8239 ⟨trivial, trivial, trivial, trivial⟩

theorem a8240 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0206.g8240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8241 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0206.g8241 ⟨trivial, trivial, trivial, a8240, trivial⟩

theorem a8242 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0206.g8242 ⟨trivial, trivial, trivial⟩

theorem a8243 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0206.g8243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8244 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0206.g8244 ⟨a8243, a8242, trivial, trivial, trivial, trivial, a8241, trivial⟩

theorem a8245 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0206.g8245 ⟨a8244, a8239, a8238, trivial⟩

theorem a8246 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8246 ⟨trivial, a8245, trivial⟩

theorem a8247 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0206.g8247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8248 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0206.g8248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8249 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0206.g8249 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8250 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0206.g8250 ⟨a8249, a8248, a8247, trivial⟩

theorem a8251 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0206.g8251 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8252 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8252 ⟨trivial, a8251, trivial⟩

theorem a8253 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0206.g8253 ⟨trivial, a8252, trivial, trivial, trivial⟩

theorem a8254 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8254 ⟨trivial, a8253, trivial⟩

theorem a8255 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0206.g8255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8256 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0206.g8256 ⟨a8255, a8254, trivial, trivial, trivial, trivial, trivial, a8250, trivial⟩

theorem a8257 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0206.g8257 ⟨a8256, a8246, a8234, a8232, trivial, trivial⟩

theorem a8258 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0206.g8258 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8259 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8259 ⟨trivial, a8258, trivial⟩

theorem a8260 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0206.g8260 ⟨a8259, a8257, trivial⟩

theorem a8261 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0206.g8261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8262 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0206.g8262 ⟨trivial, trivial, trivial, a8261, trivial⟩

theorem a8263 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0206.g8263 ⟨trivial, trivial, a8262, trivial⟩

theorem a8264 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8264 ⟨trivial, a8263, trivial⟩

theorem a8265 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0206.g8265 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8266 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0206.g8266 ⟨a8265, a8264, trivial, trivial, trivial, trivial⟩

theorem a8267 : GoodAt (mkPar 11 4) tab11 [2, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0206.g8267 ⟨trivial, trivial, trivial, trivial⟩

theorem a8268 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0206.g8268 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8269 : GoodAt (mkPar 11 4) tab11 [3, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0206.g8269 ⟨trivial, trivial, a8268, trivial⟩

theorem a8270 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0206.g8270 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8271 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0206.g8271 ⟨trivial, trivial, trivial, a8270, trivial⟩

theorem a8272 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8272 ⟨trivial, a8271, trivial⟩

theorem a8273 : GoodAt (mkPar 11 4) tab11 [5, 0, 4, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0206.g8273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8274 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0206.g8274 ⟨a8273, a8272, trivial, trivial, trivial, trivial, trivial⟩

theorem a8275 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8275 ⟨trivial, a8274, trivial⟩

theorem a8276 : GoodAt (mkPar 11 4) tab11 [5, 5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0206.g8276 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8277 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0206.g8277 ⟨a8276, a8275, a8269, a8267, trivial, a8266, trivial⟩

theorem a8278 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0206.g8278 ⟨a8277, a8260, a8231, a8224, trivial, a8217, trivial⟩

theorem a8279 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0206.g8279 ⟨a8278, a8197, a8077, a8047, trivial, trivial⟩

theorem a8280 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0207.g8280 ⟨a8279, a8033, trivial, trivial⟩

theorem a8281 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0207.g8281 ⟨trivial, trivial, trivial, trivial⟩

theorem a8282 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8282 ⟨trivial, a8281, trivial⟩

theorem a8283 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0207.g8283 ⟨trivial, trivial, trivial, trivial⟩

theorem a8284 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8284 ⟨trivial, a8283, trivial⟩

theorem a8285 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0207.g8285 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8286 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0207.g8286 ⟨trivial, trivial, trivial, trivial, trivial, a8285, trivial⟩

theorem a8287 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0207.g8287 ⟨a8286, a8284, trivial, trivial⟩

theorem a8288 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0207.g8288 ⟨a8287, trivial⟩

theorem a8289 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0207.g8289 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8290 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0207.g8290 ⟨a8289, trivial⟩

theorem a8291 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0207.g8291 ⟨trivial, trivial, trivial, trivial, trivial, a8290, trivial⟩

theorem a8292 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0207.g8292 ⟨a8291, a8288, trivial⟩

theorem a8293 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0207.g8293 ⟨trivial, trivial, trivial⟩

theorem a8294 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0207.g8294 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8295 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0207.g8295 ⟨a8294, trivial, trivial, trivial⟩

theorem a8296 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0207.g8296 ⟨a8295, trivial⟩

theorem a8297 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0207.g8297 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8298 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0207.g8298 ⟨a8297, trivial⟩

theorem a8299 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0207.g8299 ⟨trivial, trivial, trivial, trivial, trivial, a8298, trivial⟩

theorem a8300 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0207.g8300 ⟨a8299, trivial, a8296, trivial⟩

theorem a8301 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8301 ⟨trivial, a8300, trivial⟩

theorem a8302 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0207.g8302 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8303 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0207.g8303 ⟨a8302, trivial⟩

theorem a8304 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0207.g8304 ⟨trivial, trivial, a8303, trivial⟩

theorem a8305 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0207.g8305 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8306 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8306 ⟨trivial, a8305, trivial⟩

theorem a8307 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0207.g8307 ⟨trivial, a8306, trivial, trivial, trivial, trivial, a8304, trivial⟩

theorem a8308 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0207.g8308 ⟨a8307, a8301, trivial, a8293, trivial, trivial, a8292, trivial⟩

theorem a8309 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0207.g8309 ⟨a8308, a8282, trivial, trivial⟩

theorem a8310 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0207.g8310 ⟨trivial, trivial, trivial⟩

theorem a8311 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0207.g8311 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8312 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0207.g8312 ⟨a8311, trivial, trivial, trivial⟩

theorem a8313 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8313 ⟨trivial, a8312, trivial⟩

theorem a8314 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0207.g8314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8315 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0207.g8315 ⟨a8314, trivial, trivial, trivial, trivial⟩

theorem a8316 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0207.g8316 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8317 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0207.g8317 ⟨a8316, a8315, trivial⟩

theorem a8318 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0207.g8318 ⟨trivial, trivial, trivial, trivial⟩

theorem a8319 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8319 ⟨trivial, a8318, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
