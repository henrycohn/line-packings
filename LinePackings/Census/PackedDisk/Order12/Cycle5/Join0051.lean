module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0204
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0205
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0206
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0207
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0050

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a8160 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8160 ⟨trivial, a8159, trivial⟩

theorem a8161 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 111 Block0204.g8161 ⟨trivial, trivial, a8160, trivial, trivial, trivial, trivial, trivial⟩

theorem a8162 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0204.g8162 ⟨a8161, a8157, trivial, trivial⟩

theorem a8163 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8163 ⟨trivial, a8162, trivial⟩

theorem a8164 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0204.g8164 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8165 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0204.g8165 ⟨a8164, a8163, trivial, a8150, trivial⟩

theorem a8166 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0204.g8166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8167 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0204.g8167 ⟨a8166, trivial, trivial, trivial⟩

theorem a8168 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0204.g8168 ⟨trivial, trivial, trivial⟩

theorem a8169 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0204.g8169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8170 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0204.g8170 ⟨a8169, a8168, trivial, trivial⟩

theorem a8171 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8171 ⟨trivial, a8170, trivial⟩

theorem a8172 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0204.g8172 ⟨trivial, a8171, trivial, a8167, trivial⟩

theorem a8173 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0204.g8173 ⟨trivial, trivial, trivial⟩

theorem a8174 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0204.g8174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8175 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0204.g8175 ⟨a8174, a8173, trivial, trivial⟩

theorem a8176 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8176 ⟨trivial, a8175, trivial⟩

theorem a8177 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0204.g8177 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8178 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0204.g8178 ⟨a8177, a8176, a8172, trivial⟩

theorem a8179 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0204.g8179 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8180 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0204.g8180 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8181 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8181 ⟨trivial, a8180, trivial⟩

theorem a8182 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0204.g8182 ⟨trivial, a8181, trivial, trivial, trivial⟩

theorem a8183 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0204.g8183 ⟨trivial, trivial, trivial, a8182, trivial⟩

theorem a8184 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0204.g8184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8185 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0204.g8185 ⟨trivial, trivial, trivial, trivial⟩

theorem a8186 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8186 ⟨trivial, a8185, trivial⟩

theorem a8187 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0204.g8187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8188 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0204.g8188 ⟨a8187, a8186, a8184, a8183, trivial, trivial, trivial, a8179, trivial⟩

theorem a8189 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0204.g8189 ⟨a8188, a8178, trivial, trivial⟩

theorem a8190 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0204.g8190 ⟨trivial, trivial, trivial, trivial⟩

theorem a8191 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8191 ⟨trivial, a8190, trivial⟩

theorem a8192 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0204.g8192 ⟨a8191, a8189, trivial⟩

theorem a8193 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0204.g8193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8194 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0204.g8194 ⟨trivial, trivial, trivial, trivial, a8193, trivial⟩

theorem a8195 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0204.g8195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8196 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8196 ⟨trivial, a8195, trivial⟩

theorem a8197 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0204.g8197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8198 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0204.g8198 ⟨a8197, a8196, trivial, trivial⟩

theorem a8199 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0204.g8199 ⟨trivial, a8198, trivial⟩

theorem a8200 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0205.g8200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8201 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0205.g8201 ⟨a8200, a8199, a8194, trivial, trivial⟩

theorem a8202 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0205.g8202 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8203 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 29 Block0205.g8203 ⟨trivial, trivial, trivial, a8202, trivial, trivial⟩

theorem a8204 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0205.g8204 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8205 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0205.g8205 ⟨trivial, trivial, trivial⟩

theorem a8206 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0205.g8206 ⟨trivial, a8205, trivial, trivial, trivial⟩

theorem a8207 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8207 ⟨trivial, a8206, trivial⟩

theorem a8208 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0205.g8208 ⟨trivial, a8207, trivial, a8204, trivial⟩

theorem a8209 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0205.g8209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8210 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0205.g8210 ⟨trivial, trivial, trivial, trivial⟩

theorem a8211 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8211 ⟨trivial, a8210, trivial⟩

theorem a8212 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 9 Block0205.g8212 ⟨trivial, a8211, a8209, trivial, trivial⟩

theorem a8213 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8213 ⟨trivial, a8212, trivial⟩

theorem a8214 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0205.g8214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8215 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0205.g8215 ⟨a8214, a8213, trivial, a8208, a8203, trivial, trivial, a8201, trivial⟩

theorem a8216 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 0 Block0205.g8216 ⟨a8215, a8192, a8165, a8139, trivial⟩

theorem a8217 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0205.g8217 ⟨trivial, trivial, trivial, trivial⟩

theorem a8218 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8218 ⟨trivial, a8217, trivial⟩

theorem a8219 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0205.g8219 ⟨trivial, trivial, a8218, trivial⟩

theorem a8220 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0205.g8220 ⟨trivial, trivial, trivial⟩

theorem a8221 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8221 ⟨trivial, a8220, trivial⟩

theorem a8222 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 9 Block0205.g8222 ⟨trivial, a8221, a8219, trivial, trivial⟩

theorem a8223 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0205.g8223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8224 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0205.g8224 ⟨a8223, trivial, trivial⟩

theorem a8225 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8225 ⟨trivial, a8224, trivial⟩

theorem a8226 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0205.g8226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8227 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0205.g8227 ⟨a8226, a8225, trivial, trivial⟩

theorem a8228 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0205.g8228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8229 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0205.g8229 ⟨a8228, trivial, trivial⟩

theorem a8230 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8230 ⟨trivial, a8229, trivial⟩

theorem a8231 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0205.g8231 ⟨trivial, a8230, trivial, trivial⟩

theorem a8232 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8232 ⟨trivial, a8231, trivial⟩

theorem a8233 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0205.g8233 ⟨trivial, a8232, a8227, trivial⟩

theorem a8234 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0205.g8234 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8235 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0205.g8235 ⟨trivial, trivial, trivial⟩

theorem a8236 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0205.g8236 ⟨trivial, a8235, a8234, trivial⟩

theorem a8237 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0205.g8237 ⟨trivial, a8236, trivial⟩

theorem a8238 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0205.g8238 ⟨a8237, trivial⟩

theorem a8239 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0205.g8239 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8240 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0206.g8240 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8241 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8241 ⟨trivial, a8240, trivial⟩

theorem a8242 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0206.g8242 ⟨trivial, a8241, a8239, trivial⟩

theorem a8243 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0206.g8243 ⟨trivial, trivial, trivial, trivial⟩

theorem a8244 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8244 ⟨trivial, a8243, trivial⟩

theorem a8245 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0206.g8245 ⟨trivial, a8244, a8242, trivial⟩

theorem a8246 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0206.g8246 ⟨a8245, a8238, a8233, trivial⟩

theorem a8247 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0206.g8247 ⟨trivial, trivial, trivial⟩

theorem a8248 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8248 ⟨trivial, a8247, trivial⟩

theorem a8249 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0206.g8249 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8250 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0206.g8250 ⟨a8249, a8248, trivial, trivial⟩

theorem a8251 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0206.g8251 ⟨trivial, trivial, trivial, trivial⟩

theorem a8252 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8252 ⟨trivial, a8251, trivial⟩

theorem a8253 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8253 ⟨trivial, a8252, trivial⟩

theorem a8254 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0206.g8254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8255 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0206.g8255 ⟨a8254, a8253, trivial, trivial⟩

theorem a8256 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0206.g8256 ⟨trivial, trivial, a8255, trivial⟩

theorem a8257 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0206.g8257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8258 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0206.g8258 ⟨a8257, trivial, trivial, trivial⟩

theorem a8259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8259 ⟨trivial, a8258, trivial⟩

theorem a8260 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8260 ⟨trivial, a8259, trivial⟩

theorem a8261 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0206.g8261 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8262 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0206.g8262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a8261, trivial⟩

theorem a8263 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0206.g8263 ⟨a8262, a8260, trivial, trivial⟩

theorem a8264 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8264 ⟨trivial, a8263, trivial⟩

theorem a8265 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0206.g8265 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 0 Block0206.g8266 ⟨a8265, a8264, a8256, a8250, trivial⟩

theorem a8267 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0206.g8267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8268 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0206.g8268 ⟨a8267, trivial, trivial, trivial⟩

theorem a8269 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0206.g8269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8270 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0206.g8270 ⟨a8269, trivial, trivial, trivial⟩

theorem a8271 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8271 ⟨trivial, a8270, trivial⟩

theorem a8272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0206.g8272 ⟨trivial, a8271, trivial, a8268, trivial⟩

theorem a8273 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0206.g8273 ⟨trivial, trivial, trivial⟩

theorem a8274 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0206.g8274 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8275 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0206.g8275 ⟨a8274, a8273, a8272, trivial⟩

theorem a8276 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0206.g8276 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0206.g8277 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8278 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0206.g8278 ⟨trivial, a8277, trivial⟩

theorem a8279 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0206.g8279 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8280 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0207.g8280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a8279, trivial⟩

theorem a8281 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 4 Block0207.g8281 ⟨a8280, trivial, a8278, a8276, trivial⟩

theorem a8282 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0207.g8282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8283 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0207.g8283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8284 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0207.g8284 ⟨trivial, trivial, trivial, a8283, trivial⟩

theorem a8285 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0207.g8285 ⟨trivial, trivial, trivial, a8284, trivial⟩

theorem a8286 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0207.g8286 ⟨trivial, trivial, trivial, trivial⟩

theorem a8287 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0207.g8287 ⟨trivial, trivial, trivial, trivial⟩

theorem a8288 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8288 ⟨trivial, a8287, trivial⟩

theorem a8289 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8289 ⟨trivial, a8288, trivial⟩

theorem a8290 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 12 Block0207.g8290 ⟨trivial, trivial, a8289, a8286, trivial⟩

theorem a8291 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0207.g8291 ⟨trivial, trivial, trivial, trivial⟩

theorem a8292 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8292 ⟨trivial, a8291, trivial⟩

theorem a8293 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0207.g8293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8294 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 510 Block0207.g8294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a8293, trivial⟩

theorem a8295 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 6 Block0207.g8295 ⟨a8294, a8292, a8290, a8285, a8282, trivial, trivial, a8281, trivial⟩

theorem a8296 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0207.g8296 ⟨a8295, a8275, trivial, trivial⟩

theorem a8297 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0207.g8297 ⟨trivial, trivial, trivial⟩

theorem a8298 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0207.g8298 ⟨a8297, a8296, trivial⟩

theorem a8299 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0207.g8299 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8300 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0207.g8300 ⟨trivial, trivial, trivial, a8299, trivial⟩

theorem a8301 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0207.g8301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8302 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0207.g8302 ⟨a8301, a8300, trivial, trivial⟩

theorem a8303 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0207.g8303 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8304 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0207.g8304 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8305 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0207.g8305 ⟨trivial, trivial, a8304, trivial⟩

theorem a8306 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0207.g8306 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8307 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8307 ⟨trivial, a8306, trivial⟩

theorem a8308 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 9 Block0207.g8308 ⟨trivial, a8307, a8305, trivial, trivial⟩

theorem a8309 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0207.g8309 ⟨trivial, trivial, trivial, trivial⟩

theorem a8310 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0207.g8310 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8311 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0207.g8311 ⟨trivial, trivial, trivial, a8310, trivial⟩

theorem a8312 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0207.g8312 ⟨trivial, trivial, trivial, trivial⟩

theorem a8313 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8313 ⟨trivial, a8312, trivial⟩

theorem a8314 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0207.g8314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8315 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0207.g8315 ⟨a8314, a8313, a8311, trivial, trivial⟩

theorem a8316 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0207.g8316 ⟨trivial, a8315, trivial⟩

theorem a8317 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0207.g8317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8318 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 6 Block0207.g8318 ⟨a8317, a8316, a8309, a8308, a8303, trivial, trivial, a8302, trivial⟩

theorem a8319 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0207.g8319 ⟨a8318, a8298, a8266, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
