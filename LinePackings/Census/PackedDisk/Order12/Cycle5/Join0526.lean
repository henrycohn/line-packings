module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2104
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2105
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2106
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2107
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0525

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a84160 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2104.g84160 ⟨trivial, a84159, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84161 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2104.g84161 ⟨a84160, a84156, trivial, trivial, a84155, trivial⟩

theorem a84162 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2104.g84162 ⟨a84161, trivial, trivial⟩

theorem a84163 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2104.g84163 ⟨trivial, trivial, trivial, trivial⟩

theorem a84164 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2104.g84164 ⟨trivial, trivial, trivial, trivial, a84163, trivial⟩

theorem a84165 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2104.g84165 ⟨a84164, a84162, trivial⟩

theorem a84166 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2104.g84166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84167 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2104.g84167 ⟨a84166, trivial, trivial⟩

theorem a84168 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2104.g84168 ⟨trivial, trivial, a84167, trivial⟩

theorem a84169 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2104.g84169 ⟨trivial, trivial, trivial, trivial⟩

theorem a84170 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2104.g84170 ⟨trivial, a84169, trivial⟩

theorem a84171 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2104.g84171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84172 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2104.g84172 ⟨a84171, a84170, trivial, trivial, trivial⟩

theorem a84173 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2104.g84173 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84174 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2104.g84174 ⟨trivial, a84173, trivial⟩

theorem a84175 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2104.g84175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84176 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2104.g84176 ⟨a84175, a84174, a84172, trivial⟩

theorem a84177 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2104.g84177 ⟨a84176, trivial⟩

theorem a84178 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2104.g84178 ⟨trivial, a84177, trivial, trivial⟩

theorem a84179 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2104.g84179 ⟨trivial, trivial, a84178, trivial⟩

theorem a84180 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2104.g84180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84181 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2104.g84181 ⟨a84180, trivial, trivial⟩

theorem a84182 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2104.g84182 ⟨trivial, a84181, trivial⟩

theorem a84183 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2104.g84183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84184 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2104.g84184 ⟨a84183, a84182, trivial, trivial⟩

theorem a84185 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2104.g84185 ⟨trivial, a84184, trivial⟩

theorem a84186 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2104.g84186 ⟨trivial, a84185, trivial⟩

theorem a84187 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2104.g84187 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84188 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2104.g84188 ⟨a84187, a84186, trivial, trivial⟩

theorem a84189 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2104.g84189 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84190 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2104.g84190 ⟨trivial, a84189, trivial⟩

theorem a84191 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2104.g84191 ⟨trivial, a84190, trivial, trivial, trivial, trivial, trivial⟩

theorem a84192 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2104.g84192 ⟨a84191, trivial, trivial⟩

theorem a84193 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2104.g84193 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84194 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2104.g84194 ⟨a84193, a84192, trivial⟩

theorem a84195 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2104.g84195 ⟨trivial, a84194, trivial⟩

theorem a84196 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2104.g84196 ⟨trivial, trivial, trivial, trivial⟩

theorem a84197 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2104.g84197 ⟨trivial, a84196, trivial⟩

theorem a84198 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2104.g84198 ⟨trivial, a84197, trivial, trivial⟩

theorem a84199 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2104.g84199 ⟨trivial, trivial, trivial, a84198, trivial⟩

theorem a84200 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2105.g84200 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84201 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2105.g84201 ⟨trivial, trivial, a84200, trivial⟩

theorem a84202 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2105.g84202 ⟨a84201, trivial⟩

theorem a84203 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2105.g84203 ⟨trivial, a84202, trivial, trivial⟩

theorem a84204 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2105.g84204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84205 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2105.g84205 ⟨a84204, trivial, trivial, trivial⟩

theorem a84206 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2105.g84206 ⟨trivial, a84205, trivial⟩

theorem a84207 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2105.g84207 ⟨trivial, a84206, trivial, trivial⟩

theorem a84208 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2105.g84208 ⟨trivial, trivial, trivial, trivial⟩

theorem a84209 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2105.g84209 ⟨trivial, a84208, trivial⟩

theorem a84210 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2105.g84210 ⟨trivial, a84209, a84207, trivial⟩

theorem a84211 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2105.g84211 ⟨trivial, a84210, trivial⟩

theorem a84212 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2105.g84212 ⟨trivial, trivial, trivial, trivial⟩

theorem a84213 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2105.g84213 ⟨a84212, trivial⟩

theorem a84214 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2105.g84214 ⟨a84213, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84215 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2105.g84215 ⟨a84214, a84211, trivial, a84203, trivial, trivial, trivial, a84199, trivial⟩

theorem a84216 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2105.g84216 ⟨a84215, a84195, a84188, a84179, trivial, trivial, a84168, trivial⟩

theorem a84217 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2105.g84217 ⟨a84216, trivial, trivial, a84165, trivial⟩

theorem a84218 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2105.g84218 ⟨a84217, trivial, trivial⟩

theorem a84219 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2105.g84219 ⟨trivial, trivial, trivial, trivial⟩

theorem a84220 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2105.g84220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84221 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2105.g84221 ⟨a84220, trivial, trivial, trivial, a84219, trivial⟩

theorem a84222 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2105.g84222 ⟨a84221, trivial, trivial⟩

theorem a84223 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2105.g84223 ⟨trivial, trivial, trivial, trivial⟩

theorem a84224 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2105.g84224 ⟨trivial, trivial, trivial, trivial, a84223, trivial⟩

theorem a84225 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2105.g84225 ⟨a84224, a84222, trivial⟩

theorem a84226 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2105.g84226 ⟨trivial, a84225, trivial⟩

theorem a84227 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2105.g84227 ⟨trivial, trivial, trivial, trivial⟩

theorem a84228 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2105.g84228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84229 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2105.g84229 ⟨a84228, trivial, trivial⟩

theorem a84230 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2105.g84230 ⟨trivial, trivial, a84229, trivial⟩

theorem a84231 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2105.g84231 ⟨trivial, a84230, trivial⟩

theorem a84232 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2105.g84232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84233 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2105.g84233 ⟨a84232, a84231, trivial, trivial, trivial, a84227, trivial⟩

theorem a84234 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2105.g84234 ⟨a84233, a84226, trivial, trivial⟩

theorem a84235 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2105.g84235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84236 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2105.g84236 ⟨a84235, trivial, trivial⟩

theorem a84237 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2105.g84237 ⟨trivial, a84236, trivial⟩

theorem a84238 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2105.g84238 ⟨trivial, a84237, trivial⟩

theorem a84239 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2105.g84239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84240 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2106.g84240 ⟨a84239, a84238, trivial, trivial, trivial, trivial⟩

theorem a84241 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2106.g84241 ⟨a84240, trivial, trivial⟩

theorem a84242 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2106.g84242 ⟨trivial, a84241, trivial⟩

theorem a84243 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2106.g84243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84244 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2106.g84244 ⟨a84243, trivial, trivial⟩

theorem a84245 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2106.g84245 ⟨trivial, trivial, a84244, trivial⟩

theorem a84246 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2106.g84246 ⟨trivial, a84245, trivial⟩

theorem a84247 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2106.g84247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84248 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2106.g84248 ⟨a84247, a84246, trivial, trivial, trivial⟩

theorem a84249 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2106.g84249 ⟨trivial, trivial, trivial, trivial⟩

theorem a84250 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2106.g84250 ⟨trivial, a84249, trivial⟩

theorem a84251 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2106.g84251 ⟨trivial, a84250, trivial, trivial⟩

theorem a84252 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2106.g84252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84253 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2106.g84253 ⟨a84252, trivial, trivial⟩

theorem a84254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2106.g84254 ⟨trivial, a84253, trivial⟩

theorem a84255 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2106.g84255 ⟨trivial, a84254, trivial⟩

theorem a84256 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2106.g84256 ⟨trivial, trivial, trivial⟩

theorem a84257 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2106.g84257 ⟨trivial, a84256, trivial, trivial, trivial, trivial, trivial⟩

theorem a84258 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2106.g84258 ⟨a84257, a84255, trivial, trivial⟩

theorem a84259 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2106.g84259 ⟨trivial, a84258, trivial⟩

theorem a84260 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2106.g84260 ⟨trivial, trivial, trivial⟩

theorem a84261 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2106.g84261 ⟨trivial, a84260, trivial, trivial, trivial⟩

theorem a84262 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2106.g84262 ⟨a84261, trivial⟩

theorem a84263 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2106.g84263 ⟨trivial, a84262, trivial, trivial⟩

theorem a84264 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2106.g84264 ⟨trivial, trivial, a84263, trivial⟩

theorem a84265 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 495 Block2106.g84265 ⟨trivial, trivial, trivial, trivial, a84264, trivial, trivial, trivial, trivial, trivial⟩

theorem a84266 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2106.g84266 ⟨a84265, a84259, trivial, a84251, trivial, trivial, trivial, a84248, trivial⟩

theorem a84267 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2106.g84267 ⟨a84266, a84242, trivial, trivial, a84234, trivial⟩

theorem a84268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2106.g84268 ⟨a84267, a84218, trivial⟩

theorem a84269 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2106.g84269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84270 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2106.g84270 ⟨a84269, trivial, trivial, trivial, trivial⟩

theorem a84271 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2106.g84271 ⟨a84270, trivial, trivial⟩

theorem a84272 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2106.g84272 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84273 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2106.g84273 ⟨a84272, a84271, trivial⟩

theorem a84274 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2106.g84274 ⟨trivial, a84273, trivial⟩

theorem a84275 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2106.g84275 ⟨a84274, a84268, trivial⟩

theorem a84276 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2106.g84276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84277 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2106.g84277 ⟨a84276, trivial⟩

theorem a84278 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2106.g84278 ⟨trivial, a84277, trivial, trivial, trivial, trivial⟩

theorem a84279 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2106.g84279 ⟨a84278, trivial, trivial, trivial⟩

theorem a84280 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2107.g84280 ⟨trivial, trivial, a84279, trivial⟩

theorem a84281 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2107.g84281 ⟨trivial, trivial, a84280, trivial⟩

theorem a84282 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2107.g84282 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84283 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2107.g84283 ⟨a84282, a84281, trivial⟩

theorem a84284 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84284 ⟨trivial, a84283, trivial⟩

theorem a84285 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2107.g84285 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84286 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2107.g84286 ⟨a84285, trivial, trivial, trivial⟩

theorem a84287 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2107.g84287 ⟨trivial, trivial, a84286, trivial⟩

theorem a84288 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2107.g84288 ⟨trivial, trivial, trivial⟩

theorem a84289 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2107.g84289 ⟨trivial, a84288, a84287, trivial⟩

theorem a84290 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84290 ⟨trivial, a84289, trivial⟩

theorem a84291 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84291 ⟨trivial, a84290, trivial⟩

theorem a84292 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84292 ⟨trivial, a84291, trivial⟩

theorem a84293 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2107.g84293 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84294 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2107.g84294 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84295 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2107.g84295 ⟨trivial, trivial, trivial⟩

theorem a84296 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2107.g84296 ⟨trivial, trivial, a84295, trivial⟩

theorem a84297 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84297 ⟨trivial, a84296, trivial⟩

theorem a84298 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2107.g84298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84299 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 103 Block2107.g84299 ⟨a84298, a84297, trivial, trivial, a84294, a84293, trivial, trivial, trivial, trivial⟩

theorem a84300 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2107.g84300 ⟨a84299, a84292, trivial, trivial, a84284, trivial⟩

theorem a84301 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2107.g84301 ⟨a84300, trivial, trivial⟩

theorem a84302 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2107.g84302 ⟨trivial, trivial, trivial, trivial⟩

theorem a84303 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84303 ⟨trivial, a84302, trivial⟩

theorem a84304 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2107.g84304 ⟨trivial, trivial, a84303, trivial⟩

theorem a84305 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2107.g84305 ⟨trivial, trivial, trivial, trivial⟩

theorem a84306 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84306 ⟨trivial, a84305, trivial⟩

theorem a84307 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84307 ⟨trivial, a84306, trivial⟩

theorem a84308 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84308 ⟨trivial, a84307, trivial⟩

theorem a84309 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2107.g84309 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84310 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 991 Block2107.g84310 ⟨trivial, trivial, trivial, trivial, a84309, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84311 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2107.g84311 ⟨a84310, a84308, trivial, trivial, a84304, trivial⟩

theorem a84312 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2107.g84312 ⟨a84311, trivial, trivial⟩

theorem a84313 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84313 ⟨trivial, a84312, trivial⟩

theorem a84314 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2107.g84314 ⟨trivial, trivial, trivial⟩

theorem a84315 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84315 ⟨trivial, a84314, trivial⟩

theorem a84316 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2107.g84316 ⟨trivial, a84315, trivial⟩

theorem a84317 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2107.g84317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84318 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2107.g84318 ⟨a84317, a84316, trivial, trivial⟩

theorem a84319 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2107.g84319 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
