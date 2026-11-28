module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1890_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_26_gram1891_run0 : Option (Grid 12) := box27686_26_gram1891_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1891_run0_eq : (box27686_26_gram1890_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_26_gram1891_run0 := by decide +kernel

private theorem box27686_26_gram1891_run : box27686_26_gram1890_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_26_gram1891_run0 :=
  box27686_26_gram1891_run0_eq

private def box27686_26_gram1891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1891_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram1891_left : Option (Grid 12) := box27686_26_gram1891_leftRows.map Grid.ofRows
private theorem box27686_26_gram1891_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1891_run0 0 0 1 10 (152183712950925) false = box27686_26_gram1891_left := by decide +kernel

private def box27686_26_gram1891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1891_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram1891_right : Option (Grid 12) := box27686_26_gram1891_rightRows.map Grid.ofRows
private theorem box27686_26_gram1891_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1891_run0 0 0 1 10 (152183712950925) true = box27686_26_gram1891_right := by decide +kernel

private theorem box27686_26_gram1892_run : box27686_26_gram1891_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1891_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1891_left

private def box27686_26_gram1892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1891_left 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1892_left : Option (Grid 12) := box27686_26_gram1892_leftRows.map Grid.ofRows
private theorem box27686_26_gram1892_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1891_left 0 0 1 7 (-84002507784966) false = box27686_26_gram1892_left := by decide +kernel

private def box27686_26_gram1892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1891_left 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1892_right : Option (Grid 12) := box27686_26_gram1892_rightRows.map Grid.ofRows
private theorem box27686_26_gram1892_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1891_left 0 0 1 7 (-84002507784966) true = box27686_26_gram1892_right := by decide +kernel

private def box27686_26_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1892_left.bind (run row27686Orientation.signs 14 0x984084a787a380a3a073a051a3414031507375a1a471637143717031))).map Grid.toRows)
private def box27686_26_gram1893_run0 : Option (Grid 12) := box27686_26_gram1893_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1893_run0_eq : (box27686_26_gram1892_left.bind (run row27686Orientation.signs 14 0x984084a787a380a3a073a051a3414031507375a1a471637143717031)) = box27686_26_gram1893_run0 := by decide +kernel

private theorem box27686_26_gram1893_run : box27686_26_gram1892_left.bind (run row27686Orientation.signs 14 0x984084a787a380a3a073a051a3414031507375a1a471637143717031) = box27686_26_gram1893_run0 :=
  box27686_26_gram1893_run0_eq

private def box27686_26_gram1893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1893_run0 0 0 3 7 (49586486333752) false).map Grid.toRows)
private def box27686_26_gram1893_left : Option (Grid 12) := box27686_26_gram1893_leftRows.map Grid.ofRows
private theorem box27686_26_gram1893_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1893_run0 0 0 3 7 (49586486333752) false = box27686_26_gram1893_left := by decide +kernel

private def box27686_26_gram1893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1893_run0 0 0 3 7 (49586486333752) true).map Grid.toRows)
private def box27686_26_gram1893_right : Option (Grid 12) := box27686_26_gram1893_rightRows.map Grid.ofRows
private theorem box27686_26_gram1893_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1893_run0 0 0 3 7 (49586486333752) true = box27686_26_gram1893_right := by decide +kernel

private def box27686_26_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1893_left.bind (run row27686Orientation.signs 9 0x21733270a940914363725371437170313270))).map Grid.toRows)
private def box27686_26_gram1894_run0 : Option (Grid 12) := box27686_26_gram1894_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1894_run0_eq : (box27686_26_gram1893_left.bind (run row27686Orientation.signs 9 0x21733270a940914363725371437170313270)) = box27686_26_gram1894_run0 := by decide +kernel

private theorem box27686_26_gram1894_run : box27686_26_gram1893_left.bind (run row27686Orientation.signs 9 0x21733270a940914363725371437170313270) = box27686_26_gram1894_run0 :=
  box27686_26_gram1894_run0_eq

private def box27686_26_gram1894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1894_run0 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram1894_left : Option (Grid 12) := box27686_26_gram1894_leftRows.map Grid.ofRows
private theorem box27686_26_gram1894_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1894_run0 0 0 1 10 (146524557457807) false = box27686_26_gram1894_left := by decide +kernel

private def box27686_26_gram1894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1894_run0 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram1894_right : Option (Grid 12) := box27686_26_gram1894_rightRows.map Grid.ofRows
private theorem box27686_26_gram1894_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1894_run0 0 0 1 10 (146524557457807) true = box27686_26_gram1894_right := by decide +kernel

private def box27686_26_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1894_left.bind (run row27686Orientation.signs 32 0x218661a5216561828261a62186b961a598a396a382a38193a9839873a27382735273a65363525371a34132a0a9409140a67597a387a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1895_run0 : Option (Grid 12) := box27686_26_gram1895_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1895_run0_eq : (box27686_26_gram1894_left.bind (run row27686Orientation.signs 32 0x218661a5216561828261a62186b961a598a396a382a38193a9839873a27382735273a65363525371a34132a0a9409140a67597a387a390a3a9835273a07375a1a471a051a341)) = box27686_26_gram1895_run0 := by decide +kernel

private def box27686_26_gram1895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1895_run0.bind (run row27686Orientation.signs 3 0x218661a52165))).map Grid.toRows)
private def box27686_26_gram1895_run32 : Option (Grid 12) := box27686_26_gram1895_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1895_run32_eq : (box27686_26_gram1895_run0.bind (run row27686Orientation.signs 3 0x218661a52165)) = box27686_26_gram1895_run32 := by decide +kernel

private theorem box27686_26_gram1895_run : box27686_26_gram1894_left.bind (run row27686Orientation.signs 35 0x218661a5216561828261a62186b961a598a396a382a38193a9839873a27382735273a65363525371a34132a0a9409140a67597a387a390a3a9835273a07375a1a471a051a341) = box27686_26_gram1895_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x218661a5216561828261a62186b961a598a396a382a38193a9839873a27382735273a65363525371a34132a0a9409140a67597a387a390a3a9835273a07375a1a471a051a341 box27686_26_gram1895_run0_eq (box27686_26_gram1895_run32_eq)

def box27686_26_gram1895 : Tree 12 := .close 35 0x218661a5216561828261a62186b961a598a396a382a38193a9839873a27382735273a65363525371a34132a0a9409140a67597a387a390a3a9835273a07375a1a471a051a341
private theorem box27686_26_gram1895_checked : box27686_26_gram1895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1894_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1895_run (by decide +kernel)

private def box27686_26_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1894_right.bind (run row27686Orientation.signs 32 0x98b696a5987395739571a6218621a9409740914086b961a587a396a382a390a38193a9839873a2738273a65363525371a341403132a0a9409740914043a7a67587a3a2735273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1896_run0 : Option (Grid 12) := box27686_26_gram1896_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1896_run0_eq : (box27686_26_gram1894_right.bind (run row27686Orientation.signs 32 0x98b696a5987395739571a6218621a9409740914086b961a587a396a382a390a38193a9839873a2738273a65363525371a341403132a0a9409740914043a7a67587a3a2735273a07375a182a1a471a051a341)) = box27686_26_gram1896_run0 := by decide +kernel

private def box27686_26_gram1896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1896_run0.bind (run row27686Orientation.signs 9 0x98b696a5987395739571a6218621a9409740))).map Grid.toRows)
private def box27686_26_gram1896_run32 : Option (Grid 12) := box27686_26_gram1896_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1896_run32_eq : (box27686_26_gram1896_run0.bind (run row27686Orientation.signs 9 0x98b696a5987395739571a6218621a9409740)) = box27686_26_gram1896_run32 := by decide +kernel

private theorem box27686_26_gram1896_run : box27686_26_gram1894_right.bind (run row27686Orientation.signs 41 0x98b696a5987395739571a6218621a9409740914086b961a587a396a382a390a38193a9839873a2738273a65363525371a341403132a0a9409740914043a7a67587a3a2735273a07375a182a1a471a051a341) = box27686_26_gram1896_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b696a5987395739571a6218621a9409740914086b961a587a396a382a390a38193a9839873a2738273a65363525371a341403132a0a9409740914043a7a67587a3a2735273a07375a182a1a471a051a341 box27686_26_gram1896_run0_eq (box27686_26_gram1896_run32_eq)

def box27686_26_gram1896 : Tree 12 := .close 41 0x98b696a5987395739571a6218621a9409740914086b961a587a396a382a390a38193a9839873a2738273a65363525371a341403132a0a9409740914043a7a67587a3a2735273a07375a182a1a471a051a341
private theorem box27686_26_gram1896_checked : box27686_26_gram1896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1894_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1896_run (by decide +kernel)

def box27686_26_gram1894 : Tree 12 := .split 9 0x21733270a940914363725371437170313270 1 10 (146524557457807) box27686_26_gram1895 box27686_26_gram1896
private theorem box27686_26_gram1894_checked : box27686_26_gram1894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1893_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1894_run box27686_26_gram1894_left_eq box27686_26_gram1894_right_eq box27686_26_gram1895_checked box27686_26_gram1896_checked

private def box27686_26_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1893_right.bind (run row27686Orientation.signs 20 0x87939873a94090a3879332a0a940974087a32173a073a34140313270637263715371437170313270))).map Grid.toRows)
private def box27686_26_gram1897_run0 : Option (Grid 12) := box27686_26_gram1897_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1897_run0_eq : (box27686_26_gram1893_right.bind (run row27686Orientation.signs 20 0x87939873a94090a3879332a0a940974087a32173a073a34140313270637263715371437170313270)) = box27686_26_gram1897_run0 := by decide +kernel

private theorem box27686_26_gram1897_run : box27686_26_gram1893_right.bind (run row27686Orientation.signs 20 0x87939873a94090a3879332a0a940974087a32173a073a34140313270637263715371437170313270) = box27686_26_gram1897_run0 :=
  box27686_26_gram1897_run0_eq

private def box27686_26_gram1897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1897_run0 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram1897_left : Option (Grid 12) := box27686_26_gram1897_leftRows.map Grid.ofRows
private theorem box27686_26_gram1897_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1897_run0 0 0 1 10 (146524557457807) false = box27686_26_gram1897_left := by decide +kernel

private def box27686_26_gram1897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1897_run0 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram1897_right : Option (Grid 12) := box27686_26_gram1897_rightRows.map Grid.ofRows
private theorem box27686_26_gram1897_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1897_run0 0 0 1 10 (146524557457807) true = box27686_26_gram1897_right := by decide +kernel

private def box27686_26_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1897_left.bind (run row27686Orientation.signs 32 0x52b65286b2a3b573857382735273b7928571862192a032a021a086b9b39861a598a387a396a382a387938193a9839873a27382739173a073a653914363525371a34132a0a940974043a7a67597a387a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1898_run0 : Option (Grid 12) := box27686_26_gram1898_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1898_run0_eq : (box27686_26_gram1897_left.bind (run row27686Orientation.signs 32 0x52b65286b2a3b573857382735273b7928571862192a032a021a086b9b39861a598a387a396a382a387938193a9839873a27382739173a073a653914363525371a34132a0a940974043a7a67597a387a390a3a9835273a07375a1a471a051a341)) = box27686_26_gram1898_run0 := by decide +kernel

private def box27686_26_gram1898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1898_run0.bind (run row27686Orientation.signs 16 0x52b65286b2a3b573857382735273b7928571862192a032a021a086b9b39861a5))).map Grid.toRows)
private def box27686_26_gram1898_run32 : Option (Grid 12) := box27686_26_gram1898_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1898_run32_eq : (box27686_26_gram1898_run0.bind (run row27686Orientation.signs 16 0x52b65286b2a3b573857382735273b7928571862192a032a021a086b9b39861a5)) = box27686_26_gram1898_run32 := by decide +kernel

private theorem box27686_26_gram1898_run : box27686_26_gram1897_left.bind (run row27686Orientation.signs 48 0x52b65286b2a3b573857382735273b7928571862192a032a021a086b9b39861a598a387a396a382a387938193a9839873a27382739173a073a653914363525371a34132a0a940974043a7a67597a387a390a3a9835273a07375a1a471a051a341) = box27686_26_gram1898_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b65286b2a3b573857382735273b7928571862192a032a021a086b9b39861a598a387a396a382a387938193a9839873a27382739173a073a653914363525371a34132a0a940974043a7a67597a387a390a3a9835273a07375a1a471a051a341 box27686_26_gram1898_run0_eq (box27686_26_gram1898_run32_eq)

def box27686_26_gram1898 : Tree 12 := .close 48 0x52b65286b2a3b573857382735273b7928571862192a032a021a086b9b39861a598a387a396a382a387938193a9839873a27382739173a073a653914363525371a34132a0a940974043a7a67597a387a390a3a9835273a07375a1a471a051a341
private theorem box27686_26_gram1898_checked : box27686_26_gram1898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1897_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1898_run (by decide +kernel)

private def box27686_26_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1897_right.bind (run row27686Orientation.signs 32 0x98b698a396a398736352a341a6218621a94086b943a761a587a396a382a390a38193a9839873a273827352732173a073a653914363525371a34132a043a7a67587a3a273527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1899_run0 : Option (Grid 12) := box27686_26_gram1899_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1899_run0_eq : (box27686_26_gram1897_right.bind (run row27686Orientation.signs 32 0x98b698a396a398736352a341a6218621a94086b943a761a587a396a382a390a38193a9839873a273827352732173a073a653914363525371a34132a043a7a67587a3a273527375a182a1a471a051a341)) = box27686_26_gram1899_run0 := by decide +kernel

private def box27686_26_gram1899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1899_run0.bind (run row27686Orientation.signs 8 0x98b698a396a398736352a341a6218621))).map Grid.toRows)
private def box27686_26_gram1899_run32 : Option (Grid 12) := box27686_26_gram1899_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1899_run32_eq : (box27686_26_gram1899_run0.bind (run row27686Orientation.signs 8 0x98b698a396a398736352a341a6218621)) = box27686_26_gram1899_run32 := by decide +kernel

private theorem box27686_26_gram1899_run : box27686_26_gram1897_right.bind (run row27686Orientation.signs 40 0x98b698a396a398736352a341a6218621a94086b943a761a587a396a382a390a38193a9839873a273827352732173a073a653914363525371a34132a043a7a67587a3a273527375a182a1a471a051a341) = box27686_26_gram1899_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b698a396a398736352a341a6218621a94086b943a761a587a396a382a390a38193a9839873a273827352732173a073a653914363525371a34132a043a7a67587a3a273527375a182a1a471a051a341 box27686_26_gram1899_run0_eq (box27686_26_gram1899_run32_eq)

def box27686_26_gram1899 : Tree 12 := .close 40 0x98b698a396a398736352a341a6218621a94086b943a761a587a396a382a390a38193a9839873a273827352732173a073a653914363525371a34132a043a7a67587a3a273527375a182a1a471a051a341
private theorem box27686_26_gram1899_checked : box27686_26_gram1899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1897_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1899_run (by decide +kernel)

def box27686_26_gram1897 : Tree 12 := .split 20 0x87939873a94090a3879332a0a940974087a32173a073a34140313270637263715371437170313270 1 10 (146524557457807) box27686_26_gram1898 box27686_26_gram1899
private theorem box27686_26_gram1897_checked : box27686_26_gram1897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1893_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1897_run box27686_26_gram1897_left_eq box27686_26_gram1897_right_eq box27686_26_gram1898_checked box27686_26_gram1899_checked

def box27686_26_gram1893 : Tree 12 := .split 14 0x984084a787a380a3a073a051a3414031507375a1a471637143717031 3 7 (49586486333752) box27686_26_gram1894 box27686_26_gram1897
private theorem box27686_26_gram1893_checked : box27686_26_gram1893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1892_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1893_run box27686_26_gram1893_left_eq box27686_26_gram1893_right_eq box27686_26_gram1894_checked box27686_26_gram1897_checked

private def box27686_26_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1892_right.bind (run row27686Orientation.signs 5 0x87a375a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram1900_run0 : Option (Grid 12) := box27686_26_gram1900_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1900_run0_eq : (box27686_26_gram1892_right.bind (run row27686Orientation.signs 5 0x87a375a1a471a3717031)) = box27686_26_gram1900_run0 := by decide +kernel

private theorem box27686_26_gram1900_run : box27686_26_gram1892_right.bind (run row27686Orientation.signs 5 0x87a375a1a471a3717031) = box27686_26_gram1900_run0 :=
  box27686_26_gram1900_run0_eq

private def box27686_26_gram1900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1900_run0 0 0 3 7 (49586486333752) false).map Grid.toRows)
private def box27686_26_gram1900_left : Option (Grid 12) := box27686_26_gram1900_leftRows.map Grid.ofRows
private theorem box27686_26_gram1900_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1900_run0 0 0 3 7 (49586486333752) false = box27686_26_gram1900_left := by decide +kernel

private def box27686_26_gram1900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1900_run0 0 0 3 7 (49586486333752) true).map Grid.toRows)
private def box27686_26_gram1900_right : Option (Grid 12) := box27686_26_gram1900_rightRows.map Grid.ofRows
private theorem box27686_26_gram1900_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1900_run0 0 0 3 7 (49586486333752) true = box27686_26_gram1900_right := by decide +kernel

private def box27686_26_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1900_left.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a59671a62186217621974086b961a58193987382739143904387a196714031a62176219740914043a761a587a381939873a27391439043a3414031a6219740914043a761a5a273904376a2a3414031a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a3715371973170313270))).map Grid.toRows)
private def box27686_26_gram1901_run0 : Option (Grid 12) := box27686_26_gram1901_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1901_run0_eq : (box27686_26_gram1900_left.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a59671a62186217621974086b961a58193987382739143904387a196714031a62176219740914043a761a587a381939873a27391439043a3414031a6219740914043a761a5a273904376a2a3414031a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a3715371973170313270)) = box27686_26_gram1901_run0 := by decide +kernel

private def box27686_26_gram1901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1901_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a59671a62186217621974086b961a58193987382739143904387a196714031a62176219740914043a761a587a381939873a27391439043a3414031a6219740914043a761a5))).map Grid.toRows)
private def box27686_26_gram1901_run32 : Option (Grid 12) := box27686_26_gram1901_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1901_run32_eq : (box27686_26_gram1901_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a59671a62186217621974086b961a58193987382739143904387a196714031a62176219740914043a761a587a381939873a27391439043a3414031a6219740914043a761a5)) = box27686_26_gram1901_run32 := by decide +kernel

private def box27686_26_gram1901_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1901_run32.bind (run row27686Orientation.signs 9 0x81628691826186b996b898b661a59671a621))).map Grid.toRows)
private def box27686_26_gram1901_run64 : Option (Grid 12) := box27686_26_gram1901_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1901_run64_eq : (box27686_26_gram1901_run32.bind (run row27686Orientation.signs 9 0x81628691826186b996b898b661a59671a621)) = box27686_26_gram1901_run64 := by decide +kernel

private theorem box27686_26_gram1901_run : box27686_26_gram1900_left.bind (run row27686Orientation.signs 73 0x81628691826186b996b898b661a59671a62186217621974086b961a58193987382739143904387a196714031a62176219740914043a761a587a381939873a27391439043a3414031a6219740914043a761a5a273904376a2a3414031a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a3715371973170313270) = box27686_26_gram1901_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x81628691826186b996b898b661a59671a62186217621974086b961a58193987382739143904387a196714031a62176219740914043a761a587a381939873a27391439043a3414031a6219740914043a761a5a273904376a2a3414031a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a3715371973170313270 box27686_26_gram1901_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x81628691826186b996b898b661a59671a62186217621974086b961a58193987382739143904387a196714031a62176219740914043a761a587a381939873a27391439043a3414031a6219740914043a761a5 box27686_26_gram1901_run32_eq (box27686_26_gram1901_run64_eq))

def box27686_26_gram1901 : Tree 12 := .close 73 0x81628691826186b996b898b661a59671a62186217621974086b961a58193987382739143904387a196714031a62176219740914043a761a587a381939873a27391439043a3414031a6219740914043a761a5a273904376a2a3414031a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a3715371973170313270
private theorem box27686_26_gram1901_checked : box27686_26_gram1901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1900_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1901_run (by decide +kernel)

private def box27686_26_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1900_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a6218621762186b961a581939873827391439671a62176219740914043a761a587a391439043a3414031a62143a761a5a273a341a621984084a743a761a587a38493a27321738073a65376536352a34140313270984084a743a787a3527380736372a371537170313270))).map Grid.toRows)
private def box27686_26_gram1902_run0 : Option (Grid 12) := box27686_26_gram1902_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1902_run0_eq : (box27686_26_gram1900_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a6218621762186b961a581939873827391439671a62176219740914043a761a587a391439043a3414031a62143a761a5a273a341a621984084a743a761a587a38493a27321738073a65376536352a34140313270984084a743a787a3527380736372a371537170313270)) = box27686_26_gram1902_run0 := by decide +kernel

private def box27686_26_gram1902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1902_run0.bind (run row27686Orientation.signs 29 0x8691862186b996b898b661a596718261a6218621762186b961a581939873827391439671a62176219740914043a761a587a391439043a3414031))).map Grid.toRows)
private def box27686_26_gram1902_run32 : Option (Grid 12) := box27686_26_gram1902_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1902_run32_eq : (box27686_26_gram1902_run0.bind (run row27686Orientation.signs 29 0x8691862186b996b898b661a596718261a6218621762186b961a581939873827391439671a62176219740914043a761a587a391439043a3414031)) = box27686_26_gram1902_run32 := by decide +kernel

private theorem box27686_26_gram1902_run : box27686_26_gram1900_right.bind (run row27686Orientation.signs 61 0x8691862186b996b898b661a596718261a6218621762186b961a581939873827391439671a62176219740914043a761a587a391439043a3414031a62143a761a5a273a341a621984084a743a761a587a38493a27321738073a65376536352a34140313270984084a743a787a3527380736372a371537170313270) = box27686_26_gram1902_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x8691862186b996b898b661a596718261a6218621762186b961a581939873827391439671a62176219740914043a761a587a391439043a3414031a62143a761a5a273a341a621984084a743a761a587a38493a27321738073a65376536352a34140313270984084a743a787a3527380736372a371537170313270 box27686_26_gram1902_run0_eq (box27686_26_gram1902_run32_eq)

def box27686_26_gram1902 : Tree 12 := .close 61 0x8691862186b996b898b661a596718261a6218621762186b961a581939873827391439671a62176219740914043a761a587a391439043a3414031a62143a761a5a273a341a621984084a743a761a587a38493a27321738073a65376536352a34140313270984084a743a787a3527380736372a371537170313270
private theorem box27686_26_gram1902_checked : box27686_26_gram1902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1900_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1902_run (by decide +kernel)

def box27686_26_gram1900 : Tree 12 := .split 5 0x87a375a1a471a3717031 3 7 (49586486333752) box27686_26_gram1901 box27686_26_gram1902
private theorem box27686_26_gram1900_checked : box27686_26_gram1900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1892_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1900_run box27686_26_gram1900_left_eq box27686_26_gram1900_right_eq box27686_26_gram1901_checked box27686_26_gram1902_checked

def box27686_26_gram1892 : Tree 12 := .split 0 0x0 1 7 (-84002507784966) box27686_26_gram1893 box27686_26_gram1900
private theorem box27686_26_gram1892_checked : box27686_26_gram1892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1891_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1892_run box27686_26_gram1892_left_eq box27686_26_gram1892_right_eq box27686_26_gram1893_checked box27686_26_gram1900_checked

private def box27686_26_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1891_right.bind (run row27686Orientation.signs 8 0x403143a787a3a34143a787a1a471a341))).map Grid.toRows)
private def box27686_26_gram1903_run0 : Option (Grid 12) := box27686_26_gram1903_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1903_run0_eq : (box27686_26_gram1891_right.bind (run row27686Orientation.signs 8 0x403143a787a3a34143a787a1a471a341)) = box27686_26_gram1903_run0 := by decide +kernel

private theorem box27686_26_gram1903_run : box27686_26_gram1891_right.bind (run row27686Orientation.signs 8 0x403143a787a3a34143a787a1a471a341) = box27686_26_gram1903_run0 :=
  box27686_26_gram1903_run0_eq

private def box27686_26_gram1903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1903_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1903_left : Option (Grid 12) := box27686_26_gram1903_leftRows.map Grid.ofRows
private theorem box27686_26_gram1903_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1903_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1903_left := by decide +kernel

private def box27686_26_gram1903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1903_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1903_right : Option (Grid 12) := box27686_26_gram1903_rightRows.map Grid.ofRows
private theorem box27686_26_gram1903_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1903_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1903_right := by decide +kernel

private def box27686_26_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1903_left.bind (run row27686Orientation.signs 17 0xa34143a7a2735371a051a3413270984084a7a6758073507375a1a471637143717031))).map Grid.toRows)
private def box27686_26_gram1904_run0 : Option (Grid 12) := box27686_26_gram1904_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1904_run0_eq : (box27686_26_gram1903_left.bind (run row27686Orientation.signs 17 0xa34143a7a2735371a051a3413270984084a7a6758073507375a1a471637143717031)) = box27686_26_gram1904_run0 := by decide +kernel

private theorem box27686_26_gram1904_run : box27686_26_gram1903_left.bind (run row27686Orientation.signs 17 0xa34143a7a2735371a051a3413270984084a7a6758073507375a1a471637143717031) = box27686_26_gram1904_run0 :=
  box27686_26_gram1904_run0_eq

private def box27686_26_gram1904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1904_run0 0 0 3 7 (49586486333752) false).map Grid.toRows)
private def box27686_26_gram1904_left : Option (Grid 12) := box27686_26_gram1904_leftRows.map Grid.ofRows
private theorem box27686_26_gram1904_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1904_run0 0 0 3 7 (49586486333752) false = box27686_26_gram1904_left := by decide +kernel

private def box27686_26_gram1904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1904_run0 0 0 3 7 (49586486333752) true).map Grid.toRows)
private def box27686_26_gram1904_right : Option (Grid 12) := box27686_26_gram1904_rightRows.map Grid.ofRows
private theorem box27686_26_gram1904_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1904_run0 0 0 3 7 (49586486333752) true = box27686_26_gram1904_right := by decide +kernel

private def box27686_26_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1904_left.bind (run row27686Orientation.signs 32 0x5296967196b898b661a59671a6218621762186b961a596a392a3819398739573827391437692a621a9409740914043a761a587a396a390a3a273a073a653967263529571a3414031a9409740914043a792a390a352732173914376a26372a341403192a032a03270a940a07343717031))).map Grid.toRows)
private def box27686_26_gram1905_run0 : Option (Grid 12) := box27686_26_gram1905_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1905_run0_eq : (box27686_26_gram1904_left.bind (run row27686Orientation.signs 32 0x5296967196b898b661a59671a6218621762186b961a596a392a3819398739573827391437692a621a9409740914043a761a587a396a390a3a273a073a653967263529571a3414031a9409740914043a792a390a352732173914376a26372a341403192a032a03270a940a07343717031)) = box27686_26_gram1905_run0 := by decide +kernel

private def box27686_26_gram1905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1905_run0.bind (run row27686Orientation.signs 24 0x5296967196b898b661a59671a6218621762186b961a596a392a3819398739573827391437692a621a9409740914043a7))).map Grid.toRows)
private def box27686_26_gram1905_run32 : Option (Grid 12) := box27686_26_gram1905_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1905_run32_eq : (box27686_26_gram1905_run0.bind (run row27686Orientation.signs 24 0x5296967196b898b661a59671a6218621762186b961a596a392a3819398739573827391437692a621a9409740914043a7)) = box27686_26_gram1905_run32 := by decide +kernel

private theorem box27686_26_gram1905_run : box27686_26_gram1904_left.bind (run row27686Orientation.signs 56 0x5296967196b898b661a59671a6218621762186b961a596a392a3819398739573827391437692a621a9409740914043a761a587a396a390a3a273a073a653967263529571a3414031a9409740914043a792a390a352732173914376a26372a341403192a032a03270a940a07343717031) = box27686_26_gram1905_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x5296967196b898b661a59671a6218621762186b961a596a392a3819398739573827391437692a621a9409740914043a761a587a396a390a3a273a073a653967263529571a3414031a9409740914043a792a390a352732173914376a26372a341403192a032a03270a940a07343717031 box27686_26_gram1905_run0_eq (box27686_26_gram1905_run32_eq)

def box27686_26_gram1905 : Tree 12 := .close 56 0x5296967196b898b661a59671a6218621762186b961a596a392a3819398739573827391437692a621a9409740914043a761a587a396a390a3a273a073a653967263529571a3414031a9409740914043a792a390a352732173914376a26372a341403192a032a03270a940a07343717031
private theorem box27686_26_gram1905_checked : box27686_26_gram1905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1904_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1905_run (by decide +kernel)

private def box27686_26_gram1906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1904_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b996b861a590a3914396714031a6218621762186b943a761a596a381939873a2738273217376926352a62192a032a0a9409740914061a587a396a392a390a3a27352732173a073a6536352a341403132a0a94043a7a2735273a0739143637263715371703132a0))).map Grid.toRows)
private def box27686_26_gram1906_run0 : Option (Grid 12) := box27686_26_gram1906_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1906_run0_eq : (box27686_26_gram1904_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b996b861a590a3914396714031a6218621762186b943a761a596a381939873a2738273217376926352a62192a032a0a9409740914061a587a396a392a390a3a27352732173a073a6536352a341403132a0a94043a7a2735273a0739143637263715371703132a0)) = box27686_26_gram1906_run0 := by decide +kernel

private def box27686_26_gram1906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1906_run0.bind (run row27686Orientation.signs 27 0x98b698739671862176219740914086b996b861a590a3914396714031a6218621762186b943a761a596a381939873a273827321737692))).map Grid.toRows)
private def box27686_26_gram1906_run32 : Option (Grid 12) := box27686_26_gram1906_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1906_run32_eq : (box27686_26_gram1906_run0.bind (run row27686Orientation.signs 27 0x98b698739671862176219740914086b996b861a590a3914396714031a6218621762186b943a761a596a381939873a273827321737692)) = box27686_26_gram1906_run32 := by decide +kernel

private theorem box27686_26_gram1906_run : box27686_26_gram1904_right.bind (run row27686Orientation.signs 59 0x98b698739671862176219740914086b996b861a590a3914396714031a6218621762186b943a761a596a381939873a2738273217376926352a62192a032a0a9409740914061a587a396a392a390a3a27352732173a073a6536352a341403132a0a94043a7a2735273a0739143637263715371703132a0) = box27686_26_gram1906_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b698739671862176219740914086b996b861a590a3914396714031a6218621762186b943a761a596a381939873a2738273217376926352a62192a032a0a9409740914061a587a396a392a390a3a27352732173a073a6536352a341403132a0a94043a7a2735273a0739143637263715371703132a0 box27686_26_gram1906_run0_eq (box27686_26_gram1906_run32_eq)

def box27686_26_gram1906 : Tree 12 := .close 59 0x98b698739671862176219740914086b996b861a590a3914396714031a6218621762186b943a761a596a381939873a2738273217376926352a62192a032a0a9409740914061a587a396a392a390a3a27352732173a073a6536352a341403132a0a94043a7a2735273a0739143637263715371703132a0
private theorem box27686_26_gram1906_checked : box27686_26_gram1906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1904_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1906_run (by decide +kernel)

def box27686_26_gram1904 : Tree 12 := .split 17 0xa34143a7a2735371a051a3413270984084a7a6758073507375a1a471637143717031 3 7 (49586486333752) box27686_26_gram1905 box27686_26_gram1906
private theorem box27686_26_gram1904_checked : box27686_26_gram1904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1903_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1904_run box27686_26_gram1904_left_eq box27686_26_gram1904_right_eq box27686_26_gram1905_checked box27686_26_gram1906_checked

private def box27686_26_gram1907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1903_right.bind (run row27686Orientation.signs 13 0xa34143a7a341984084a743a7a675807387a175a1a47163717031))).map Grid.toRows)
private def box27686_26_gram1907_run0 : Option (Grid 12) := box27686_26_gram1907_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1907_run0_eq : (box27686_26_gram1903_right.bind (run row27686Orientation.signs 13 0xa34143a7a341984084a743a7a675807387a175a1a47163717031)) = box27686_26_gram1907_run0 := by decide +kernel

private theorem box27686_26_gram1907_run : box27686_26_gram1903_right.bind (run row27686Orientation.signs 13 0xa34143a7a341984084a743a7a675807387a175a1a47163717031) = box27686_26_gram1907_run0 :=
  box27686_26_gram1907_run0_eq

private def box27686_26_gram1907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1907_run0 0 0 3 7 (49586486333752) false).map Grid.toRows)
private def box27686_26_gram1907_left : Option (Grid 12) := box27686_26_gram1907_leftRows.map Grid.ofRows
private theorem box27686_26_gram1907_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1907_run0 0 0 3 7 (49586486333752) false = box27686_26_gram1907_left := by decide +kernel

private def box27686_26_gram1907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1907_run0 0 0 3 7 (49586486333752) true).map Grid.toRows)
private def box27686_26_gram1907_right : Option (Grid 12) := box27686_26_gram1907_rightRows.map Grid.ofRows
private theorem box27686_26_gram1907_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1907_run0 0 0 3 7 (49586486333752) true = box27686_26_gram1907_right := by decide +kernel

private def box27686_26_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1907_left.bind (run row27686Orientation.signs 32 0x9761762196b898b661a598739671a621862176219740914086b996a561a587a396a38193987382739143904376929571a3414031a62192a0a9409740914043a761a5a2732173a073a653914390436352a3414031327043a787a352736372537170313270))).map Grid.toRows)
private def box27686_26_gram1908_run0 : Option (Grid 12) := box27686_26_gram1908_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1908_run0_eq : (box27686_26_gram1907_left.bind (run row27686Orientation.signs 32 0x9761762196b898b661a598739671a621862176219740914086b996a561a587a396a38193987382739143904376929571a3414031a62192a0a9409740914043a761a5a2732173a073a653914390436352a3414031327043a787a352736372537170313270)) = box27686_26_gram1908_run0 := by decide +kernel

private def box27686_26_gram1908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1908_run0.bind (run row27686Orientation.signs 18 0x9761762196b898b661a598739671a621862176219740914086b996a561a587a396a38193))).map Grid.toRows)
private def box27686_26_gram1908_run32 : Option (Grid 12) := box27686_26_gram1908_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1908_run32_eq : (box27686_26_gram1908_run0.bind (run row27686Orientation.signs 18 0x9761762196b898b661a598739671a621862176219740914086b996a561a587a396a38193)) = box27686_26_gram1908_run32 := by decide +kernel

private theorem box27686_26_gram1908_run : box27686_26_gram1907_left.bind (run row27686Orientation.signs 50 0x9761762196b898b661a598739671a621862176219740914086b996a561a587a396a38193987382739143904376929571a3414031a62192a0a9409740914043a761a5a2732173a073a653914390436352a3414031327043a787a352736372537170313270) = box27686_26_gram1908_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x9761762196b898b661a598739671a621862176219740914086b996a561a587a396a38193987382739143904376929571a3414031a62192a0a9409740914043a761a5a2732173a073a653914390436352a3414031327043a787a352736372537170313270 box27686_26_gram1908_run0_eq (box27686_26_gram1908_run32_eq)

def box27686_26_gram1908 : Tree 12 := .close 50 0x9761762196b898b661a598739671a621862176219740914086b996a561a587a396a38193987382739143904376929571a3414031a62192a0a9409740914043a761a5a2732173a073a653914390436352a3414031327043a787a352736372537170313270
private theorem box27686_26_gram1908_checked : box27686_26_gram1908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1907_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1908_run (by decide +kernel)

private def box27686_26_gram1909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1907_right.bind (run row27686Orientation.signs 32 0x97617621974096b898b661a59143904396714031a6218621762186b943a796a561a581939873827376929571a62192a0a940974061a587a396a3a2732173a073a653914390436352a34140313270a94043a75273a07363726371537170313270))).map Grid.toRows)
private def box27686_26_gram1909_run0 : Option (Grid 12) := box27686_26_gram1909_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1909_run0_eq : (box27686_26_gram1907_right.bind (run row27686Orientation.signs 32 0x97617621974096b898b661a59143904396714031a6218621762186b943a796a561a581939873827376929571a62192a0a940974061a587a396a3a2732173a073a653914390436352a34140313270a94043a75273a07363726371537170313270)) = box27686_26_gram1909_run0 := by decide +kernel

private def box27686_26_gram1909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1909_run0.bind (run row27686Orientation.signs 16 0x97617621974096b898b661a59143904396714031a6218621762186b943a796a5))).map Grid.toRows)
private def box27686_26_gram1909_run32 : Option (Grid 12) := box27686_26_gram1909_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1909_run32_eq : (box27686_26_gram1909_run0.bind (run row27686Orientation.signs 16 0x97617621974096b898b661a59143904396714031a6218621762186b943a796a5)) = box27686_26_gram1909_run32 := by decide +kernel

private theorem box27686_26_gram1909_run : box27686_26_gram1907_right.bind (run row27686Orientation.signs 48 0x97617621974096b898b661a59143904396714031a6218621762186b943a796a561a581939873827376929571a62192a0a940974061a587a396a3a2732173a073a653914390436352a34140313270a94043a75273a07363726371537170313270) = box27686_26_gram1909_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x97617621974096b898b661a59143904396714031a6218621762186b943a796a561a581939873827376929571a62192a0a940974061a587a396a3a2732173a073a653914390436352a34140313270a94043a75273a07363726371537170313270 box27686_26_gram1909_run0_eq (box27686_26_gram1909_run32_eq)

def box27686_26_gram1909 : Tree 12 := .close 48 0x97617621974096b898b661a59143904396714031a6218621762186b943a796a561a581939873827376929571a62192a0a940974061a587a396a3a2732173a073a653914390436352a34140313270a94043a75273a07363726371537170313270
private theorem box27686_26_gram1909_checked : box27686_26_gram1909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1907_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1909_run (by decide +kernel)

def box27686_26_gram1907 : Tree 12 := .split 13 0xa34143a7a341984084a743a7a675807387a175a1a47163717031 3 7 (49586486333752) box27686_26_gram1908 box27686_26_gram1909
private theorem box27686_26_gram1907_checked : box27686_26_gram1907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1903_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1907_run box27686_26_gram1907_left_eq box27686_26_gram1907_right_eq box27686_26_gram1908_checked box27686_26_gram1909_checked

def box27686_26_gram1903 : Tree 12 := .split 8 0x403143a787a3a34143a787a1a471a341 1 7 (-84002507784966) box27686_26_gram1904 box27686_26_gram1907
private theorem box27686_26_gram1903_checked : box27686_26_gram1903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1891_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1903_run box27686_26_gram1903_left_eq box27686_26_gram1903_right_eq box27686_26_gram1904_checked box27686_26_gram1907_checked

def box27686_26_gram1891 : Tree 12 := .split 2 0x92303270 1 10 (152183712950925) box27686_26_gram1892 box27686_26_gram1903
theorem box27686_26_gram1891_checked : box27686_26_gram1891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1890_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1891_run box27686_26_gram1891_left_eq box27686_26_gram1891_right_eq box27686_26_gram1892_checked box27686_26_gram1903_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
