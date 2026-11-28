module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram1115_run : box27686_17_gram1093_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1093_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1093_right

private def box27686_17_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1093_right 0 0 1 10 (184070452786755) false).map Grid.toRows)
private def box27686_17_gram1115_left : Option (Grid 12) := box27686_17_gram1115_leftRows.map Grid.ofRows
private theorem box27686_17_gram1115_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1093_right 0 0 1 10 (184070452786755) false = box27686_17_gram1115_left := by decide +kernel

private def box27686_17_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1093_right 0 0 1 10 (184070452786755) true).map Grid.toRows)
private def box27686_17_gram1115_right : Option (Grid 12) := box27686_17_gram1115_rightRows.map Grid.ofRows
private theorem box27686_17_gram1115_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1093_right 0 0 1 10 (184070452786755) true = box27686_17_gram1115_right := by decide +kernel

private theorem box27686_17_gram1116_run : box27686_17_gram1115_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1115_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1115_left

private def box27686_17_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1115_left 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram1116_left : Option (Grid 12) := box27686_17_gram1116_leftRows.map Grid.ofRows
private theorem box27686_17_gram1116_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1115_left 0 0 1 7 (-91901038730147) false = box27686_17_gram1116_left := by decide +kernel

private def box27686_17_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1115_left 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram1116_right : Option (Grid 12) := box27686_17_gram1116_rightRows.map Grid.ofRows
private theorem box27686_17_gram1116_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1115_left 0 0 1 7 (-91901038730147) true = box27686_17_gram1116_right := by decide +kernel

private def box27686_17_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1116_left.bind (run row27686Orientation.signs 19 0x435175a354715371a34143a775a35371a34143a7974195419173507375a1a471547175317031))).map Grid.toRows)
private def box27686_17_gram1117_run0 : Option (Grid 12) := box27686_17_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1117_run0_eq : (box27686_17_gram1116_left.bind (run row27686Orientation.signs 19 0x435175a354715371a34143a775a35371a34143a7974195419173507375a1a471547175317031)) = box27686_17_gram1117_run0 := by decide +kernel

private theorem box27686_17_gram1117_run : box27686_17_gram1116_left.bind (run row27686Orientation.signs 19 0x435175a354715371a34143a775a35371a34143a7974195419173507375a1a471547175317031) = box27686_17_gram1117_run0 :=
  box27686_17_gram1117_run0_eq

private def box27686_17_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1117_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram1117_left : Option (Grid 12) := box27686_17_gram1117_leftRows.map Grid.ofRows
private theorem box27686_17_gram1117_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1117_run0 0 0 3 7 (52111280490072) false = box27686_17_gram1117_left := by decide +kernel

private def box27686_17_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1117_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram1117_right : Option (Grid 12) := box27686_17_gram1117_rightRows.map Grid.ofRows
private theorem box27686_17_gram1117_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1117_run0 0 0 3 7 (52111280490072) true = box27686_17_gram1117_right := by decide +kernel

private def box27686_17_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1117_left.bind (run row27686Orientation.signs 32 0x43a775a3a273a451a341543132a043a7a273a0735371a451a3415431403132a043a775a3a273a451543132a05371a34143a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a0984043a7437575a38493a273807354715371a3415431403132a0984084a743a787a375a380a3a2735371a051a3417031))).map Grid.toRows)
private def box27686_17_gram1118_run0 : Option (Grid 12) := box27686_17_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1118_run0_eq : (box27686_17_gram1117_left.bind (run row27686Orientation.signs 32 0x43a775a3a273a451a341543132a043a7a273a0735371a451a3415431403132a043a775a3a273a451543132a05371a34143a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a0984043a7437575a38493a273807354715371a3415431403132a0984084a743a787a375a380a3a2735371a051a3417031)) = box27686_17_gram1118_run0 := by decide +kernel

private def box27686_17_gram1118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1118_run0.bind (run row27686Orientation.signs 32 0x43a775a3a273a451a341543132a043a7a273a0735371a451a3415431403132a043a775a3a273a451543132a05371a34143a775a3a2735371a451a341543132a0))).map Grid.toRows)
private def box27686_17_gram1118_run32 : Option (Grid 12) := box27686_17_gram1118_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1118_run32_eq : (box27686_17_gram1118_run0.bind (run row27686Orientation.signs 32 0x43a775a3a273a451a341543132a043a7a273a0735371a451a3415431403132a043a775a3a273a451543132a05371a34143a775a3a2735371a451a341543132a0)) = box27686_17_gram1118_run32 := by decide +kernel

private theorem box27686_17_gram1118_run : box27686_17_gram1117_left.bind (run row27686Orientation.signs 64 0x43a775a3a273a451a341543132a043a7a273a0735371a451a3415431403132a043a775a3a273a451543132a05371a34143a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a0984043a7437575a38493a273807354715371a3415431403132a0984084a743a787a375a380a3a2735371a051a3417031) = box27686_17_gram1118_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x43a775a3a273a451a341543132a043a7a273a0735371a451a3415431403132a043a775a3a273a451543132a05371a34143a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a0984043a7437575a38493a273807354715371a3415431403132a0984084a743a787a375a380a3a2735371a051a3417031 box27686_17_gram1118_run0_eq (box27686_17_gram1118_run32_eq)

private def box27686_17_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1118_run32 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram1118_left : Option (Grid 12) := box27686_17_gram1118_leftRows.map Grid.ofRows
private theorem box27686_17_gram1118_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1118_run32 0 0 1 7 (-103422215487223) false = box27686_17_gram1118_left := by decide +kernel

private def box27686_17_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1118_run32 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram1118_right : Option (Grid 12) := box27686_17_gram1118_rightRows.map Grid.ofRows
private theorem box27686_17_gram1118_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1118_run32 0 0 1 7 (-103422215487223) true = box27686_17_gram1118_right := by decide +kernel

private def box27686_17_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1118_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_17_gram1119_run0 : Option (Grid 12) := box27686_17_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1119_run0_eq : (box27686_17_gram1118_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_17_gram1119_run0 := by decide +kernel

private theorem box27686_17_gram1119_run : box27686_17_gram1118_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_17_gram1119_run0 :=
  box27686_17_gram1119_run0_eq

def box27686_17_gram1119 : Tree 12 := .close 2 0xa1757531
private theorem box27686_17_gram1119_checked : box27686_17_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1118_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1119_run (by decide +kernel)

private def box27686_17_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1118_right.bind (run row27686Orientation.signs 32 0x806260526081826186b996b898b661a59675827352738073a6218621762132a0954086b961a596a38193a97398739573a2738273217376a26352a62196a032a0a9409740914061a5a67575a390a3a973a27352732173a65391436352605253717051605154315031403132a0a940974043a761a5a67587a375a390a3a973a2735273a07353717051a3415031403132a0a940974043a775a390a3a973a273a07353717051a3415031403132a0a940974043a775a3a273a07390736372a471637153714371a3417031403132a09740))).map Grid.toRows)
private def box27686_17_gram1120_run0 : Option (Grid 12) := box27686_17_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1120_run0_eq : (box27686_17_gram1118_right.bind (run row27686Orientation.signs 32 0x806260526081826186b996b898b661a59675827352738073a6218621762132a0954086b961a596a38193a97398739573a2738273217376a26352a62196a032a0a9409740914061a5a67575a390a3a973a27352732173a65391436352605253717051605154315031403132a0a940974043a761a5a67587a375a390a3a973a2735273a07353717051a3415031403132a0a940974043a775a390a3a973a273a07353717051a3415031403132a0a940974043a775a3a273a07390736372a471637153714371a3417031403132a09740)) = box27686_17_gram1120_run0 := by decide +kernel

private def box27686_17_gram1120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1120_run0.bind (run row27686Orientation.signs 32 0x806260526081826186b996b898b661a59675827352738073a6218621762132a0954086b961a596a38193a97398739573a2738273217376a26352a62196a032a0a9409740914061a5a67575a390a3a973a27352732173a65391436352605253717051605154315031403132a0a940974043a761a5a67587a375a390a3a973a2735273a07353717051a34150314031))).map Grid.toRows)
private def box27686_17_gram1120_run32 : Option (Grid 12) := box27686_17_gram1120_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1120_run32_eq : (box27686_17_gram1120_run0.bind (run row27686Orientation.signs 32 0x806260526081826186b996b898b661a59675827352738073a6218621762132a0954086b961a596a38193a97398739573a2738273217376a26352a62196a032a0a9409740914061a5a67575a390a3a973a27352732173a65391436352605253717051605154315031403132a0a940974043a761a5a67587a375a390a3a973a2735273a07353717051a34150314031)) = box27686_17_gram1120_run32 := by decide +kernel

private def box27686_17_gram1120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1120_run32.bind (run row27686Orientation.signs 32 0x806260526081826186b996b898b661a59675827352738073a6218621762132a0954086b961a596a38193a97398739573a2738273217376a26352a62196a032a0a9409740914061a5a67575a390a3))).map Grid.toRows)
private def box27686_17_gram1120_run64 : Option (Grid 12) := box27686_17_gram1120_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1120_run64_eq : (box27686_17_gram1120_run32.bind (run row27686Orientation.signs 32 0x806260526081826186b996b898b661a59675827352738073a6218621762132a0954086b961a596a38193a97398739573a2738273217376a26352a62196a032a0a9409740914061a5a67575a390a3)) = box27686_17_gram1120_run64 := by decide +kernel

private def box27686_17_gram1120_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1120_run64.bind (run row27686Orientation.signs 7 0x806260526081826186b996b898b6))).map Grid.toRows)
private def box27686_17_gram1120_run96 : Option (Grid 12) := box27686_17_gram1120_run96Rows.map Grid.ofRows
private theorem box27686_17_gram1120_run96_eq : (box27686_17_gram1120_run64.bind (run row27686Orientation.signs 7 0x806260526081826186b996b898b6)) = box27686_17_gram1120_run96 := by decide +kernel

private theorem box27686_17_gram1120_run : box27686_17_gram1118_right.bind (run row27686Orientation.signs 103 0x806260526081826186b996b898b661a59675827352738073a6218621762132a0954086b961a596a38193a97398739573a2738273217376a26352a62196a032a0a9409740914061a5a67575a390a3a973a27352732173a65391436352605253717051605154315031403132a0a940974043a761a5a67587a375a390a3a973a2735273a07353717051a3415031403132a0a940974043a775a390a3a973a273a07353717051a3415031403132a0a940974043a775a3a273a07390736372a471637153714371a3417031403132a09740) = box27686_17_gram1120_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x806260526081826186b996b898b661a59675827352738073a6218621762132a0954086b961a596a38193a97398739573a2738273217376a26352a62196a032a0a9409740914061a5a67575a390a3a973a27352732173a65391436352605253717051605154315031403132a0a940974043a761a5a67587a375a390a3a973a2735273a07353717051a3415031403132a0a940974043a775a390a3a973a273a07353717051a3415031403132a0a940974043a775a3a273a07390736372a471637153714371a3417031403132a09740 box27686_17_gram1120_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x806260526081826186b996b898b661a59675827352738073a6218621762132a0954086b961a596a38193a97398739573a2738273217376a26352a62196a032a0a9409740914061a5a67575a390a3a973a27352732173a65391436352605253717051605154315031403132a0a940974043a761a5a67587a375a390a3a973a2735273a07353717051a34150314031 box27686_17_gram1120_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x806260526081826186b996b898b661a59675827352738073a6218621762132a0954086b961a596a38193a97398739573a2738273217376a26352a62196a032a0a9409740914061a5a67575a390a3 box27686_17_gram1120_run64_eq (box27686_17_gram1120_run96_eq)))

def box27686_17_gram1120 : Tree 12 := .close 103 0x806260526081826186b996b898b661a59675827352738073a6218621762132a0954086b961a596a38193a97398739573a2738273217376a26352a62196a032a0a9409740914061a5a67575a390a3a973a27352732173a65391436352605253717051605154315031403132a0a940974043a761a5a67587a375a390a3a973a2735273a07353717051a3415031403132a0a940974043a775a390a3a973a273a07353717051a3415031403132a0a940974043a775a3a273a07390736372a471637153714371a3417031403132a09740
private theorem box27686_17_gram1120_checked : box27686_17_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1118_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1120_run (by decide +kernel)

def box27686_17_gram1118 : Tree 12 := .split 64 0x43a775a3a273a451a341543132a043a7a273a0735371a451a3415431403132a043a775a3a273a451543132a05371a34143a775a3a2735371a451a341543132a043a775a3a2735371a451a341543132a0984043a7437575a38493a273807354715371a3415431403132a0984084a743a787a375a380a3a2735371a051a3417031 1 7 (-103422215487223) box27686_17_gram1119 box27686_17_gram1120
private theorem box27686_17_gram1118_checked : box27686_17_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1117_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1118_run box27686_17_gram1118_left_eq box27686_17_gram1118_right_eq box27686_17_gram1119_checked box27686_17_gram1120_checked

private def box27686_17_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1117_right.bind (run row27686Orientation.signs 6 0xa031a37575a35371a3417531))).map Grid.toRows)
private def box27686_17_gram1121_run0 : Option (Grid 12) := box27686_17_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1121_run0_eq : (box27686_17_gram1117_right.bind (run row27686Orientation.signs 6 0xa031a37575a35371a3417531)) = box27686_17_gram1121_run0 := by decide +kernel

private theorem box27686_17_gram1121_run : box27686_17_gram1117_right.bind (run row27686Orientation.signs 6 0xa031a37575a35371a3417531) = box27686_17_gram1121_run0 :=
  box27686_17_gram1121_run0_eq

def box27686_17_gram1121 : Tree 12 := .close 6 0xa031a37575a35371a3417531
private theorem box27686_17_gram1121_checked : box27686_17_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1117_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1121_run (by decide +kernel)

def box27686_17_gram1117 : Tree 12 := .split 19 0x435175a354715371a34143a775a35371a34143a7974195419173507375a1a471547175317031 3 7 (52111280490072) box27686_17_gram1118 box27686_17_gram1121
private theorem box27686_17_gram1117_checked : box27686_17_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1116_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1117_run box27686_17_gram1117_left_eq box27686_17_gram1117_right_eq box27686_17_gram1118_checked box27686_17_gram1121_checked

private def box27686_17_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1116_right.bind (run row27686Orientation.signs 4 0x923043a775a39731))).map Grid.toRows)
private def box27686_17_gram1122_run0 : Option (Grid 12) := box27686_17_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1122_run0_eq : (box27686_17_gram1116_right.bind (run row27686Orientation.signs 4 0x923043a775a39731)) = box27686_17_gram1122_run0 := by decide +kernel

private theorem box27686_17_gram1122_run : box27686_17_gram1116_right.bind (run row27686Orientation.signs 4 0x923043a775a39731) = box27686_17_gram1122_run0 :=
  box27686_17_gram1122_run0_eq

private def box27686_17_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1122_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram1122_left : Option (Grid 12) := box27686_17_gram1122_leftRows.map Grid.ofRows
private theorem box27686_17_gram1122_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1122_run0 0 0 3 7 (52111280490072) false = box27686_17_gram1122_left := by decide +kernel

private def box27686_17_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1122_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram1122_right : Option (Grid 12) := box27686_17_gram1122_rightRows.map Grid.ofRows
private theorem box27686_17_gram1122_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1122_run0 0 0 3 7 (52111280490072) true = box27686_17_gram1122_right := by decide +kernel

private def box27686_17_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1122_left.bind (run row27686Orientation.signs 5 0x5041403187a354714371))).map Grid.toRows)
private def box27686_17_gram1123_run0 : Option (Grid 12) := box27686_17_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1123_run0_eq : (box27686_17_gram1122_left.bind (run row27686Orientation.signs 5 0x5041403187a354714371)) = box27686_17_gram1123_run0 := by decide +kernel

private theorem box27686_17_gram1123_run : box27686_17_gram1122_left.bind (run row27686Orientation.signs 5 0x5041403187a354714371) = box27686_17_gram1123_run0 :=
  box27686_17_gram1123_run0_eq

private def box27686_17_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1123_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1123_left : Option (Grid 12) := box27686_17_gram1123_leftRows.map Grid.ofRows
private theorem box27686_17_gram1123_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1123_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram1123_left := by decide +kernel

private def box27686_17_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1123_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1123_right : Option (Grid 12) := box27686_17_gram1123_rightRows.map Grid.ofRows
private theorem box27686_17_gram1123_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1123_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram1123_right := by decide +kernel

private def box27686_17_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1123_left.bind (run row27686Orientation.signs 32 0x61a5a62161a596a3a62161a5a62161a5957396719571a621a9409740914061a58193a973987376a2a05190315031a621a9409740914061a5a67575a35371a0519031a62161a5a621914061a5a67575a3a65391436352403143a787a3a273827352735371a34143a787a375a3217363725371a3413270984084a743a787a375a3807387a1a47163715371a3417031))).map Grid.toRows)
private def box27686_17_gram1124_run0 : Option (Grid 12) := box27686_17_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1124_run0_eq : (box27686_17_gram1123_left.bind (run row27686Orientation.signs 32 0x61a5a62161a596a3a62161a5a62161a5957396719571a621a9409740914061a58193a973987376a2a05190315031a621a9409740914061a5a67575a35371a0519031a62161a5a621914061a5a67575a3a65391436352403143a787a3a273827352735371a34143a787a375a3217363725371a3413270984084a743a787a375a3807387a1a47163715371a3417031)) = box27686_17_gram1124_run0 := by decide +kernel

private def box27686_17_gram1124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1124_run0.bind (run row27686Orientation.signs 32 0x61a5a62161a596a3a62161a5a62161a5957396719571a621a9409740914061a58193a973987376a2a05190315031a621a9409740914061a5a67575a35371a0519031a62161a5a621914061a5a675))).map Grid.toRows)
private def box27686_17_gram1124_run32 : Option (Grid 12) := box27686_17_gram1124_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1124_run32_eq : (box27686_17_gram1124_run0.bind (run row27686Orientation.signs 32 0x61a5a62161a596a3a62161a5a62161a5957396719571a621a9409740914061a58193a973987376a2a05190315031a621a9409740914061a5a67575a35371a0519031a62161a5a621914061a5a675)) = box27686_17_gram1124_run32 := by decide +kernel

private def box27686_17_gram1124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1124_run32.bind (run row27686Orientation.signs 7 0x61a5a62161a596a3a62161a5a621))).map Grid.toRows)
private def box27686_17_gram1124_run64 : Option (Grid 12) := box27686_17_gram1124_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1124_run64_eq : (box27686_17_gram1124_run32.bind (run row27686Orientation.signs 7 0x61a5a62161a596a3a62161a5a621)) = box27686_17_gram1124_run64 := by decide +kernel

private theorem box27686_17_gram1124_run : box27686_17_gram1123_left.bind (run row27686Orientation.signs 71 0x61a5a62161a596a3a62161a5a62161a5957396719571a621a9409740914061a58193a973987376a2a05190315031a621a9409740914061a5a67575a35371a0519031a62161a5a621914061a5a67575a3a65391436352403143a787a3a273827352735371a34143a787a375a3217363725371a3413270984084a743a787a375a3807387a1a47163715371a3417031) = box27686_17_gram1124_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x61a5a62161a596a3a62161a5a62161a5957396719571a621a9409740914061a58193a973987376a2a05190315031a621a9409740914061a5a67575a35371a0519031a62161a5a621914061a5a67575a3a65391436352403143a787a3a273827352735371a34143a787a375a3217363725371a3413270984084a743a787a375a3807387a1a47163715371a3417031 box27686_17_gram1124_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x61a5a62161a596a3a62161a5a62161a5957396719571a621a9409740914061a58193a973987376a2a05190315031a621a9409740914061a5a67575a35371a0519031a62161a5a621914061a5a675 box27686_17_gram1124_run32_eq (box27686_17_gram1124_run64_eq))

private def box27686_17_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1124_run64 0 0 1 10 (172549276029679) false).map Grid.toRows)
private def box27686_17_gram1124_left : Option (Grid 12) := box27686_17_gram1124_leftRows.map Grid.ofRows
private theorem box27686_17_gram1124_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1124_run64 0 0 1 10 (172549276029679) false = box27686_17_gram1124_left := by decide +kernel

private def box27686_17_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1124_run64 0 0 1 10 (172549276029679) true).map Grid.toRows)
private def box27686_17_gram1124_right : Option (Grid 12) := box27686_17_gram1124_rightRows.map Grid.ofRows
private theorem box27686_17_gram1124_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1124_run64 0 0 1 10 (172549276029679) true = box27686_17_gram1124_right := by decide +kernel

private def box27686_17_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1124_left.bind (run row27686Orientation.signs 32 0x9762769196719761926176219740914096b898b661a592a390a39873217391439671a651a3414031a6218621762192a032a0a9409740914086b943a796a561a590a376a2a471a051a621))).map Grid.toRows)
private def box27686_17_gram1125_run0 : Option (Grid 12) := box27686_17_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1125_run0_eq : (box27686_17_gram1124_left.bind (run row27686Orientation.signs 32 0x9762769196719761926176219740914096b898b661a592a390a39873217391439671a651a3414031a6218621762192a032a0a9409740914086b943a796a561a590a376a2a471a051a621)) = box27686_17_gram1125_run0 := by decide +kernel

private def box27686_17_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1125_run0.bind (run row27686Orientation.signs 5 0x97627691967197619261))).map Grid.toRows)
private def box27686_17_gram1125_run32 : Option (Grid 12) := box27686_17_gram1125_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1125_run32_eq : (box27686_17_gram1125_run0.bind (run row27686Orientation.signs 5 0x97627691967197619261)) = box27686_17_gram1125_run32 := by decide +kernel

private theorem box27686_17_gram1125_run : box27686_17_gram1124_left.bind (run row27686Orientation.signs 37 0x9762769196719761926176219740914096b898b661a592a390a39873217391439671a651a3414031a6218621762192a032a0a9409740914086b943a796a561a590a376a2a471a051a621) = box27686_17_gram1125_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x9762769196719761926176219740914096b898b661a592a390a39873217391439671a651a3414031a6218621762192a032a0a9409740914086b943a796a561a590a376a2a471a051a621 box27686_17_gram1125_run0_eq (box27686_17_gram1125_run32_eq)

def box27686_17_gram1125 : Tree 12 := .close 37 0x9762769196719761926176219740914096b898b661a592a390a39873217391439671a651a3414031a6218621762192a032a0a9409740914086b943a796a561a590a376a2a471a051a621
private theorem box27686_17_gram1125_checked : box27686_17_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1124_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1125_run (by decide +kernel)

private def box27686_17_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1124_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_17_gram1126_run0 : Option (Grid 12) := box27686_17_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1126_run0_eq : (box27686_17_gram1124_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_17_gram1126_run0 := by decide +kernel

private theorem box27686_17_gram1126_run : box27686_17_gram1124_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_17_gram1126_run0 :=
  box27686_17_gram1126_run0_eq

def box27686_17_gram1126 : Tree 12 := .close 1 0xa531
private theorem box27686_17_gram1126_checked : box27686_17_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1124_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1126_run (by decide +kernel)

def box27686_17_gram1124 : Tree 12 := .split 71 0x61a5a62161a596a3a62161a5a62161a5957396719571a621a9409740914061a58193a973987376a2a05190315031a621a9409740914061a5a67575a35371a0519031a62161a5a621914061a5a67575a3a65391436352403143a787a3a273827352735371a34143a787a375a3217363725371a3413270984084a743a787a375a3807387a1a47163715371a3417031 1 10 (172549276029679) box27686_17_gram1125 box27686_17_gram1126
private theorem box27686_17_gram1124_checked : box27686_17_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1123_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1124_run box27686_17_gram1124_left_eq box27686_17_gram1124_right_eq box27686_17_gram1125_checked box27686_17_gram1126_checked

private def box27686_17_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1123_right.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b6617596718621762186b9617597a396717621a9409740914021a761a597a375a390a39873a2738273217376925371a0515031a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6539672635232a0a940974097a392a3a273527376a25371a051503132a0a940984087a375a381a3a273807391439043637284715371a051a3414031327084a743a775a3a07287a1a471a371537143717031))).map Grid.toRows)
private def box27686_17_gram1127_run0 : Option (Grid 12) := box27686_17_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1127_run0_eq : (box27686_17_gram1123_right.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b6617596718621762186b9617597a396717621a9409740914021a761a597a375a390a39873a2738273217376925371a0515031a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6539672635232a0a940974097a392a3a273527376a25371a051503132a0a940984087a375a381a3a273807391439043637284715371a051a3414031327084a743a775a3a07287a1a471a371537143717031)) = box27686_17_gram1127_run0 := by decide +kernel

private def box27686_17_gram1127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1127_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b6617596718621762186b9617597a396717621a9409740914021a761a597a375a390a39873a2738273217376925371a0515031a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6539672635232a0a940974097a392a3a273))).map Grid.toRows)
private def box27686_17_gram1127_run32 : Option (Grid 12) := box27686_17_gram1127_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1127_run32_eq : (box27686_17_gram1127_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b6617596718621762186b9617597a396717621a9409740914021a761a597a375a390a39873a2738273217376925371a0515031a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6539672635232a0a940974097a392a3a273)) = box27686_17_gram1127_run32 := by decide +kernel

private def box27686_17_gram1127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1127_run32.bind (run row27686Orientation.signs 22 0x81628691826186b996b898b6617596718621762186b9617597a396717621a9409740914021a761a597a375a3))).map Grid.toRows)
private def box27686_17_gram1127_run64 : Option (Grid 12) := box27686_17_gram1127_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1127_run64_eq : (box27686_17_gram1127_run32.bind (run row27686Orientation.signs 22 0x81628691826186b996b898b6617596718621762186b9617597a396717621a9409740914021a761a597a375a3)) = box27686_17_gram1127_run64 := by decide +kernel

private theorem box27686_17_gram1127_run : box27686_17_gram1123_right.bind (run row27686Orientation.signs 86 0x81628691826186b996b898b6617596718621762186b9617597a396717621a9409740914021a761a597a375a390a39873a2738273217376925371a0515031a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6539672635232a0a940974097a392a3a273527376a25371a051503132a0a940984087a375a381a3a273807391439043637284715371a051a3414031327084a743a775a3a07287a1a471a371537143717031) = box27686_17_gram1127_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x81628691826186b996b898b6617596718621762186b9617597a396717621a9409740914021a761a597a375a390a39873a2738273217376925371a0515031a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6539672635232a0a940974097a392a3a273527376a25371a051503132a0a940984087a375a381a3a273807391439043637284715371a051a3414031327084a743a775a3a07287a1a471a371537143717031 box27686_17_gram1127_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x81628691826186b996b898b6617596718621762186b9617597a396717621a9409740914021a761a597a375a390a39873a2738273217376925371a0515031a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6539672635232a0a940974097a392a3a273 box27686_17_gram1127_run32_eq (box27686_17_gram1127_run64_eq))

def box27686_17_gram1127 : Tree 12 := .close 86 0x81628691826186b996b898b6617596718621762186b9617597a396717621a9409740914021a761a597a375a390a39873a2738273217376925371a0515031a62192a032a0a940974021a761a5a67597a375a392a390a3a2732173a6539672635232a0a940974097a392a3a273527376a25371a051503132a0a940984087a375a381a3a273807391439043637284715371a051a3414031327084a743a775a3a07287a1a471a371537143717031
private theorem box27686_17_gram1127_checked : box27686_17_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1123_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1127_run (by decide +kernel)

def box27686_17_gram1123 : Tree 12 := .split 5 0x5041403187a354714371 1 7 (-80379861973071) box27686_17_gram1124 box27686_17_gram1127
private theorem box27686_17_gram1123_checked : box27686_17_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1122_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1123_run box27686_17_gram1123_left_eq box27686_17_gram1123_right_eq box27686_17_gram1124_checked box27686_17_gram1127_checked

private def box27686_17_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1122_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_17_gram1128_run0 : Option (Grid 12) := box27686_17_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1128_run0_eq : (box27686_17_gram1122_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_17_gram1128_run0 := by decide +kernel

private theorem box27686_17_gram1128_run : box27686_17_gram1122_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_17_gram1128_run0 :=
  box27686_17_gram1128_run0_eq

private def box27686_17_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1128_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1128_left : Option (Grid 12) := box27686_17_gram1128_leftRows.map Grid.ofRows
private theorem box27686_17_gram1128_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1128_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram1128_left := by decide +kernel

private def box27686_17_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1128_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1128_right : Option (Grid 12) := box27686_17_gram1128_rightRows.map Grid.ofRows
private theorem box27686_17_gram1128_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1128_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram1128_right := by decide +kernel

private def box27686_17_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1128_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a62161a5a2732173a05170515031a621327061a5a675a6536352a273527321736372537170515031327075a3537170515031984032a787a375a3807376539143904363725371a3414031327084a743a787a375a3a471a37153717031))).map Grid.toRows)
private def box27686_17_gram1129_run0 : Option (Grid 12) := box27686_17_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1129_run0_eq : (box27686_17_gram1128_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a62161a5a2732173a05170515031a621327061a5a675a6536352a273527321736372537170515031327075a3537170515031984032a787a375a3807376539143904363725371a3414031327084a743a787a375a3a471a37153717031)) = box27686_17_gram1129_run0 := by decide +kernel

private def box27686_17_gram1129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1129_run0.bind (run row27686Orientation.signs 29 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a62161a5a2732173a05170515031a621327061a5a675a6536352a273))).map Grid.toRows)
private def box27686_17_gram1129_run32 : Option (Grid 12) := box27686_17_gram1129_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1129_run32_eq : (box27686_17_gram1129_run0.bind (run row27686Orientation.signs 29 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a62161a5a2732173a05170515031a621327061a5a675a6536352a273)) = box27686_17_gram1129_run32 := by decide +kernel

private theorem box27686_17_gram1129_run : box27686_17_gram1128_left.bind (run row27686Orientation.signs 61 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a62161a5a2732173a05170515031a621327061a5a675a6536352a273527321736372537170515031327075a3537170515031984032a787a375a3807376539143904363725371a3414031327084a743a787a375a3a471a37153717031) = box27686_17_gram1129_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a62161a5a2732173a05170515031a621327061a5a675a6536352a273527321736372537170515031327075a3537170515031984032a787a375a3807376539143904363725371a3414031327084a743a787a375a3a471a37153717031 box27686_17_gram1129_run0_eq (box27686_17_gram1129_run32_eq)

private def box27686_17_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1129_run32 0 0 1 10 (172549276029679) false).map Grid.toRows)
private def box27686_17_gram1129_left : Option (Grid 12) := box27686_17_gram1129_leftRows.map Grid.ofRows
private theorem box27686_17_gram1129_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1129_run32 0 0 1 10 (172549276029679) false = box27686_17_gram1129_left := by decide +kernel

private def box27686_17_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1129_run32 0 0 1 10 (172549276029679) true).map Grid.toRows)
private def box27686_17_gram1129_right : Option (Grid 12) := box27686_17_gram1129_rightRows.map Grid.ofRows
private theorem box27686_17_gram1129_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1129_run32 0 0 1 10 (172549276029679) true = box27686_17_gram1129_right := by decide +kernel

private def box27686_17_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1129_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3987396715371a341862176219740914086b943a761a587a375a390a3819398738273217391439671a651a451a34154314031a621762132a0a9409740914043a761a5a67590a376a275a1a471a051a621))).map Grid.toRows)
private def box27686_17_gram1130_run0 : Option (Grid 12) := box27686_17_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1130_run0_eq : (box27686_17_gram1129_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3987396715371a341862176219740914086b943a761a587a375a390a3819398738273217391439671a651a451a34154314031a621762132a0a9409740914043a761a5a67590a376a275a1a471a051a621)) = box27686_17_gram1130_run0 := by decide +kernel

private def box27686_17_gram1130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1130_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b6637575a3987396715371a3418621762197409140))).map Grid.toRows)
private def box27686_17_gram1130_run32 : Option (Grid 12) := box27686_17_gram1130_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1130_run32_eq : (box27686_17_gram1130_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b6637575a3987396715371a3418621762197409140)) = box27686_17_gram1130_run32 := by decide +kernel

private theorem box27686_17_gram1130_run : box27686_17_gram1129_left.bind (run row27686Orientation.signs 45 0x63b8b39898b6637575a3987396715371a341862176219740914086b943a761a587a375a390a3819398738273217391439671a651a451a34154314031a621762132a0a9409740914043a761a5a67590a376a275a1a471a051a621) = box27686_17_gram1130_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b6637575a3987396715371a341862176219740914086b943a761a587a375a390a3819398738273217391439671a651a451a34154314031a621762132a0a9409740914043a761a5a67590a376a275a1a471a051a621 box27686_17_gram1130_run0_eq (box27686_17_gram1130_run32_eq)

def box27686_17_gram1130 : Tree 12 := .close 45 0x63b8b39898b6637575a3987396715371a341862176219740914086b943a761a587a375a390a3819398738273217391439671a651a451a34154314031a621762132a0a9409740914043a761a5a67590a376a275a1a471a051a621
private theorem box27686_17_gram1130_checked : box27686_17_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1129_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1130_run (by decide +kernel)

private def box27686_17_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1129_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_17_gram1131_run0 : Option (Grid 12) := box27686_17_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1131_run0_eq : (box27686_17_gram1129_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_17_gram1131_run0 := by decide +kernel

private theorem box27686_17_gram1131_run : box27686_17_gram1129_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_17_gram1131_run0 :=
  box27686_17_gram1131_run0_eq

def box27686_17_gram1131 : Tree 12 := .close 1 0xa531
private theorem box27686_17_gram1131_checked : box27686_17_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1129_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1131_run (by decide +kernel)

def box27686_17_gram1129 : Tree 12 := .split 61 0x61a5a62161a5a62161a5a62161a5a2732173a6213270a94061a5a67575a3a62161a5a2732173a05170515031a621327061a5a675a6536352a273527321736372537170515031327075a3537170515031984032a787a375a3807376539143904363725371a3414031327084a743a787a375a3a471a37153717031 1 10 (172549276029679) box27686_17_gram1130 box27686_17_gram1131
private theorem box27686_17_gram1129_checked : box27686_17_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1128_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1129_run box27686_17_gram1129_left_eq box27686_17_gram1129_right_eq box27686_17_gram1130_checked box27686_17_gram1131_checked

private def box27686_17_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1128_right.bind (run row27686Orientation.signs 7 0x63725371327075a1a47143717031))).map Grid.toRows)
private def box27686_17_gram1132_run0 : Option (Grid 12) := box27686_17_gram1132_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1132_run0_eq : (box27686_17_gram1128_right.bind (run row27686Orientation.signs 7 0x63725371327075a1a47143717031)) = box27686_17_gram1132_run0 := by decide +kernel

private theorem box27686_17_gram1132_run : box27686_17_gram1128_right.bind (run row27686Orientation.signs 7 0x63725371327075a1a47143717031) = box27686_17_gram1132_run0 :=
  box27686_17_gram1132_run0_eq

private def box27686_17_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1132_run0 0 0 1 10 (172549276029679) false).map Grid.toRows)
private def box27686_17_gram1132_left : Option (Grid 12) := box27686_17_gram1132_leftRows.map Grid.ofRows
private theorem box27686_17_gram1132_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1132_run0 0 0 1 10 (172549276029679) false = box27686_17_gram1132_left := by decide +kernel

private def box27686_17_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1132_run0 0 0 1 10 (172549276029679) true).map Grid.toRows)
private def box27686_17_gram1132_right : Option (Grid 12) := box27686_17_gram1132_rightRows.map Grid.ofRows
private theorem box27686_17_gram1132_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1132_run0 0 0 1 10 (172549276029679) true = box27686_17_gram1132_right := by decide +kernel

private def box27686_17_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1132_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b9617597a390a3819398738273217387a19671762132a0a9409740914021a761a597a387a3a27321739143a051a34150314031a62132a0a9409840213084a743a732a721a761a5a2738073a6537653904363525371a341403132a043a732a7a67587a3a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1133_run0 : Option (Grid 12) := box27686_17_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1133_run0_eq : (box27686_17_gram1132_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b9617597a390a3819398738273217387a19671762132a0a9409740914021a761a597a387a3a27321739143a051a34150314031a62132a0a9409840213084a743a732a721a761a5a2738073a6537653904363525371a341403132a043a732a7a67587a3a273527375a1a471a051a341)) = box27686_17_gram1133_run0 := by decide +kernel

private def box27686_17_gram1133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1133_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b9617597a390a3819398738273217387a19671762132a0a9409740914021a761a597a387a3a27321739143a051a341))).map Grid.toRows)
private def box27686_17_gram1133_run32 : Option (Grid 12) := box27686_17_gram1133_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1133_run32_eq : (box27686_17_gram1133_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b9617597a390a3819398738273217387a19671762132a0a9409740914021a761a597a387a3a27321739143a051a341)) = box27686_17_gram1133_run32 := by decide +kernel

private theorem box27686_17_gram1133_run : box27686_17_gram1132_left.bind (run row27686Orientation.signs 64 0x86b996b898b69873967186217621974086b9617597a390a3819398738273217387a19671762132a0a9409740914021a761a597a387a3a27321739143a051a34150314031a62132a0a9409840213084a743a732a721a761a5a2738073a6537653904363525371a341403132a043a732a7a67587a3a273527375a1a471a051a341) = box27686_17_gram1133_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x86b996b898b69873967186217621974086b9617597a390a3819398738273217387a19671762132a0a9409740914021a761a597a387a3a27321739143a051a34150314031a62132a0a9409840213084a743a732a721a761a5a2738073a6537653904363525371a341403132a043a732a7a67587a3a273527375a1a471a051a341 box27686_17_gram1133_run0_eq (box27686_17_gram1133_run32_eq)

def box27686_17_gram1133 : Tree 12 := .close 64 0x86b996b898b69873967186217621974086b9617597a390a3819398738273217387a19671762132a0a9409740914021a761a597a387a3a27321739143a051a34150314031a62132a0a9409840213084a743a732a721a761a5a2738073a6537653904363525371a341403132a043a732a7a67587a3a273527375a1a471a051a341
private theorem box27686_17_gram1133_checked : box27686_17_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1132_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1133_run (by decide +kernel)

private def box27686_17_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1132_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_17_gram1134_run0 : Option (Grid 12) := box27686_17_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1134_run0_eq : (box27686_17_gram1132_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_17_gram1134_run0 := by decide +kernel

private theorem box27686_17_gram1134_run : box27686_17_gram1132_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_17_gram1134_run0 :=
  box27686_17_gram1134_run0_eq

def box27686_17_gram1134 : Tree 12 := .close 1 0xa531
private theorem box27686_17_gram1134_checked : box27686_17_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1132_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1134_run (by decide +kernel)

def box27686_17_gram1132 : Tree 12 := .split 7 0x63725371327075a1a47143717031 1 10 (172549276029679) box27686_17_gram1133 box27686_17_gram1134
private theorem box27686_17_gram1132_checked : box27686_17_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1128_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1132_run box27686_17_gram1132_left_eq box27686_17_gram1132_right_eq box27686_17_gram1133_checked box27686_17_gram1134_checked

def box27686_17_gram1128 : Tree 12 := .split 2 0x50737031 1 7 (-80379861973071) box27686_17_gram1129 box27686_17_gram1132
private theorem box27686_17_gram1128_checked : box27686_17_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1122_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1128_run box27686_17_gram1128_left_eq box27686_17_gram1128_right_eq box27686_17_gram1129_checked box27686_17_gram1132_checked

def box27686_17_gram1122 : Tree 12 := .split 4 0x923043a775a39731 3 7 (52111280490072) box27686_17_gram1123 box27686_17_gram1128
private theorem box27686_17_gram1122_checked : box27686_17_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1116_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1122_run box27686_17_gram1122_left_eq box27686_17_gram1122_right_eq box27686_17_gram1123_checked box27686_17_gram1128_checked

def box27686_17_gram1116 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram1117 box27686_17_gram1122
private theorem box27686_17_gram1116_checked : box27686_17_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1115_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1116_run box27686_17_gram1116_left_eq box27686_17_gram1116_right_eq box27686_17_gram1117_checked box27686_17_gram1122_checked

private def box27686_17_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1115_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_17_gram1135_run0 : Option (Grid 12) := box27686_17_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1135_run0_eq : (box27686_17_gram1115_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_17_gram1135_run0 := by decide +kernel

private theorem box27686_17_gram1135_run : box27686_17_gram1115_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_17_gram1135_run0 :=
  box27686_17_gram1135_run0_eq

def box27686_17_gram1135 : Tree 12 := .close 1 0xa031
private theorem box27686_17_gram1135_checked : box27686_17_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1115_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1135_run (by decide +kernel)

def box27686_17_gram1115 : Tree 12 := .split 0 0x0 1 10 (184070452786755) box27686_17_gram1116 box27686_17_gram1135
theorem box27686_17_gram1115_checked : box27686_17_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1093_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1115_run box27686_17_gram1115_left_eq box27686_17_gram1115_right_eq box27686_17_gram1116_checked box27686_17_gram1135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
