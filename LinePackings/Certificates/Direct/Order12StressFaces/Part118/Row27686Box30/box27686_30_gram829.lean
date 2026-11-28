module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram828_left.bind (run row27686Orientation.signs 6 0xa031327075a3a37153717031))).map Grid.toRows)
private def box27686_30_gram829_run0 : Option (Grid 12) := box27686_30_gram829_run0Rows.map Grid.ofRows
private theorem box27686_30_gram829_run0_eq : (box27686_30_gram828_left.bind (run row27686Orientation.signs 6 0xa031327075a3a37153717031)) = box27686_30_gram829_run0 := by decide +kernel

private theorem box27686_30_gram829_run : box27686_30_gram828_left.bind (run row27686Orientation.signs 6 0xa031327075a3a37153717031) = box27686_30_gram829_run0 :=
  box27686_30_gram829_run0_eq

private def box27686_30_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram829_run0 0 0 1 7 (-86013174373093) false).map Grid.toRows)
private def box27686_30_gram829_left : Option (Grid 12) := box27686_30_gram829_leftRows.map Grid.ofRows
private theorem box27686_30_gram829_left_eq : splitChild? row27686Orientation.signs box27686_30_gram829_run0 0 0 1 7 (-86013174373093) false = box27686_30_gram829_left := by decide +kernel

private def box27686_30_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram829_run0 0 0 1 7 (-86013174373093) true).map Grid.toRows)
private def box27686_30_gram829_right : Option (Grid 12) := box27686_30_gram829_rightRows.map Grid.ofRows
private theorem box27686_30_gram829_right_eq : splitChild? row27686Orientation.signs box27686_30_gram829_run0 0 0 1 7 (-86013174373093) true = box27686_30_gram829_right := by decide +kernel

private def box27686_30_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram829_left.bind (run row27686Orientation.signs 24 0x9840632080a3a27352738073605284719731a03150314031327087a384935273a173a073914375a1a371537143717031))).map Grid.toRows)
private def box27686_30_gram830_run0 : Option (Grid 12) := box27686_30_gram830_run0Rows.map Grid.ofRows
private theorem box27686_30_gram830_run0_eq : (box27686_30_gram829_left.bind (run row27686Orientation.signs 24 0x9840632080a3a27352738073605284719731a03150314031327087a384935273a173a073914375a1a371537143717031)) = box27686_30_gram830_run0 := by decide +kernel

private theorem box27686_30_gram830_run : box27686_30_gram829_left.bind (run row27686Orientation.signs 24 0x9840632080a3a27352738073605284719731a03150314031327087a384935273a173a073914375a1a371537143717031) = box27686_30_gram830_run0 :=
  box27686_30_gram830_run0_eq

private def box27686_30_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram830_run0 0 0 1 10 (150726083209639) false).map Grid.toRows)
private def box27686_30_gram830_left : Option (Grid 12) := box27686_30_gram830_leftRows.map Grid.ofRows
private theorem box27686_30_gram830_left_eq : splitChild? row27686Orientation.signs box27686_30_gram830_run0 0 0 1 10 (150726083209639) false = box27686_30_gram830_left := by decide +kernel

private def box27686_30_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram830_run0 0 0 1 10 (150726083209639) true).map Grid.toRows)
private def box27686_30_gram830_right : Option (Grid 12) := box27686_30_gram830_rightRows.map Grid.ofRows
private theorem box27686_30_gram830_right_eq : splitChild? row27686Orientation.signs box27686_30_gram830_run0 0 0 1 10 (150726083209639) true = box27686_30_gram830_right := by decide +kernel

private def box27686_30_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram830_left.bind (run row27686Orientation.signs 22 0x635287a196a032a0a940a67590a3a2735273763232a0a2736352605232a0a940527375a154a1a471a03132a0))).map Grid.toRows)
private def box27686_30_gram831_run0 : Option (Grid 12) := box27686_30_gram831_run0Rows.map Grid.ofRows
private theorem box27686_30_gram831_run0_eq : (box27686_30_gram830_left.bind (run row27686Orientation.signs 22 0x635287a196a032a0a940a67590a3a2735273763232a0a2736352605232a0a940527375a154a1a471a03132a0)) = box27686_30_gram831_run0 := by decide +kernel

private theorem box27686_30_gram831_run : box27686_30_gram830_left.bind (run row27686Orientation.signs 22 0x635287a196a032a0a940a67590a3a2735273763232a0a2736352605232a0a940527375a154a1a471a03132a0) = box27686_30_gram831_run0 :=
  box27686_30_gram831_run0_eq

private def box27686_30_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram831_run0 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram831_left : Option (Grid 12) := box27686_30_gram831_leftRows.map Grid.ofRows
private theorem box27686_30_gram831_left_eq : splitChild? row27686Orientation.signs box27686_30_gram831_run0 0 0 3 7 (-19252040791285) false = box27686_30_gram831_left := by decide +kernel

private def box27686_30_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram831_run0 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram831_right : Option (Grid 12) := box27686_30_gram831_rightRows.map Grid.ofRows
private theorem box27686_30_gram831_right_eq : splitChild? row27686Orientation.signs box27686_30_gram831_run0 0 0 3 7 (-19252040791285) true = box27686_30_gram831_right := by decide +kernel

private def box27686_30_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram831_left.bind (run row27686Orientation.signs 32 0x536263a996b863b8b39898b6a67598739673769263527632862192a032a0a940974086b961a596a392a390a39873a2738273527381732173a653635263715371a031403132a0a9409740b3a8a67587a375a390a3a2735273a0737632a371537143717031))).map Grid.toRows)
private def box27686_30_gram832_run0 : Option (Grid 12) := box27686_30_gram832_run0Rows.map Grid.ofRows
private theorem box27686_30_gram832_run0_eq : (box27686_30_gram831_left.bind (run row27686Orientation.signs 32 0x536263a996b863b8b39898b6a67598739673769263527632862192a032a0a940974086b961a596a392a390a39873a2738273527381732173a653635263715371a031403132a0a9409740b3a8a67587a375a390a3a2735273a0737632a371537143717031)) = box27686_30_gram832_run0 := by decide +kernel

private def box27686_30_gram832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram832_run0.bind (run row27686Orientation.signs 18 0x536263a996b863b8b39898b6a67598739673769263527632862192a032a0a940974086b9))).map Grid.toRows)
private def box27686_30_gram832_run32 : Option (Grid 12) := box27686_30_gram832_run32Rows.map Grid.ofRows
private theorem box27686_30_gram832_run32_eq : (box27686_30_gram832_run0.bind (run row27686Orientation.signs 18 0x536263a996b863b8b39898b6a67598739673769263527632862192a032a0a940974086b9)) = box27686_30_gram832_run32 := by decide +kernel

private theorem box27686_30_gram832_run : box27686_30_gram831_left.bind (run row27686Orientation.signs 50 0x536263a996b863b8b39898b6a67598739673769263527632862192a032a0a940974086b961a596a392a390a39873a2738273527381732173a653635263715371a031403132a0a9409740b3a8a67587a375a390a3a2735273a0737632a371537143717031) = box27686_30_gram832_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x536263a996b863b8b39898b6a67598739673769263527632862192a032a0a940974086b961a596a392a390a39873a2738273527381732173a653635263715371a031403132a0a9409740b3a8a67587a375a390a3a2735273a0737632a371537143717031 box27686_30_gram832_run0_eq (box27686_30_gram832_run32_eq)

def box27686_30_gram832 : Tree 12 := .close 50 0x536263a996b863b8b39898b6a67598739673769263527632862192a032a0a940974086b961a596a392a390a39873a2738273527381732173a653635263715371a031403132a0a9409740b3a8a67587a375a390a3a2735273a0737632a371537143717031
private theorem box27686_30_gram832_checked : box27686_30_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram831_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram832_run (by decide +kernel)

private def box27686_30_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram831_right.bind (run row27686Orientation.signs 32 0x9754549397539562965296b898b692a39673527376929562635276326371862192a032a086b996b861a596a392a3a2738273527381732173a6536352763287a16371862132a0a94086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1a03132a0a940974087a390a3a27352738173a073a37163717031))).map Grid.toRows)
private def box27686_30_gram833_run0 : Option (Grid 12) := box27686_30_gram833_run0Rows.map Grid.ofRows
private theorem box27686_30_gram833_run0_eq : (box27686_30_gram831_right.bind (run row27686Orientation.signs 32 0x9754549397539562965296b898b692a39673527376929562635276326371862192a032a086b996b861a596a392a3a2738273527381732173a6536352763287a16371862132a0a94086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1a03132a0a940974087a390a3a27352738173a073a37163717031)) = box27686_30_gram833_run0 := by decide +kernel

private def box27686_30_gram833_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram833_run0.bind (run row27686Orientation.signs 32 0x9754549397539562965296b898b692a39673527376929562635276326371862192a032a086b996b861a596a392a3a2738273527381732173a6536352763287a16371))).map Grid.toRows)
private def box27686_30_gram833_run32 : Option (Grid 12) := box27686_30_gram833_run32Rows.map Grid.ofRows
private theorem box27686_30_gram833_run32_eq : (box27686_30_gram833_run0.bind (run row27686Orientation.signs 32 0x9754549397539562965296b898b692a39673527376929562635276326371862192a032a086b996b861a596a392a3a2738273527381732173a6536352763287a16371)) = box27686_30_gram833_run32 := by decide +kernel

private def box27686_30_gram833_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram833_run32.bind (run row27686Orientation.signs 1 0x9754))).map Grid.toRows)
private def box27686_30_gram833_run64 : Option (Grid 12) := box27686_30_gram833_run64Rows.map Grid.ofRows
private theorem box27686_30_gram833_run64_eq : (box27686_30_gram833_run32.bind (run row27686Orientation.signs 1 0x9754)) = box27686_30_gram833_run64 := by decide +kernel

private theorem box27686_30_gram833_run : box27686_30_gram831_right.bind (run row27686Orientation.signs 65 0x9754549397539562965296b898b692a39673527376929562635276326371862192a032a086b996b861a596a392a3a2738273527381732173a6536352763287a16371862132a0a94086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1a03132a0a940974087a390a3a27352738173a073a37163717031) = box27686_30_gram833_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x9754549397539562965296b898b692a39673527376929562635276326371862192a032a086b996b861a596a392a3a2738273527381732173a6536352763287a16371862132a0a94086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1a03132a0a940974087a390a3a27352738173a073a37163717031 box27686_30_gram833_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x9754549397539562965296b898b692a39673527376929562635276326371862192a032a086b996b861a596a392a3a2738273527381732173a6536352763287a16371 box27686_30_gram833_run32_eq (box27686_30_gram833_run64_eq))

def box27686_30_gram833 : Tree 12 := .close 65 0x9754549397539562965296b898b692a39673527376929562635276326371862192a032a086b996b861a596a392a3a2738273527381732173a6536352763287a16371862132a0a94086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1a03132a0a940974087a390a3a27352738173a073a37163717031
private theorem box27686_30_gram833_checked : box27686_30_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram831_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram833_run (by decide +kernel)

def box27686_30_gram831 : Tree 12 := .split 22 0x635287a196a032a0a940a67590a3a2735273763232a0a2736352605232a0a940527375a154a1a471a03132a0 3 7 (-19252040791285) box27686_30_gram832 box27686_30_gram833
private theorem box27686_30_gram831_checked : box27686_30_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram830_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram831_run box27686_30_gram831_left_eq box27686_30_gram831_right_eq box27686_30_gram832_checked box27686_30_gram833_checked

private def box27686_30_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram830_right.bind (run row27686Orientation.signs 27 0x529696a392a35273a6539543635275a15471a37163715371437196a092a032a0a940a62071a3a2735273605275a173a1a471a371a031))).map Grid.toRows)
private def box27686_30_gram834_run0 : Option (Grid 12) := box27686_30_gram834_run0Rows.map Grid.ofRows
private theorem box27686_30_gram834_run0_eq : (box27686_30_gram830_right.bind (run row27686Orientation.signs 27 0x529696a392a35273a6539543635275a15471a37163715371437196a092a032a0a940a62071a3a2735273605275a173a1a471a371a031)) = box27686_30_gram834_run0 := by decide +kernel

private theorem box27686_30_gram834_run : box27686_30_gram830_right.bind (run row27686Orientation.signs 27 0x529696a392a35273a6539543635275a15471a37163715371437196a092a032a0a940a62071a3a2735273605275a173a1a471a371a031) = box27686_30_gram834_run0 :=
  box27686_30_gram834_run0_eq

def box27686_30_gram834 : Tree 12 := .close 27 0x529696a392a35273a6539543635275a15471a37163715371437196a092a032a0a940a62071a3a2735273605275a173a1a471a371a031
private theorem box27686_30_gram834_checked : box27686_30_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram830_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram834_run (by decide +kernel)

def box27686_30_gram830 : Tree 12 := .split 24 0x9840632080a3a27352738073605284719731a03150314031327087a384935273a173a073914375a1a371537143717031 1 10 (150726083209639) box27686_30_gram831 box27686_30_gram834
private theorem box27686_30_gram830_checked : box27686_30_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram829_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram830_run box27686_30_gram830_left_eq box27686_30_gram830_right_eq box27686_30_gram831_checked box27686_30_gram834_checked

private def box27686_30_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram829_right.bind (run row27686Orientation.signs 32 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a6536352605232a0a940632075a390a350a3a2735273a47154715371a0315031403132a0a94075a3a273a173a0739143a471a371537143717031))).map Grid.toRows)
private def box27686_30_gram835_run0 : Option (Grid 12) := box27686_30_gram835_run0Rows.map Grid.ofRows
private theorem box27686_30_gram835_run0_eq : (box27686_30_gram829_right.bind (run row27686Orientation.signs 32 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a6536352605232a0a940632075a390a350a3a2735273a47154715371a0315031403132a0a94075a3a273a173a0739143a471a371537143717031)) = box27686_30_gram835_run0 := by decide +kernel

private def box27686_30_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram835_run0.bind (run row27686Orientation.signs 15 0x52969265957492a3a273a95397539562965292a032a09540961061a592a3))).map Grid.toRows)
private def box27686_30_gram835_run32 : Option (Grid 12) := box27686_30_gram835_run32Rows.map Grid.ofRows
private theorem box27686_30_gram835_run32_eq : (box27686_30_gram835_run0.bind (run row27686Orientation.signs 15 0x52969265957492a3a273a95397539562965292a032a09540961061a592a3)) = box27686_30_gram835_run32 := by decide +kernel

private theorem box27686_30_gram835_run : box27686_30_gram829_right.bind (run row27686Orientation.signs 47 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a6536352605232a0a940632075a390a350a3a2735273a47154715371a0315031403132a0a94075a3a273a173a0739143a471a371537143717031) = box27686_30_gram835_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a6536352605232a0a940632075a390a350a3a2735273a47154715371a0315031403132a0a94075a3a273a173a0739143a471a371537143717031 box27686_30_gram835_run0_eq (box27686_30_gram835_run32_eq)

def box27686_30_gram835 : Tree 12 := .close 47 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a6536352605232a0a940632075a390a350a3a2735273a47154715371a0315031403132a0a94075a3a273a173a0739143a471a371537143717031
private theorem box27686_30_gram835_checked : box27686_30_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram829_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram835_run (by decide +kernel)

def box27686_30_gram829 : Tree 12 := .split 6 0xa031327075a3a37153717031 1 7 (-86013174373093) box27686_30_gram830 box27686_30_gram835
theorem box27686_30_gram829_checked : box27686_30_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram828_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram829_run box27686_30_gram829_left_eq box27686_30_gram829_right_eq box27686_30_gram830_checked box27686_30_gram835_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
