module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

/-! # Gram checks for row 27658 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram167_right.bind (run row27658Orientation.signs 2 0x32707310))).map Grid.toRows)
private def box27658_15_gram183_run0 : Option (Grid 12) := box27658_15_gram183_run0Rows.map Grid.ofRows
private theorem box27658_15_gram183_run0_eq : (box27658_15_gram167_right.bind (run row27658Orientation.signs 2 0x32707310)) = box27658_15_gram183_run0 := by decide +kernel

private theorem box27658_15_gram183_run : box27658_15_gram167_right.bind (run row27658Orientation.signs 2 0x32707310) = box27658_15_gram183_run0 :=
  box27658_15_gram183_run0_eq

private def box27658_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram183_run0 0 0 1 7 (-87980209284672) false).map Grid.toRows)
private def box27658_15_gram183_left : Option (Grid 12) := box27658_15_gram183_leftRows.map Grid.ofRows
private theorem box27658_15_gram183_left_eq : splitChild? row27658Orientation.signs box27658_15_gram183_run0 0 0 1 7 (-87980209284672) false = box27658_15_gram183_left := by decide +kernel

private def box27658_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram183_run0 0 0 1 7 (-87980209284672) true).map Grid.toRows)
private def box27658_15_gram183_right : Option (Grid 12) := box27658_15_gram183_rightRows.map Grid.ofRows
private theorem box27658_15_gram183_right_eq : splitChild? row27658Orientation.signs box27658_15_gram183_run0 0 0 1 7 (-87980209284672) true = box27658_15_gram183_right := by decide +kernel

private def box27658_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram183_left.bind (run row27658Orientation.signs 17 0xb5939540905395409053954050319053534140319540b38454714371807150717310))).map Grid.toRows)
private def box27658_15_gram184_run0 : Option (Grid 12) := box27658_15_gram184_run0Rows.map Grid.ofRows
private theorem box27658_15_gram184_run0_eq : (box27658_15_gram183_left.bind (run row27658Orientation.signs 17 0xb5939540905395409053954050319053534140319540b38454714371807150717310)) = box27658_15_gram184_run0 := by decide +kernel

private theorem box27658_15_gram184_run : box27658_15_gram183_left.bind (run row27658Orientation.signs 17 0xb5939540905395409053954050319053534140319540b38454714371807150717310) = box27658_15_gram184_run0 :=
  box27658_15_gram184_run0_eq

private def box27658_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram184_run0 0 0 0 7 (108711792032715) false).map Grid.toRows)
private def box27658_15_gram184_left : Option (Grid 12) := box27658_15_gram184_leftRows.map Grid.ofRows
private theorem box27658_15_gram184_left_eq : splitChild? row27658Orientation.signs box27658_15_gram184_run0 0 0 0 7 (108711792032715) false = box27658_15_gram184_left := by decide +kernel

private def box27658_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram184_run0 0 0 0 7 (108711792032715) true).map Grid.toRows)
private def box27658_15_gram184_right : Option (Grid 12) := box27658_15_gram184_rightRows.map Grid.ofRows
private theorem box27658_15_gram184_right_eq : splitChild? row27658Orientation.signs box27658_15_gram184_run0 0 0 0 7 (108711792032715) true = box27658_15_gram184_right := by decide +kernel

private def box27658_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram184_left.bind (run row27658Orientation.signs 13 0xb593b1939174b74097409540b083534140312130437132707310))).map Grid.toRows)
private def box27658_15_gram185_run0 : Option (Grid 12) := box27658_15_gram185_run0Rows.map Grid.ofRows
private theorem box27658_15_gram185_run0_eq : (box27658_15_gram184_left.bind (run row27658Orientation.signs 13 0xb593b1939174b74097409540b083534140312130437132707310)) = box27658_15_gram185_run0 := by decide +kernel

private theorem box27658_15_gram185_run : box27658_15_gram184_left.bind (run row27658Orientation.signs 13 0xb593b1939174b74097409540b083534140312130437132707310) = box27658_15_gram185_run0 :=
  box27658_15_gram185_run0_eq

private def box27658_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram185_run0 0 0 1 7 (-90621292799721) false).map Grid.toRows)
private def box27658_15_gram185_left : Option (Grid 12) := box27658_15_gram185_leftRows.map Grid.ofRows
private theorem box27658_15_gram185_left_eq : splitChild? row27658Orientation.signs box27658_15_gram185_run0 0 0 1 7 (-90621292799721) false = box27658_15_gram185_left := by decide +kernel

private def box27658_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram185_run0 0 0 1 7 (-90621292799721) true).map Grid.toRows)
private def box27658_15_gram185_right : Option (Grid 12) := box27658_15_gram185_rightRows.map Grid.ofRows
private theorem box27658_15_gram185_right_eq : splitChild? row27658Orientation.signs box27658_15_gram185_run0 0 0 1 7 (-90621292799721) true = box27658_15_gram185_right := by decide +kernel

private def box27658_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram185_left.bind (run row27658Orientation.signs 32 0x9653956253626352927097409540972065bab5a6b6a5b69563959265b5939053954065bab6a5b695b593657352739053534150414031954065bab695b3846573507390537632547143715071407132707310))).map Grid.toRows)
private def box27658_15_gram186_run0 : Option (Grid 12) := box27658_15_gram186_run0Rows.map Grid.ofRows
private theorem box27658_15_gram186_run0_eq : (box27658_15_gram185_left.bind (run row27658Orientation.signs 32 0x9653956253626352927097409540972065bab5a6b6a5b69563959265b5939053954065bab6a5b695b593657352739053534150414031954065bab695b3846573507390537632547143715071407132707310)) = box27658_15_gram186_run0 := by decide +kernel

private def box27658_15_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram186_run0.bind (run row27658Orientation.signs 9 0x9653956253626352927097409540972065ba))).map Grid.toRows)
private def box27658_15_gram186_run32 : Option (Grid 12) := box27658_15_gram186_run32Rows.map Grid.ofRows
private theorem box27658_15_gram186_run32_eq : (box27658_15_gram186_run0.bind (run row27658Orientation.signs 9 0x9653956253626352927097409540972065ba)) = box27658_15_gram186_run32 := by decide +kernel

private theorem box27658_15_gram186_run : box27658_15_gram185_left.bind (run row27658Orientation.signs 41 0x9653956253626352927097409540972065bab5a6b6a5b69563959265b5939053954065bab6a5b695b593657352739053534150414031954065bab695b3846573507390537632547143715071407132707310) = box27658_15_gram186_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x9653956253626352927097409540972065bab5a6b6a5b69563959265b5939053954065bab6a5b695b593657352739053534150414031954065bab695b3846573507390537632547143715071407132707310 box27658_15_gram186_run0_eq (box27658_15_gram186_run32_eq)

def box27658_15_gram186 : Tree 12 := .close 41 0x9653956253626352927097409540972065bab5a6b6a5b69563959265b5939053954065bab6a5b695b593657352739053534150414031954065bab695b3846573507390537632547143715071407132707310
private theorem box27658_15_gram186_checked : box27658_15_gram186.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram185_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram186_run (by decide +kernel)

private def box27658_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram185_right.bind (run row27658Orientation.signs 26 0x65bab296b695b593954065ba9053653250319540b695657352739053b78153415041403192709540b384b1848471547143715071))).map Grid.toRows)
private def box27658_15_gram187_run0 : Option (Grid 12) := box27658_15_gram187_run0Rows.map Grid.ofRows
private theorem box27658_15_gram187_run0_eq : (box27658_15_gram185_right.bind (run row27658Orientation.signs 26 0x65bab296b695b593954065ba9053653250319540b695657352739053b78153415041403192709540b384b1848471547143715071)) = box27658_15_gram187_run0 := by decide +kernel

private theorem box27658_15_gram187_run : box27658_15_gram185_right.bind (run row27658Orientation.signs 26 0x65bab296b695b593954065ba9053653250319540b695657352739053b78153415041403192709540b384b1848471547143715071) = box27658_15_gram187_run0 :=
  box27658_15_gram187_run0_eq

private def box27658_15_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram187_run0 0 0 0 7 (106083944696744) false).map Grid.toRows)
private def box27658_15_gram187_left : Option (Grid 12) := box27658_15_gram187_leftRows.map Grid.ofRows
private theorem box27658_15_gram187_left_eq : splitChild? row27658Orientation.signs box27658_15_gram187_run0 0 0 0 7 (106083944696744) false = box27658_15_gram187_left := by decide +kernel

private def box27658_15_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram187_run0 0 0 0 7 (106083944696744) true).map Grid.toRows)
private def box27658_15_gram187_right : Option (Grid 12) := box27658_15_gram187_rightRows.map Grid.ofRows
private theorem box27658_15_gram187_right_eq : splitChild? row27658Orientation.signs box27658_15_gram187_run0 0 0 0 7 (106083944696744) true = box27658_15_gram187_right := by decide +kernel

private def box27658_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram187_left.bind (run row27658Orientation.signs 22 0x21b8b2a5a265b593b1a2a15265325341954065bab2a5b695a2656532b2814371827152715071327021707310))).map Grid.toRows)
private def box27658_15_gram188_run0 : Option (Grid 12) := box27658_15_gram188_run0Rows.map Grid.ofRows
private theorem box27658_15_gram188_run0_eq : (box27658_15_gram187_left.bind (run row27658Orientation.signs 22 0x21b8b2a5a265b593b1a2a15265325341954065bab2a5b695a2656532b2814371827152715071327021707310)) = box27658_15_gram188_run0 := by decide +kernel

private theorem box27658_15_gram188_run : box27658_15_gram187_left.bind (run row27658Orientation.signs 22 0x21b8b2a5a265b593b1a2a15265325341954065bab2a5b695a2656532b2814371827152715071327021707310) = box27658_15_gram188_run0 :=
  box27658_15_gram188_run0_eq

def box27658_15_gram188 : Tree 12 := .close 22 0x21b8b2a5a265b593b1a2a15265325341954065bab2a5b695a2656532b2814371827152715071327021707310
private theorem box27658_15_gram188_checked : box27658_15_gram188.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram187_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram188_run (by decide +kernel)

private def box27658_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram187_right.bind (run row27658Orientation.signs 32 0xb1626152b1326132b2818271527165ba21b8b5a6b176b6a5b2a5b6956395a265b593b193917361526532b281827152715341217097409540213065bab296b695b38491746573507390537632437150714071327097407310))).map Grid.toRows)
private def box27658_15_gram189_run0 : Option (Grid 12) := box27658_15_gram189_run0Rows.map Grid.ofRows
private theorem box27658_15_gram189_run0_eq : (box27658_15_gram187_right.bind (run row27658Orientation.signs 32 0xb1626152b1326132b2818271527165ba21b8b5a6b176b6a5b2a5b6956395a265b593b193917361526532b281827152715341217097409540213065bab296b695b38491746573507390537632437150714071327097407310)) = box27658_15_gram189_run0 := by decide +kernel

private def box27658_15_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram189_run0.bind (run row27658Orientation.signs 12 0xb1626152b1326132b2818271527165ba21b8b5a6b176b6a5))).map Grid.toRows)
private def box27658_15_gram189_run32 : Option (Grid 12) := box27658_15_gram189_run32Rows.map Grid.ofRows
private theorem box27658_15_gram189_run32_eq : (box27658_15_gram189_run0.bind (run row27658Orientation.signs 12 0xb1626152b1326132b2818271527165ba21b8b5a6b176b6a5)) = box27658_15_gram189_run32 := by decide +kernel

private theorem box27658_15_gram189_run : box27658_15_gram187_right.bind (run row27658Orientation.signs 44 0xb1626152b1326132b2818271527165ba21b8b5a6b176b6a5b2a5b6956395a265b593b193917361526532b281827152715341217097409540213065bab296b695b38491746573507390537632437150714071327097407310) = box27658_15_gram189_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0xb1626152b1326132b2818271527165ba21b8b5a6b176b6a5b2a5b6956395a265b593b193917361526532b281827152715341217097409540213065bab296b695b38491746573507390537632437150714071327097407310 box27658_15_gram189_run0_eq (box27658_15_gram189_run32_eq)

def box27658_15_gram189 : Tree 12 := .close 44 0xb1626152b1326132b2818271527165ba21b8b5a6b176b6a5b2a5b6956395a265b593b193917361526532b281827152715341217097409540213065bab296b695b38491746573507390537632437150714071327097407310
private theorem box27658_15_gram189_checked : box27658_15_gram189.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram187_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram189_run (by decide +kernel)

def box27658_15_gram187 : Tree 12 := .split 26 0x65bab296b695b593954065ba9053653250319540b695657352739053b78153415041403192709540b384b1848471547143715071 0 7 (106083944696744) box27658_15_gram188 box27658_15_gram189
private theorem box27658_15_gram187_checked : box27658_15_gram187.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram185_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram187_run box27658_15_gram187_left_eq box27658_15_gram187_right_eq box27658_15_gram188_checked box27658_15_gram189_checked

def box27658_15_gram185 : Tree 12 := .split 13 0xb593b1939174b74097409540b083534140312130437132707310 1 7 (-90621292799721) box27658_15_gram186 box27658_15_gram187
private theorem box27658_15_gram185_checked : box27658_15_gram185.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram184_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram185_run box27658_15_gram185_left_eq box27658_15_gram185_right_eq box27658_15_gram186_checked box27658_15_gram187_checked

private def box27658_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram184_right.bind (run row27658Orientation.signs 32 0x721021b8b176b6a5b2a56175a265b593b19391739562b281b79097409540914065bab296b695b593b193b083657352739173925390535341504140318270954065bab695b384657352736173217380735073905376324371827150714071327021707310))).map Grid.toRows)
private def box27658_15_gram190_run0 : Option (Grid 12) := box27658_15_gram190_run0Rows.map Grid.ofRows
private theorem box27658_15_gram190_run0_eq : (box27658_15_gram184_right.bind (run row27658Orientation.signs 32 0x721021b8b176b6a5b2a56175a265b593b19391739562b281b79097409540914065bab296b695b593b193b083657352739173925390535341504140318270954065bab695b384657352736173217380735073905376324371827150714071327021707310)) = box27658_15_gram190_run0 := by decide +kernel

private def box27658_15_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram190_run0.bind (run row27658Orientation.signs 18 0x721021b8b176b6a5b2a56175a265b593b19391739562b281b79097409540914065bab296))).map Grid.toRows)
private def box27658_15_gram190_run32 : Option (Grid 12) := box27658_15_gram190_run32Rows.map Grid.ofRows
private theorem box27658_15_gram190_run32_eq : (box27658_15_gram190_run0.bind (run row27658Orientation.signs 18 0x721021b8b176b6a5b2a56175a265b593b19391739562b281b79097409540914065bab296)) = box27658_15_gram190_run32 := by decide +kernel

private theorem box27658_15_gram190_run : box27658_15_gram184_right.bind (run row27658Orientation.signs 50 0x721021b8b176b6a5b2a56175a265b593b19391739562b281b79097409540914065bab296b695b593b193b083657352739173925390535341504140318270954065bab695b384657352736173217380735073905376324371827150714071327021707310) = box27658_15_gram190_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0x721021b8b176b6a5b2a56175a265b593b19391739562b281b79097409540914065bab296b695b593b193b083657352739173925390535341504140318270954065bab695b384657352736173217380735073905376324371827150714071327021707310 box27658_15_gram190_run0_eq (box27658_15_gram190_run32_eq)

def box27658_15_gram190 : Tree 12 := .close 50 0x721021b8b176b6a5b2a56175a265b593b19391739562b281b79097409540914065bab296b695b593b193b083657352739173925390535341504140318270954065bab695b384657352736173217380735073905376324371827150714071327021707310
private theorem box27658_15_gram190_checked : box27658_15_gram190.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram184_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram190_run (by decide +kernel)

def box27658_15_gram184 : Tree 12 := .split 17 0xb5939540905395409053954050319053534140319540b38454714371807150717310 0 7 (108711792032715) box27658_15_gram185 box27658_15_gram190
private theorem box27658_15_gram184_checked : box27658_15_gram184.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram183_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram184_run box27658_15_gram184_left_eq box27658_15_gram184_right_eq box27658_15_gram185_checked box27658_15_gram190_checked

private def box27658_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram183_right.bind (run row27658Orientation.signs 11 0x9540b0834253854153414031b3848471547143715071))).map Grid.toRows)
private def box27658_15_gram191_run0 : Option (Grid 12) := box27658_15_gram191_run0Rows.map Grid.ofRows
private theorem box27658_15_gram191_run0_eq : (box27658_15_gram183_right.bind (run row27658Orientation.signs 11 0x9540b0834253854153414031b3848471547143715071)) = box27658_15_gram191_run0 := by decide +kernel

private theorem box27658_15_gram191_run : box27658_15_gram183_right.bind (run row27658Orientation.signs 11 0x9540b0834253854153414031b3848471547143715071) = box27658_15_gram191_run0 :=
  box27658_15_gram191_run0_eq

private def box27658_15_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram191_run0 0 0 0 7 (108711792032715) false).map Grid.toRows)
private def box27658_15_gram191_left : Option (Grid 12) := box27658_15_gram191_leftRows.map Grid.ofRows
private theorem box27658_15_gram191_left_eq : splitChild? row27658Orientation.signs box27658_15_gram191_run0 0 0 0 7 (108711792032715) false = box27658_15_gram191_left := by decide +kernel

private def box27658_15_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram191_run0 0 0 0 7 (108711792032715) true).map Grid.toRows)
private def box27658_15_gram191_right : Option (Grid 12) := box27658_15_gram191_rightRows.map Grid.ofRows
private theorem box27658_15_gram191_right_eq : splitChild? row27658Orientation.signs box27658_15_gram191_run0 0 0 0 7 (108711792032715) true = box27658_15_gram191_right := by decide +kernel

private def box27658_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram191_left.bind (run row27658Orientation.signs 32 0xb296b621b296b281b621b296b193b6219270b2969174b2819740b1939253905395409174905397409540b695b5939053954090536132827152715341b29021702130b384507492534371407132707310))).map Grid.toRows)
private def box27658_15_gram192_run0 : Option (Grid 12) := box27658_15_gram192_run0Rows.map Grid.ofRows
private theorem box27658_15_gram192_run0_eq : (box27658_15_gram191_left.bind (run row27658Orientation.signs 32 0xb296b621b296b281b621b296b193b6219270b2969174b2819740b1939253905395409174905397409540b695b5939053954090536132827152715341b29021702130b384507492534371407132707310)) = box27658_15_gram192_run0 := by decide +kernel

private def box27658_15_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram192_run0.bind (run row27658Orientation.signs 8 0xb296b621b296b281b621b296b193b621))).map Grid.toRows)
private def box27658_15_gram192_run32 : Option (Grid 12) := box27658_15_gram192_run32Rows.map Grid.ofRows
private theorem box27658_15_gram192_run32_eq : (box27658_15_gram192_run0.bind (run row27658Orientation.signs 8 0xb296b621b296b281b621b296b193b621)) = box27658_15_gram192_run32 := by decide +kernel

private theorem box27658_15_gram192_run : box27658_15_gram191_left.bind (run row27658Orientation.signs 40 0xb296b621b296b281b621b296b193b6219270b2969174b2819740b1939253905395409174905397409540b695b5939053954090536132827152715341b29021702130b384507492534371407132707310) = box27658_15_gram192_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0xb296b621b296b281b621b296b193b6219270b2969174b2819740b1939253905395409174905397409540b695b5939053954090536132827152715341b29021702130b384507492534371407132707310 box27658_15_gram192_run0_eq (box27658_15_gram192_run32_eq)

private def box27658_15_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram192_run32 0 0 1 7 (-85339125769624) false).map Grid.toRows)
private def box27658_15_gram192_left : Option (Grid 12) := box27658_15_gram192_leftRows.map Grid.ofRows
private theorem box27658_15_gram192_left_eq : splitChild? row27658Orientation.signs box27658_15_gram192_run32 0 0 1 7 (-85339125769624) false = box27658_15_gram192_left := by decide +kernel

private def box27658_15_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram192_run32 0 0 1 7 (-85339125769624) true).map Grid.toRows)
private def box27658_15_gram192_right : Option (Grid 12) := box27658_15_gram192_rightRows.map Grid.ofRows
private theorem box27658_15_gram192_right_eq : splitChild? row27658Orientation.signs box27658_15_gram192_run32 0 0 1 7 (-85339125769624) true = box27658_15_gram192_right := by decide +kernel

private def box27658_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram192_left.bind (run row27658Orientation.signs 32 0x956265bab5a6b62165bab296b6a59265b593b1936152b281b621954065bab296b6959174b593b193925390536152b2819740954065bab6959174b593905365325071534197409540b384b184507490538471547143718271527150714071327021707310))).map Grid.toRows)
private def box27658_15_gram193_run0 : Option (Grid 12) := box27658_15_gram193_run0Rows.map Grid.ofRows
private theorem box27658_15_gram193_run0_eq : (box27658_15_gram192_left.bind (run row27658Orientation.signs 32 0x956265bab5a6b62165bab296b6a59265b593b1936152b281b621954065bab296b6959174b593b193925390536152b2819740954065bab6959174b593905365325071534197409540b384b184507490538471547143718271527150714071327021707310)) = box27658_15_gram193_run0 := by decide +kernel

private def box27658_15_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram193_run0.bind (run row27658Orientation.signs 18 0x956265bab5a6b62165bab296b6a59265b593b1936152b281b621954065bab296b6959174))).map Grid.toRows)
private def box27658_15_gram193_run32 : Option (Grid 12) := box27658_15_gram193_run32Rows.map Grid.ofRows
private theorem box27658_15_gram193_run32_eq : (box27658_15_gram193_run0.bind (run row27658Orientation.signs 18 0x956265bab5a6b62165bab296b6a59265b593b1936152b281b621954065bab296b6959174)) = box27658_15_gram193_run32 := by decide +kernel

private theorem box27658_15_gram193_run : box27658_15_gram192_left.bind (run row27658Orientation.signs 50 0x956265bab5a6b62165bab296b6a59265b593b1936152b281b621954065bab296b6959174b593b193925390536152b2819740954065bab6959174b593905365325071534197409540b384b184507490538471547143718271527150714071327021707310) = box27658_15_gram193_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0x956265bab5a6b62165bab296b6a59265b593b1936152b281b621954065bab296b6959174b593b193925390536152b2819740954065bab6959174b593905365325071534197409540b384b184507490538471547143718271527150714071327021707310 box27658_15_gram193_run0_eq (box27658_15_gram193_run32_eq)

def box27658_15_gram193 : Tree 12 := .close 50 0x956265bab5a6b62165bab296b6a59265b593b1936152b281b621954065bab296b6959174b593b193925390536152b2819740954065bab6959174b593905365325071534197409540b384b184507490538471547143718271527150714071327021707310
private theorem box27658_15_gram193_checked : box27658_15_gram193.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram192_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram193_run (by decide +kernel)

private def box27658_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram192_right.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a57695b5936593b193956263526152b62186217621b321954065ba86b9b296b6a592659174b593b193925390536152b781b621b32198709740954065ba6197b296b1849174b593b193925390536532b2818571847182715341b621b740974095409140b296b384b284b18481738073925390537632613284715471437182715271427150714071b621327021707310))).map Grid.toRows)
private def box27658_15_gram194_run0 : Option (Grid 12) := box27658_15_gram194_run0Rows.map Grid.ofRows
private theorem box27658_15_gram194_run0_eq : (box27658_15_gram192_right.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a57695b5936593b193956263526152b62186217621b321954065ba86b9b296b6a592659174b593b193925390536152b781b621b32198709740954065ba6197b296b1849174b593b193925390536532b2818571847182715341b621b740974095409140b296b384b284b18481738073925390537632613284715471437182715271427150714071b621327021707310)) = box27658_15_gram194_run0 := by decide +kernel

private def box27658_15_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram194_run0.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a57695b5936593b193956263526152b62186217621b321954065ba86b9b296b6a592659174b593b193925390536152b781b621b32198709740954065ba6197b296b1849174b593b193925390536532))).map Grid.toRows)
private def box27658_15_gram194_run32 : Option (Grid 12) := box27658_15_gram194_run32Rows.map Grid.ofRows
private theorem box27658_15_gram194_run32_eq : (box27658_15_gram194_run0.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a57695b5936593b193956263526152b62186217621b321954065ba86b9b296b6a592659174b593b193925390536152b781b621b32198709740954065ba6197b296b1849174b593b193925390536532)) = box27658_15_gram194_run32 := by decide +kernel

private def box27658_15_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram194_run32.bind (run row27658Orientation.signs 11 0xb186b17686b5b6a57695b5936593b193956263526152))).map Grid.toRows)
private def box27658_15_gram194_run64 : Option (Grid 12) := box27658_15_gram194_run64Rows.map Grid.ofRows
private theorem box27658_15_gram194_run64_eq : (box27658_15_gram194_run32.bind (run row27658Orientation.signs 11 0xb186b17686b5b6a57695b5936593b193956263526152)) = box27658_15_gram194_run64 := by decide +kernel

private theorem box27658_15_gram194_run : box27658_15_gram192_right.bind (run row27658Orientation.signs 75 0xb186b17686b5b6a57695b5936593b193956263526152b62186217621b321954065ba86b9b296b6a592659174b593b193925390536152b781b621b32198709740954065ba6197b296b1849174b593b193925390536532b2818571847182715341b621b740974095409140b296b384b284b18481738073925390537632613284715471437182715271427150714071b621327021707310) = box27658_15_gram194_run64 :=
  run_from_eq row27658Orientation.signs 32 43 0xb186b17686b5b6a57695b5936593b193956263526152b62186217621b321954065ba86b9b296b6a592659174b593b193925390536152b781b621b32198709740954065ba6197b296b1849174b593b193925390536532b2818571847182715341b621b740974095409140b296b384b284b18481738073925390537632613284715471437182715271427150714071b621327021707310 box27658_15_gram194_run0_eq (run_from_eq row27658Orientation.signs 32 11 0xb186b17686b5b6a57695b5936593b193956263526152b62186217621b321954065ba86b9b296b6a592659174b593b193925390536152b781b621b32198709740954065ba6197b296b1849174b593b193925390536532 box27658_15_gram194_run32_eq (box27658_15_gram194_run64_eq))

def box27658_15_gram194 : Tree 12 := .close 75 0xb186b17686b5b6a57695b5936593b193956263526152b62186217621b321954065ba86b9b296b6a592659174b593b193925390536152b781b621b32198709740954065ba6197b296b1849174b593b193925390536532b2818571847182715341b621b740974095409140b296b384b284b18481738073925390537632613284715471437182715271427150714071b621327021707310
private theorem box27658_15_gram194_checked : box27658_15_gram194.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram192_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram194_run (by decide +kernel)

def box27658_15_gram192 : Tree 12 := .split 40 0xb296b621b296b281b621b296b193b6219270b2969174b2819740b1939253905395409174905397409540b695b5939053954090536132827152715341b29021702130b384507492534371407132707310 1 7 (-85339125769624) box27658_15_gram193 box27658_15_gram194
private theorem box27658_15_gram192_checked : box27658_15_gram192.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram191_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram192_run box27658_15_gram192_left_eq box27658_15_gram192_right_eq box27658_15_gram193_checked box27658_15_gram194_checked

private def box27658_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram191_right.bind (run row27658Orientation.signs 16 0xb193b740954091409174b083534140319740b384905343718071507132707310))).map Grid.toRows)
private def box27658_15_gram195_run0 : Option (Grid 12) := box27658_15_gram195_run0Rows.map Grid.ofRows
private theorem box27658_15_gram195_run0_eq : (box27658_15_gram191_right.bind (run row27658Orientation.signs 16 0xb193b740954091409174b083534140319740b384905343718071507132707310)) = box27658_15_gram195_run0 := by decide +kernel

private theorem box27658_15_gram195_run : box27658_15_gram191_right.bind (run row27658Orientation.signs 16 0xb193b740954091409174b083534140319740b384905343718071507132707310) = box27658_15_gram195_run0 :=
  box27658_15_gram195_run0_eq

private def box27658_15_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram195_run0 0 0 1 7 (-85339125769624) false).map Grid.toRows)
private def box27658_15_gram195_left : Option (Grid 12) := box27658_15_gram195_leftRows.map Grid.ofRows
private theorem box27658_15_gram195_left_eq : splitChild? row27658Orientation.signs box27658_15_gram195_run0 0 0 1 7 (-85339125769624) false = box27658_15_gram195_left := by decide +kernel

private def box27658_15_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram195_run0 0 0 1 7 (-85339125769624) true).map Grid.toRows)
private def box27658_15_gram195_right : Option (Grid 12) := box27658_15_gram195_rightRows.map Grid.ofRows
private theorem box27658_15_gram195_right_eq : splitChild? row27658Orientation.signs box27658_15_gram195_run0 0 0 1 7 (-85339125769624) true = box27658_15_gram195_right := by decide +kernel

private def box27658_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram195_left.bind (run row27658Orientation.signs 32 0x9065509465939563905360536072956263527651927065bab5a66175b68363527632653261328671862165ba86b9b6a5b69563956175b593954065bab6952174b59386736173985390535031427098409740954065bab695b5936573527390535341504140319540b384507390537632857154714371827150714071327021707310))).map Grid.toRows)
private def box27658_15_gram196_run0 : Option (Grid 12) := box27658_15_gram196_run0Rows.map Grid.ofRows
private theorem box27658_15_gram196_run0_eq : (box27658_15_gram195_left.bind (run row27658Orientation.signs 32 0x9065509465939563905360536072956263527651927065bab5a66175b68363527632653261328671862165ba86b9b6a5b69563956175b593954065bab6952174b59386736173985390535031427098409740954065bab695b5936573527390535341504140319540b384507390537632857154714371827150714071327021707310)) = box27658_15_gram196_run0 := by decide +kernel

private def box27658_15_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram196_run0.bind (run row27658Orientation.signs 32 0x9065509465939563905360536072956263527651927065bab5a66175b68363527632653261328671862165ba86b9b6a5b69563956175b593954065bab6952174b593))).map Grid.toRows)
private def box27658_15_gram196_run32 : Option (Grid 12) := box27658_15_gram196_run32Rows.map Grid.ofRows
private theorem box27658_15_gram196_run32_eq : (box27658_15_gram196_run0.bind (run row27658Orientation.signs 32 0x9065509465939563905360536072956263527651927065bab5a66175b68363527632653261328671862165ba86b9b6a5b69563956175b593954065bab6952174b593)) = box27658_15_gram196_run32 := by decide +kernel

private def box27658_15_gram196_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram196_run32.bind (run row27658Orientation.signs 1 0x9065))).map Grid.toRows)
private def box27658_15_gram196_run64 : Option (Grid 12) := box27658_15_gram196_run64Rows.map Grid.ofRows
private theorem box27658_15_gram196_run64_eq : (box27658_15_gram196_run32.bind (run row27658Orientation.signs 1 0x9065)) = box27658_15_gram196_run64 := by decide +kernel

private theorem box27658_15_gram196_run : box27658_15_gram195_left.bind (run row27658Orientation.signs 65 0x9065509465939563905360536072956263527651927065bab5a66175b68363527632653261328671862165ba86b9b6a5b69563956175b593954065bab6952174b59386736173985390535031427098409740954065bab695b5936573527390535341504140319540b384507390537632857154714371827150714071327021707310) = box27658_15_gram196_run64 :=
  run_from_eq row27658Orientation.signs 32 33 0x9065509465939563905360536072956263527651927065bab5a66175b68363527632653261328671862165ba86b9b6a5b69563956175b593954065bab6952174b59386736173985390535031427098409740954065bab695b5936573527390535341504140319540b384507390537632857154714371827150714071327021707310 box27658_15_gram196_run0_eq (run_from_eq row27658Orientation.signs 32 1 0x9065509465939563905360536072956263527651927065bab5a66175b68363527632653261328671862165ba86b9b6a5b69563956175b593954065bab6952174b593 box27658_15_gram196_run32_eq (box27658_15_gram196_run64_eq))

def box27658_15_gram196 : Tree 12 := .close 65 0x9065509465939563905360536072956263527651927065bab5a66175b68363527632653261328671862165ba86b9b6a5b69563956175b593954065bab6952174b59386736173985390535031427098409740954065bab695b5936573527390535341504140319540b384507390537632857154714371827150714071327021707310
private theorem box27658_15_gram196_checked : box27658_15_gram196.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram195_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram196_run (by decide +kernel)

private def box27658_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram195_right.bind (run row27658Orientation.signs 27 0xb19365bab296b6959174b593974095409053954065322174527392539053b7815341504142709540b384b18484715471437150714071))).map Grid.toRows)
private def box27658_15_gram197_run0 : Option (Grid 12) := box27658_15_gram197_run0Rows.map Grid.ofRows
private theorem box27658_15_gram197_run0_eq : (box27658_15_gram195_right.bind (run row27658Orientation.signs 27 0xb19365bab296b6959174b593974095409053954065322174527392539053b7815341504142709540b384b18484715471437150714071)) = box27658_15_gram197_run0 := by decide +kernel

private theorem box27658_15_gram197_run : box27658_15_gram195_right.bind (run row27658Orientation.signs 27 0xb19365bab296b6959174b593974095409053954065322174527392539053b7815341504142709540b384b18484715471437150714071) = box27658_15_gram197_run0 :=
  box27658_15_gram197_run0_eq

private def box27658_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram197_run0 0 0 0 7 (111339639368685) false).map Grid.toRows)
private def box27658_15_gram197_left : Option (Grid 12) := box27658_15_gram197_leftRows.map Grid.ofRows
private theorem box27658_15_gram197_left_eq : splitChild? row27658Orientation.signs box27658_15_gram197_run0 0 0 0 7 (111339639368685) false = box27658_15_gram197_left := by decide +kernel

private def box27658_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram197_run0 0 0 0 7 (111339639368685) true).map Grid.toRows)
private def box27658_15_gram197_right : Option (Grid 12) := box27658_15_gram197_rightRows.map Grid.ofRows
private theorem box27658_15_gram197_right_eq : splitChild? row27658Orientation.signs box27658_15_gram197_run0 0 0 0 7 (111339639368685) true = box27658_15_gram197_right := by decide +kernel

private def box27658_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram197_left.bind (run row27658Orientation.signs 32 0x721021b8b296b176b6a59265b59392536152653282715341b621b321b740954065bab296b6a5b6955074b193b0838173807392536152763265326132b281437182715271407132709170217097407310))).map Grid.toRows)
private def box27658_15_gram198_run0 : Option (Grid 12) := box27658_15_gram198_run0Rows.map Grid.ofRows
private theorem box27658_15_gram198_run0_eq : (box27658_15_gram197_left.bind (run row27658Orientation.signs 32 0x721021b8b296b176b6a59265b59392536152653282715341b621b321b740954065bab296b6a5b6955074b193b0838173807392536152763265326132b281437182715271407132709170217097407310)) = box27658_15_gram198_run0 := by decide +kernel

private def box27658_15_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram198_run0.bind (run row27658Orientation.signs 8 0x721021b8b296b176b6a59265b5939253))).map Grid.toRows)
private def box27658_15_gram198_run32 : Option (Grid 12) := box27658_15_gram198_run32Rows.map Grid.ofRows
private theorem box27658_15_gram198_run32_eq : (box27658_15_gram198_run0.bind (run row27658Orientation.signs 8 0x721021b8b296b176b6a59265b5939253)) = box27658_15_gram198_run32 := by decide +kernel

private theorem box27658_15_gram198_run : box27658_15_gram197_left.bind (run row27658Orientation.signs 40 0x721021b8b296b176b6a59265b59392536152653282715341b621b321b740954065bab296b6a5b6955074b193b0838173807392536152763265326132b281437182715271407132709170217097407310) = box27658_15_gram198_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x721021b8b296b176b6a59265b59392536152653282715341b621b321b740954065bab296b6a5b6955074b193b0838173807392536152763265326132b281437182715271407132709170217097407310 box27658_15_gram198_run0_eq (box27658_15_gram198_run32_eq)

def box27658_15_gram198 : Tree 12 := .close 40 0x721021b8b296b176b6a59265b59392536152653282715341b621b321b740954065bab296b6a5b6955074b193b0838173807392536152763265326132b281437182715271407132709170217097407310
private theorem box27658_15_gram198_checked : box27658_15_gram198.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram197_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram198_run (by decide +kernel)

private def box27658_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram197_right.bind (run row27658Orientation.signs 32 0x721021b8b176b6a5b2a56175a265b5939562653261328271527192702170974065bab296b6952174b59365739053534142709540b38450749053763243715071407132707310))).map Grid.toRows)
private def box27658_15_gram199_run0 : Option (Grid 12) := box27658_15_gram199_run0Rows.map Grid.ofRows
private theorem box27658_15_gram199_run0_eq : (box27658_15_gram197_right.bind (run row27658Orientation.signs 32 0x721021b8b176b6a5b2a56175a265b5939562653261328271527192702170974065bab296b6952174b59365739053534142709540b38450749053763243715071407132707310)) = box27658_15_gram199_run0 := by decide +kernel

private def box27658_15_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram199_run0.bind (run row27658Orientation.signs 3 0x721021b8b176))).map Grid.toRows)
private def box27658_15_gram199_run32 : Option (Grid 12) := box27658_15_gram199_run32Rows.map Grid.ofRows
private theorem box27658_15_gram199_run32_eq : (box27658_15_gram199_run0.bind (run row27658Orientation.signs 3 0x721021b8b176)) = box27658_15_gram199_run32 := by decide +kernel

private theorem box27658_15_gram199_run : box27658_15_gram197_right.bind (run row27658Orientation.signs 35 0x721021b8b176b6a5b2a56175a265b5939562653261328271527192702170974065bab296b6952174b59365739053534142709540b38450749053763243715071407132707310) = box27658_15_gram199_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x721021b8b176b6a5b2a56175a265b5939562653261328271527192702170974065bab296b6952174b59365739053534142709540b38450749053763243715071407132707310 box27658_15_gram199_run0_eq (box27658_15_gram199_run32_eq)

def box27658_15_gram199 : Tree 12 := .close 35 0x721021b8b176b6a5b2a56175a265b5939562653261328271527192702170974065bab296b6952174b59365739053534142709540b38450749053763243715071407132707310
private theorem box27658_15_gram199_checked : box27658_15_gram199.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram197_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram199_run (by decide +kernel)

def box27658_15_gram197 : Tree 12 := .split 27 0xb19365bab296b6959174b593974095409053954065322174527392539053b7815341504142709540b384b18484715471437150714071 0 7 (111339639368685) box27658_15_gram198 box27658_15_gram199
private theorem box27658_15_gram197_checked : box27658_15_gram197.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram195_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram197_run box27658_15_gram197_left_eq box27658_15_gram197_right_eq box27658_15_gram198_checked box27658_15_gram199_checked

def box27658_15_gram195 : Tree 12 := .split 16 0xb193b740954091409174b083534140319740b384905343718071507132707310 1 7 (-85339125769624) box27658_15_gram196 box27658_15_gram197
private theorem box27658_15_gram195_checked : box27658_15_gram195.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram191_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram195_run box27658_15_gram195_left_eq box27658_15_gram195_right_eq box27658_15_gram196_checked box27658_15_gram197_checked

def box27658_15_gram191 : Tree 12 := .split 11 0x9540b0834253854153414031b3848471547143715071 0 7 (108711792032715) box27658_15_gram192 box27658_15_gram195
private theorem box27658_15_gram191_checked : box27658_15_gram191.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram183_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram191_run box27658_15_gram191_left_eq box27658_15_gram191_right_eq box27658_15_gram192_checked box27658_15_gram195_checked

def box27658_15_gram183 : Tree 12 := .split 2 0x32707310 1 7 (-87980209284672) box27658_15_gram184 box27658_15_gram191
theorem box27658_15_gram183_checked : box27658_15_gram183.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram167_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram183_run box27658_15_gram183_left_eq box27658_15_gram183_right_eq box27658_15_gram184_checked box27658_15_gram191_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
