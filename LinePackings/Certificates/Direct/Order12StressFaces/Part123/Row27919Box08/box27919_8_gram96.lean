module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

/-! # Gram checks for row 27919 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram78_right.bind (run row27919Orientation.signs 3 0x985385415471))).map Grid.toRows)
private def box27919_8_gram96_run0 : Option (Grid 12) := box27919_8_gram96_run0Rows.map Grid.ofRows
private theorem box27919_8_gram96_run0_eq : (box27919_8_gram78_right.bind (run row27919Orientation.signs 3 0x985385415471)) = box27919_8_gram96_run0 := by decide +kernel

private theorem box27919_8_gram96_run : box27919_8_gram78_right.bind (run row27919Orientation.signs 3 0x985385415471) = box27919_8_gram96_run0 :=
  box27919_8_gram96_run0_eq

private def box27919_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram96_run0 0 0 3 7 (91561698861648) false).map Grid.toRows)
private def box27919_8_gram96_left : Option (Grid 12) := box27919_8_gram96_leftRows.map Grid.ofRows
private theorem box27919_8_gram96_left_eq : splitChild? row27919Orientation.signs box27919_8_gram96_run0 0 0 3 7 (91561698861648) false = box27919_8_gram96_left := by decide +kernel

private def box27919_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram96_run0 0 0 3 7 (91561698861648) true).map Grid.toRows)
private def box27919_8_gram96_right : Option (Grid 12) := box27919_8_gram96_rightRows.map Grid.ofRows
private theorem box27919_8_gram96_right_eq : splitChild? row27919Orientation.signs box27919_8_gram96_run0 0 0 3 7 (91561698861648) true = box27919_8_gram96_right := by decide +kernel

private theorem box27919_8_gram97_run : box27919_8_gram96_left.bind (run row27919Orientation.signs 0 0x0) = box27919_8_gram96_left :=
  run_from_zero row27919Orientation.signs 0 box27919_8_gram96_left

private def box27919_8_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram96_left 0 0 1 7 (-80006588117722) false).map Grid.toRows)
private def box27919_8_gram97_left : Option (Grid 12) := box27919_8_gram97_leftRows.map Grid.ofRows
private theorem box27919_8_gram97_left_eq : splitChild? row27919Orientation.signs box27919_8_gram96_left 0 0 1 7 (-80006588117722) false = box27919_8_gram97_left := by decide +kernel

private def box27919_8_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram96_left 0 0 1 7 (-80006588117722) true).map Grid.toRows)
private def box27919_8_gram97_right : Option (Grid 12) := box27919_8_gram97_rightRows.map Grid.ofRows
private theorem box27919_8_gram97_right_eq : splitChild? row27919Orientation.signs box27919_8_gram96_left 0 0 1 7 (-80006588117722) true = box27919_8_gram97_right := by decide +kernel

private def box27919_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram97_left.bind (run row27919Orientation.signs 7 0x3210985321304375857353713271))).map Grid.toRows)
private def box27919_8_gram98_run0 : Option (Grid 12) := box27919_8_gram98_run0Rows.map Grid.ofRows
private theorem box27919_8_gram98_run0_eq : (box27919_8_gram97_left.bind (run row27919Orientation.signs 7 0x3210985321304375857353713271)) = box27919_8_gram98_run0 := by decide +kernel

private theorem box27919_8_gram98_run : box27919_8_gram97_left.bind (run row27919Orientation.signs 7 0x3210985321304375857353713271) = box27919_8_gram98_run0 :=
  box27919_8_gram98_run0_eq

private def box27919_8_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram98_run0 0 0 3 7 (80006588117722) false).map Grid.toRows)
private def box27919_8_gram98_left : Option (Grid 12) := box27919_8_gram98_leftRows.map Grid.ofRows
private theorem box27919_8_gram98_left_eq : splitChild? row27919Orientation.signs box27919_8_gram98_run0 0 0 3 7 (80006588117722) false = box27919_8_gram98_left := by decide +kernel

private def box27919_8_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram98_run0 0 0 3 7 (80006588117722) true).map Grid.toRows)
private def box27919_8_gram98_right : Option (Grid 12) := box27919_8_gram98_rightRows.map Grid.ofRows
private theorem box27919_8_gram98_right_eq : splitChild? row27919Orientation.signs box27919_8_gram98_run0 0 0 3 7 (80006588117722) true = box27919_8_gram98_right := by decide +kernel

private def box27919_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram98_left.bind (run row27919Orientation.signs 11 0x97834231218098703270978382738073975343717031))).map Grid.toRows)
private def box27919_8_gram99_run0 : Option (Grid 12) := box27919_8_gram99_run0Rows.map Grid.ofRows
private theorem box27919_8_gram99_run0_eq : (box27919_8_gram98_left.bind (run row27919Orientation.signs 11 0x97834231218098703270978382738073975343717031)) = box27919_8_gram99_run0 := by decide +kernel

private theorem box27919_8_gram99_run : box27919_8_gram98_left.bind (run row27919Orientation.signs 11 0x97834231218098703270978382738073975343717031) = box27919_8_gram99_run0 :=
  box27919_8_gram99_run0_eq

private def box27919_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram99_run0 0 0 1 7 (-85784143489685) false).map Grid.toRows)
private def box27919_8_gram99_left : Option (Grid 12) := box27919_8_gram99_leftRows.map Grid.ofRows
private theorem box27919_8_gram99_left_eq : splitChild? row27919Orientation.signs box27919_8_gram99_run0 0 0 1 7 (-85784143489685) false = box27919_8_gram99_left := by decide +kernel

private def box27919_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram99_run0 0 0 1 7 (-85784143489685) true).map Grid.toRows)
private def box27919_8_gram99_right : Option (Grid 12) := box27919_8_gram99_rightRows.map Grid.ofRows
private theorem box27919_8_gram99_right_eq : splitChild? row27919Orientation.signs box27919_8_gram99_run0 0 0 1 7 (-85784143489685) true = box27919_8_gram99_right := by decide +kernel

private def box27919_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram99_left.bind (run row27919Orientation.signs 32 0x52a9a295a593a543a352a395a593a543a352a5749253a543a7915287a394a194a574857382739453a791857153413270a19491738173945354715371437182717031))).map Grid.toRows)
private def box27919_8_gram100_run0 : Option (Grid 12) := box27919_8_gram100_run0Rows.map Grid.ofRows
private theorem box27919_8_gram100_run0_eq : (box27919_8_gram99_left.bind (run row27919Orientation.signs 32 0x52a9a295a593a543a352a395a593a543a352a5749253a543a7915287a394a194a574857382739453a791857153413270a19491738173945354715371437182717031)) = box27919_8_gram100_run0 := by decide +kernel

private def box27919_8_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram100_run0.bind (run row27919Orientation.signs 1 0x52a9))).map Grid.toRows)
private def box27919_8_gram100_run32 : Option (Grid 12) := box27919_8_gram100_run32Rows.map Grid.ofRows
private theorem box27919_8_gram100_run32_eq : (box27919_8_gram100_run0.bind (run row27919Orientation.signs 1 0x52a9)) = box27919_8_gram100_run32 := by decide +kernel

private theorem box27919_8_gram100_run : box27919_8_gram99_left.bind (run row27919Orientation.signs 33 0x52a9a295a593a543a352a395a593a543a352a5749253a543a7915287a394a194a574857382739453a791857153413270a19491738173945354715371437182717031) = box27919_8_gram100_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x52a9a295a593a543a352a395a593a543a352a5749253a543a7915287a394a194a574857382739453a791857153413270a19491738173945354715371437182717031 box27919_8_gram100_run0_eq (box27919_8_gram100_run32_eq)

def box27919_8_gram100 : Tree 12 := .close 33 0x52a9a295a593a543a352a395a593a543a352a5749253a543a7915287a394a194a574857382739453a791857153413270a19491738173945354715371437182717031
private theorem box27919_8_gram100_checked : box27919_8_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram99_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram100_run (by decide +kernel)

private def box27919_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram99_right.bind (run row27919Orientation.signs 32 0xa274a754a593a753a543a3524271213032a5a395a295a574a274a793a593a352a593a253a543a352a253a543a352a5749253a7914270a1945273917397539453534140313270547143717031))).map Grid.toRows)
private def box27919_8_gram101_run0 : Option (Grid 12) := box27919_8_gram101_run0Rows.map Grid.ofRows
private theorem box27919_8_gram101_run0_eq : (box27919_8_gram99_right.bind (run row27919Orientation.signs 32 0xa274a754a593a753a543a3524271213032a5a395a295a574a274a793a593a352a593a253a543a352a253a543a352a5749253a7914270a1945273917397539453534140313270547143717031)) = box27919_8_gram101_run0 := by decide +kernel

private def box27919_8_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram101_run0.bind (run row27919Orientation.signs 6 0xa274a754a593a753a543a352))).map Grid.toRows)
private def box27919_8_gram101_run32 : Option (Grid 12) := box27919_8_gram101_run32Rows.map Grid.ofRows
private theorem box27919_8_gram101_run32_eq : (box27919_8_gram101_run0.bind (run row27919Orientation.signs 6 0xa274a754a593a753a543a352)) = box27919_8_gram101_run32 := by decide +kernel

private theorem box27919_8_gram101_run : box27919_8_gram99_right.bind (run row27919Orientation.signs 38 0xa274a754a593a753a543a3524271213032a5a395a295a574a274a793a593a352a593a253a543a352a253a543a352a5749253a7914270a1945273917397539453534140313270547143717031) = box27919_8_gram101_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0xa274a754a593a753a543a3524271213032a5a395a295a574a274a793a593a352a593a253a543a352a253a543a352a5749253a7914270a1945273917397539453534140313270547143717031 box27919_8_gram101_run0_eq (box27919_8_gram101_run32_eq)

def box27919_8_gram101 : Tree 12 := .close 38 0xa274a754a593a753a543a3524271213032a5a395a295a574a274a793a593a352a593a253a543a352a253a543a352a5749253a7914270a1945273917397539453534140313270547143717031
private theorem box27919_8_gram101_checked : box27919_8_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram99_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram101_run (by decide +kernel)

def box27919_8_gram99 : Tree 12 := .split 11 0x97834231218098703270978382738073975343717031 1 7 (-85784143489685) box27919_8_gram100 box27919_8_gram101
private theorem box27919_8_gram99_checked : box27919_8_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram98_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram99_run box27919_8_gram99_left_eq box27919_8_gram99_right_eq box27919_8_gram100_checked box27919_8_gram101_checked

private def box27919_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram98_right.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_8_gram102_run0 : Option (Grid 12) := box27919_8_gram102_run0Rows.map Grid.ofRows
private theorem box27919_8_gram102_run0_eq : (box27919_8_gram98_right.bind (run row27919Orientation.signs 1 0x9783)) = box27919_8_gram102_run0 := by decide +kernel

private theorem box27919_8_gram102_run : box27919_8_gram98_right.bind (run row27919Orientation.signs 1 0x9783) = box27919_8_gram102_run0 :=
  box27919_8_gram102_run0_eq

private def box27919_8_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram102_run0 0 0 1 7 (-85784143489685) false).map Grid.toRows)
private def box27919_8_gram102_left : Option (Grid 12) := box27919_8_gram102_leftRows.map Grid.ofRows
private theorem box27919_8_gram102_left_eq : splitChild? row27919Orientation.signs box27919_8_gram102_run0 0 0 1 7 (-85784143489685) false = box27919_8_gram102_left := by decide +kernel

private def box27919_8_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram102_run0 0 0 1 7 (-85784143489685) true).map Grid.toRows)
private def box27919_8_gram102_right : Option (Grid 12) := box27919_8_gram102_rightRows.map Grid.ofRows
private theorem box27919_8_gram102_right_eq : splitChild? row27919Orientation.signs box27919_8_gram102_run0 0 0 1 7 (-85784143489685) true = box27919_8_gram102_right := by decide +kernel

private def box27919_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram102_left.bind (run row27919Orientation.signs 15 0x32102130321021303210847140312130b4758173b7815471437182713271))).map Grid.toRows)
private def box27919_8_gram103_run0 : Option (Grid 12) := box27919_8_gram103_run0Rows.map Grid.ofRows
private theorem box27919_8_gram103_run0_eq : (box27919_8_gram102_left.bind (run row27919Orientation.signs 15 0x32102130321021303210847140312130b4758173b7815471437182713271)) = box27919_8_gram103_run0 := by decide +kernel

private theorem box27919_8_gram103_run : box27919_8_gram102_left.bind (run row27919Orientation.signs 15 0x32102130321021303210847140312130b4758173b7815471437182713271) = box27919_8_gram103_run0 :=
  box27919_8_gram103_run0_eq

private def box27919_8_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram103_run0 0 0 3 7 (85784143489685) false).map Grid.toRows)
private def box27919_8_gram103_left : Option (Grid 12) := box27919_8_gram103_leftRows.map Grid.ofRows
private theorem box27919_8_gram103_left_eq : splitChild? row27919Orientation.signs box27919_8_gram103_run0 0 0 3 7 (85784143489685) false = box27919_8_gram103_left := by decide +kernel

private def box27919_8_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram103_run0 0 0 3 7 (85784143489685) true).map Grid.toRows)
private def box27919_8_gram103_right : Option (Grid 12) := box27919_8_gram103_rightRows.map Grid.ofRows
private theorem box27919_8_gram103_right_eq : splitChild? row27919Orientation.signs box27919_8_gram103_run0 0 0 3 7 (85784143489685) true = box27919_8_gram103_right := by decide +kernel

private def box27919_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram103_left.bind (run row27919Orientation.signs 25 0x52a9a295a593a543a352a395a394a57494539253a791534132705287a1949783987385738273917397539453537143717031))).map Grid.toRows)
private def box27919_8_gram104_run0 : Option (Grid 12) := box27919_8_gram104_run0Rows.map Grid.ofRows
private theorem box27919_8_gram104_run0_eq : (box27919_8_gram103_left.bind (run row27919Orientation.signs 25 0x52a9a295a593a543a352a395a394a57494539253a791534132705287a1949783987385738273917397539453537143717031)) = box27919_8_gram104_run0 := by decide +kernel

private theorem box27919_8_gram104_run : box27919_8_gram103_left.bind (run row27919Orientation.signs 25 0x52a9a295a593a543a352a395a394a57494539253a791534132705287a1949783987385738273917397539453537143717031) = box27919_8_gram104_run0 :=
  box27919_8_gram104_run0_eq

def box27919_8_gram104 : Tree 12 := .close 25 0x52a9a295a593a543a352a395a394a57494539253a791534132705287a1949783987385738273917397539453537143717031
private theorem box27919_8_gram104_checked : box27919_8_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram103_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram104_run (by decide +kernel)

private def box27919_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram103_right.bind (run row27919Orientation.signs 28 0x208660826072806276818621618060b56175b084617365828471527140315021213063206084857382738173807350735371437132717031))).map Grid.toRows)
private def box27919_8_gram105_run0 : Option (Grid 12) := box27919_8_gram105_run0Rows.map Grid.ofRows
private theorem box27919_8_gram105_run0_eq : (box27919_8_gram103_right.bind (run row27919Orientation.signs 28 0x208660826072806276818621618060b56175b084617365828471527140315021213063206084857382738173807350735371437132717031)) = box27919_8_gram105_run0 := by decide +kernel

private theorem box27919_8_gram105_run : box27919_8_gram103_right.bind (run row27919Orientation.signs 28 0x208660826072806276818621618060b56175b084617365828471527140315021213063206084857382738173807350735371437132717031) = box27919_8_gram105_run0 :=
  box27919_8_gram105_run0_eq

def box27919_8_gram105 : Tree 12 := .close 28 0x208660826072806276818621618060b56175b084617365828471527140315021213063206084857382738173807350735371437132717031
private theorem box27919_8_gram105_checked : box27919_8_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram103_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram105_run (by decide +kernel)

def box27919_8_gram103 : Tree 12 := .split 15 0x32102130321021303210847140312130b4758173b7815471437182713271 3 7 (85784143489685) box27919_8_gram104 box27919_8_gram105
private theorem box27919_8_gram103_checked : box27919_8_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram102_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram103_run box27919_8_gram103_left_eq box27919_8_gram103_right_eq box27919_8_gram104_checked box27919_8_gram105_checked

private def box27919_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram102_right.bind (run row27919Orientation.signs 15 0x827121808271b781218082712130b175b785857381738073547153717031))).map Grid.toRows)
private def box27919_8_gram106_run0 : Option (Grid 12) := box27919_8_gram106_run0Rows.map Grid.ofRows
private theorem box27919_8_gram106_run0_eq : (box27919_8_gram102_right.bind (run row27919Orientation.signs 15 0x827121808271b781218082712130b175b785857381738073547153717031)) = box27919_8_gram106_run0 := by decide +kernel

private theorem box27919_8_gram106_run : box27919_8_gram102_right.bind (run row27919Orientation.signs 15 0x827121808271b781218082712130b175b785857381738073547153717031) = box27919_8_gram106_run0 :=
  box27919_8_gram106_run0_eq

private def box27919_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram106_run0 0 0 3 7 (85784143489685) false).map Grid.toRows)
private def box27919_8_gram106_left : Option (Grid 12) := box27919_8_gram106_leftRows.map Grid.ofRows
private theorem box27919_8_gram106_left_eq : splitChild? row27919Orientation.signs box27919_8_gram106_run0 0 0 3 7 (85784143489685) false = box27919_8_gram106_left := by decide +kernel

private def box27919_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram106_run0 0 0 3 7 (85784143489685) true).map Grid.toRows)
private def box27919_8_gram106_right : Option (Grid 12) := box27919_8_gram106_rightRows.map Grid.ofRows
private theorem box27919_8_gram106_right_eq : splitChild? row27919Orientation.signs box27919_8_gram106_run0 0 0 3 7 (85784143489685) true = box27919_8_gram106_right := by decide +kernel

private def box27919_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram106_left.bind (run row27919Orientation.signs 20 0x32a5a395a593a543a352a395a574a7913270a1949783987352739173975394535371437170313270))).map Grid.toRows)
private def box27919_8_gram107_run0 : Option (Grid 12) := box27919_8_gram107_run0Rows.map Grid.ofRows
private theorem box27919_8_gram107_run0_eq : (box27919_8_gram106_left.bind (run row27919Orientation.signs 20 0x32a5a395a593a543a352a395a574a7913270a1949783987352739173975394535371437170313270)) = box27919_8_gram107_run0 := by decide +kernel

private theorem box27919_8_gram107_run : box27919_8_gram106_left.bind (run row27919Orientation.signs 20 0x32a5a395a593a543a352a395a574a7913270a1949783987352739173975394535371437170313270) = box27919_8_gram107_run0 :=
  box27919_8_gram107_run0_eq

def box27919_8_gram107 : Tree 12 := .close 20 0x32a5a395a593a543a352a395a574a7913270a1949783987352739173975394535371437170313270
private theorem box27919_8_gram107_checked : box27919_8_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram106_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram107_run (by decide +kernel)

private def box27919_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram106_right.bind (run row27919Orientation.signs 19 0x21b6b1756182b2818271218061b5b785b1756184658285718471827152712180817380737031))).map Grid.toRows)
private def box27919_8_gram108_run0 : Option (Grid 12) := box27919_8_gram108_run0Rows.map Grid.ofRows
private theorem box27919_8_gram108_run0_eq : (box27919_8_gram106_right.bind (run row27919Orientation.signs 19 0x21b6b1756182b2818271218061b5b785b1756184658285718471827152712180817380737031)) = box27919_8_gram108_run0 := by decide +kernel

private theorem box27919_8_gram108_run : box27919_8_gram106_right.bind (run row27919Orientation.signs 19 0x21b6b1756182b2818271218061b5b785b1756184658285718471827152712180817380737031) = box27919_8_gram108_run0 :=
  box27919_8_gram108_run0_eq

def box27919_8_gram108 : Tree 12 := .close 19 0x21b6b1756182b2818271218061b5b785b1756184658285718471827152712180817380737031
private theorem box27919_8_gram108_checked : box27919_8_gram108.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram106_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram108_run (by decide +kernel)

def box27919_8_gram106 : Tree 12 := .split 15 0x827121808271b781218082712130b175b785857381738073547153717031 3 7 (85784143489685) box27919_8_gram107 box27919_8_gram108
private theorem box27919_8_gram106_checked : box27919_8_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram102_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram106_run box27919_8_gram106_left_eq box27919_8_gram106_right_eq box27919_8_gram107_checked box27919_8_gram108_checked

def box27919_8_gram102 : Tree 12 := .split 1 0x9783 1 7 (-85784143489685) box27919_8_gram103 box27919_8_gram106
private theorem box27919_8_gram102_checked : box27919_8_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram98_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram102_run box27919_8_gram102_left_eq box27919_8_gram102_right_eq box27919_8_gram103_checked box27919_8_gram106_checked

def box27919_8_gram98 : Tree 12 := .split 7 0x3210985321304375857353713271 3 7 (80006588117722) box27919_8_gram99 box27919_8_gram102
private theorem box27919_8_gram98_checked : box27919_8_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram97_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram98_run box27919_8_gram98_left_eq box27919_8_gram98_right_eq box27919_8_gram99_checked box27919_8_gram102_checked

private def box27919_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram97_right.bind (run row27919Orientation.signs 9 0x917397839875437597838173975385715371))).map Grid.toRows)
private def box27919_8_gram109_run0 : Option (Grid 12) := box27919_8_gram109_run0Rows.map Grid.ofRows
private theorem box27919_8_gram109_run0_eq : (box27919_8_gram97_right.bind (run row27919Orientation.signs 9 0x917397839875437597838173975385715371)) = box27919_8_gram109_run0 := by decide +kernel

private theorem box27919_8_gram109_run : box27919_8_gram97_right.bind (run row27919Orientation.signs 9 0x917397839875437597838173975385715371) = box27919_8_gram109_run0 :=
  box27919_8_gram109_run0_eq

private def box27919_8_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram109_run0 0 0 3 7 (80006588117722) false).map Grid.toRows)
private def box27919_8_gram109_left : Option (Grid 12) := box27919_8_gram109_leftRows.map Grid.ofRows
private theorem box27919_8_gram109_left_eq : splitChild? row27919Orientation.signs box27919_8_gram109_run0 0 0 3 7 (80006588117722) false = box27919_8_gram109_left := by decide +kernel

private def box27919_8_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram109_run0 0 0 3 7 (80006588117722) true).map Grid.toRows)
private def box27919_8_gram109_right : Option (Grid 12) := box27919_8_gram109_rightRows.map Grid.ofRows
private theorem box27919_8_gram109_right_eq : splitChild? row27919Orientation.signs box27919_8_gram109_run0 0 0 3 7 (80006588117722) true = box27919_8_gram109_right := by decide +kernel

private def box27919_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram109_left.bind (run row27919Orientation.signs 1 0x9871))).map Grid.toRows)
private def box27919_8_gram110_run0 : Option (Grid 12) := box27919_8_gram110_run0Rows.map Grid.ofRows
private theorem box27919_8_gram110_run0_eq : (box27919_8_gram109_left.bind (run row27919Orientation.signs 1 0x9871)) = box27919_8_gram110_run0 := by decide +kernel

private theorem box27919_8_gram110_run : box27919_8_gram109_left.bind (run row27919Orientation.signs 1 0x9871) = box27919_8_gram110_run0 :=
  box27919_8_gram110_run0_eq

private def box27919_8_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram110_run0 0 0 1 7 (-74229032745759) false).map Grid.toRows)
private def box27919_8_gram110_left : Option (Grid 12) := box27919_8_gram110_leftRows.map Grid.ofRows
private theorem box27919_8_gram110_left_eq : splitChild? row27919Orientation.signs box27919_8_gram110_run0 0 0 1 7 (-74229032745759) false = box27919_8_gram110_left := by decide +kernel

private def box27919_8_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram110_run0 0 0 1 7 (-74229032745759) true).map Grid.toRows)
private def box27919_8_gram110_right : Option (Grid 12) := box27919_8_gram110_rightRows.map Grid.ofRows
private theorem box27919_8_gram110_right_eq : splitChild? row27919Orientation.signs box27919_8_gram110_run0 0 0 1 7 (-74229032745759) true = box27919_8_gram110_right := by decide +kernel

private def box27919_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram110_left.bind (run row27919Orientation.signs 2 0x54717031))).map Grid.toRows)
private def box27919_8_gram111_run0 : Option (Grid 12) := box27919_8_gram111_run0Rows.map Grid.ofRows
private theorem box27919_8_gram111_run0_eq : (box27919_8_gram110_left.bind (run row27919Orientation.signs 2 0x54717031)) = box27919_8_gram111_run0 := by decide +kernel

private theorem box27919_8_gram111_run : box27919_8_gram110_left.bind (run row27919Orientation.signs 2 0x54717031) = box27919_8_gram111_run0 :=
  box27919_8_gram111_run0_eq

private def box27919_8_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram111_run0 0 0 3 7 (74229032745759) false).map Grid.toRows)
private def box27919_8_gram111_left : Option (Grid 12) := box27919_8_gram111_leftRows.map Grid.ofRows
private theorem box27919_8_gram111_left_eq : splitChild? row27919Orientation.signs box27919_8_gram111_run0 0 0 3 7 (74229032745759) false = box27919_8_gram111_left := by decide +kernel

private def box27919_8_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram111_run0 0 0 3 7 (74229032745759) true).map Grid.toRows)
private def box27919_8_gram111_right : Option (Grid 12) := box27919_8_gram111_rightRows.map Grid.ofRows
private theorem box27919_8_gram111_right_eq : splitChild? row27919Orientation.signs box27919_8_gram111_run0 0 0 3 7 (74229032745759) true = box27919_8_gram111_right := by decide +kernel

private def box27919_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram111_left.bind (run row27919Orientation.signs 19 0xa354a593a352a395a574a2745273a79142313270a19491732173975394535371437170313270))).map Grid.toRows)
private def box27919_8_gram112_run0 : Option (Grid 12) := box27919_8_gram112_run0Rows.map Grid.ofRows
private theorem box27919_8_gram112_run0_eq : (box27919_8_gram111_left.bind (run row27919Orientation.signs 19 0xa354a593a352a395a574a2745273a79142313270a19491732173975394535371437170313270)) = box27919_8_gram112_run0 := by decide +kernel

private theorem box27919_8_gram112_run : box27919_8_gram111_left.bind (run row27919Orientation.signs 19 0xa354a593a352a395a574a2745273a79142313270a19491732173975394535371437170313270) = box27919_8_gram112_run0 :=
  box27919_8_gram112_run0_eq

def box27919_8_gram112 : Tree 12 := .close 19 0xa354a593a352a395a574a2745273a79142313270a19491732173975394535371437170313270
private theorem box27919_8_gram112_checked : box27919_8_gram112.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram111_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram112_run (by decide +kernel)

private def box27919_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram111_right.bind (run row27919Orientation.signs 25 0xa354a593a352a395a295a574a27452739253a791423121803270a19497839873827391738073975394535371437170313270))).map Grid.toRows)
private def box27919_8_gram113_run0 : Option (Grid 12) := box27919_8_gram113_run0Rows.map Grid.ofRows
private theorem box27919_8_gram113_run0_eq : (box27919_8_gram111_right.bind (run row27919Orientation.signs 25 0xa354a593a352a395a295a574a27452739253a791423121803270a19497839873827391738073975394535371437170313270)) = box27919_8_gram113_run0 := by decide +kernel

private theorem box27919_8_gram113_run : box27919_8_gram111_right.bind (run row27919Orientation.signs 25 0xa354a593a352a395a295a574a27452739253a791423121803270a19497839873827391738073975394535371437170313270) = box27919_8_gram113_run0 :=
  box27919_8_gram113_run0_eq

def box27919_8_gram113 : Tree 12 := .close 25 0xa354a593a352a395a295a574a27452739253a791423121803270a19497839873827391738073975394535371437170313270
private theorem box27919_8_gram113_checked : box27919_8_gram113.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram111_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram113_run (by decide +kernel)

def box27919_8_gram111 : Tree 12 := .split 2 0x54717031 3 7 (74229032745759) box27919_8_gram112 box27919_8_gram113
private theorem box27919_8_gram111_checked : box27919_8_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram110_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram111_run box27919_8_gram111_left_eq box27919_8_gram111_right_eq box27919_8_gram112_checked box27919_8_gram113_checked

private def box27919_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram110_right.bind (run row27919Orientation.signs 2 0x54717031))).map Grid.toRows)
private def box27919_8_gram114_run0 : Option (Grid 12) := box27919_8_gram114_run0Rows.map Grid.ofRows
private theorem box27919_8_gram114_run0_eq : (box27919_8_gram110_right.bind (run row27919Orientation.signs 2 0x54717031)) = box27919_8_gram114_run0 := by decide +kernel

private theorem box27919_8_gram114_run : box27919_8_gram110_right.bind (run row27919Orientation.signs 2 0x54717031) = box27919_8_gram114_run0 :=
  box27919_8_gram114_run0_eq

private def box27919_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram114_run0 0 0 3 7 (74229032745759) false).map Grid.toRows)
private def box27919_8_gram114_left : Option (Grid 12) := box27919_8_gram114_leftRows.map Grid.ofRows
private theorem box27919_8_gram114_left_eq : splitChild? row27919Orientation.signs box27919_8_gram114_run0 0 0 3 7 (74229032745759) false = box27919_8_gram114_left := by decide +kernel

private def box27919_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram114_run0 0 0 3 7 (74229032745759) true).map Grid.toRows)
private def box27919_8_gram114_right : Option (Grid 12) := box27919_8_gram114_rightRows.map Grid.ofRows
private theorem box27919_8_gram114_right_eq : splitChild? row27919Orientation.signs box27919_8_gram114_run0 0 0 3 7 (74229032745759) true = box27919_8_gram114_right := by decide +kernel

private def box27919_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram114_left.bind (run row27919Orientation.signs 20 0x52a3a5935273a253a543a35232a5a395a5745273a79153413270a194917397539453537143717031))).map Grid.toRows)
private def box27919_8_gram115_run0 : Option (Grid 12) := box27919_8_gram115_run0Rows.map Grid.ofRows
private theorem box27919_8_gram115_run0_eq : (box27919_8_gram114_left.bind (run row27919Orientation.signs 20 0x52a3a5935273a253a543a35232a5a395a5745273a79153413270a194917397539453537143717031)) = box27919_8_gram115_run0 := by decide +kernel

private theorem box27919_8_gram115_run : box27919_8_gram114_left.bind (run row27919Orientation.signs 20 0x52a3a5935273a253a543a35232a5a395a5745273a79153413270a194917397539453537143717031) = box27919_8_gram115_run0 :=
  box27919_8_gram115_run0_eq

def box27919_8_gram115 : Tree 12 := .close 20 0x52a3a5935273a253a543a35232a5a395a5745273a79153413270a194917397539453537143717031
private theorem box27919_8_gram115_checked : box27919_8_gram115.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram114_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram115_run (by decide +kernel)

private def box27919_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram114_right.bind (run row27919Orientation.signs 30 0x52a3a5935273a253a543a35232a5a395a295a574a27452739253a791427142803270a194978398738273917321738073975394535371437170313270))).map Grid.toRows)
private def box27919_8_gram116_run0 : Option (Grid 12) := box27919_8_gram116_run0Rows.map Grid.ofRows
private theorem box27919_8_gram116_run0_eq : (box27919_8_gram114_right.bind (run row27919Orientation.signs 30 0x52a3a5935273a253a543a35232a5a395a295a574a27452739253a791427142803270a194978398738273917321738073975394535371437170313270)) = box27919_8_gram116_run0 := by decide +kernel

private theorem box27919_8_gram116_run : box27919_8_gram114_right.bind (run row27919Orientation.signs 30 0x52a3a5935273a253a543a35232a5a395a295a574a27452739253a791427142803270a194978398738273917321738073975394535371437170313270) = box27919_8_gram116_run0 :=
  box27919_8_gram116_run0_eq

def box27919_8_gram116 : Tree 12 := .close 30 0x52a3a5935273a253a543a35232a5a395a295a574a27452739253a791427142803270a194978398738273917321738073975394535371437170313270
private theorem box27919_8_gram116_checked : box27919_8_gram116.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram114_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram116_run (by decide +kernel)

def box27919_8_gram114 : Tree 12 := .split 2 0x54717031 3 7 (74229032745759) box27919_8_gram115 box27919_8_gram116
private theorem box27919_8_gram114_checked : box27919_8_gram114.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram110_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram114_run box27919_8_gram114_left_eq box27919_8_gram114_right_eq box27919_8_gram115_checked box27919_8_gram116_checked

def box27919_8_gram110 : Tree 12 := .split 1 0x9871 1 7 (-74229032745759) box27919_8_gram111 box27919_8_gram114
private theorem box27919_8_gram110_checked : box27919_8_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram109_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram110_run box27919_8_gram110_left_eq box27919_8_gram110_right_eq box27919_8_gram111_checked box27919_8_gram114_checked

private def box27919_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram109_right.bind (run row27919Orientation.signs 2 0x97839871))).map Grid.toRows)
private def box27919_8_gram117_run0 : Option (Grid 12) := box27919_8_gram117_run0Rows.map Grid.ofRows
private theorem box27919_8_gram117_run0_eq : (box27919_8_gram109_right.bind (run row27919Orientation.signs 2 0x97839871)) = box27919_8_gram117_run0 := by decide +kernel

private theorem box27919_8_gram117_run : box27919_8_gram109_right.bind (run row27919Orientation.signs 2 0x97839871) = box27919_8_gram117_run0 :=
  box27919_8_gram117_run0_eq

private def box27919_8_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram117_run0 0 0 1 7 (-74229032745759) false).map Grid.toRows)
private def box27919_8_gram117_left : Option (Grid 12) := box27919_8_gram117_leftRows.map Grid.ofRows
private theorem box27919_8_gram117_left_eq : splitChild? row27919Orientation.signs box27919_8_gram117_run0 0 0 1 7 (-74229032745759) false = box27919_8_gram117_left := by decide +kernel

private def box27919_8_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram117_run0 0 0 1 7 (-74229032745759) true).map Grid.toRows)
private def box27919_8_gram117_right : Option (Grid 12) := box27919_8_gram117_rightRows.map Grid.ofRows
private theorem box27919_8_gram117_right_eq : splitChild? row27919Orientation.signs box27919_8_gram117_run0 0 0 1 7 (-74229032745759) true = box27919_8_gram117_right := by decide +kernel

private def box27919_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram117_left.bind (run row27919Orientation.signs 9 0xb175b7858571827132708173547132717031))).map Grid.toRows)
private def box27919_8_gram118_run0 : Option (Grid 12) := box27919_8_gram118_run0Rows.map Grid.ofRows
private theorem box27919_8_gram118_run0_eq : (box27919_8_gram117_left.bind (run row27919Orientation.signs 9 0xb175b7858571827132708173547132717031)) = box27919_8_gram118_run0 := by decide +kernel

private theorem box27919_8_gram118_run : box27919_8_gram117_left.bind (run row27919Orientation.signs 9 0xb175b7858571827132708173547132717031) = box27919_8_gram118_run0 :=
  box27919_8_gram118_run0_eq

private def box27919_8_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram118_run0 0 0 3 7 (85784143489685) false).map Grid.toRows)
private def box27919_8_gram118_left : Option (Grid 12) := box27919_8_gram118_leftRows.map Grid.ofRows
private theorem box27919_8_gram118_left_eq : splitChild? row27919Orientation.signs box27919_8_gram118_run0 0 0 3 7 (85784143489685) false = box27919_8_gram118_left := by decide +kernel

private def box27919_8_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram118_run0 0 0 3 7 (85784143489685) true).map Grid.toRows)
private def box27919_8_gram118_right : Option (Grid 12) := box27919_8_gram118_rightRows.map Grid.ofRows
private theorem box27919_8_gram118_right_eq : splitChild? row27919Orientation.signs box27919_8_gram118_run0 0 0 3 7 (85784143489685) true = box27919_8_gram118_right := by decide +kernel

private def box27919_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram118_left.bind (run row27919Orientation.signs 32 0xa174a754a793a593a193a753a543a352a395a29592a4a574a2749273527391739253a7914271428021803270a19497839873827391738073975394535371437170313270))).map Grid.toRows)
private def box27919_8_gram119_run0 : Option (Grid 12) := box27919_8_gram119_run0Rows.map Grid.ofRows
private theorem box27919_8_gram119_run0_eq : (box27919_8_gram118_left.bind (run row27919Orientation.signs 32 0xa174a754a793a593a193a753a543a352a395a29592a4a574a2749273527391739253a7914271428021803270a19497839873827391738073975394535371437170313270)) = box27919_8_gram119_run0 := by decide +kernel

private def box27919_8_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram119_run0.bind (run row27919Orientation.signs 2 0xa174a754))).map Grid.toRows)
private def box27919_8_gram119_run32 : Option (Grid 12) := box27919_8_gram119_run32Rows.map Grid.ofRows
private theorem box27919_8_gram119_run32_eq : (box27919_8_gram119_run0.bind (run row27919Orientation.signs 2 0xa174a754)) = box27919_8_gram119_run32 := by decide +kernel

private theorem box27919_8_gram119_run : box27919_8_gram118_left.bind (run row27919Orientation.signs 34 0xa174a754a793a593a193a753a543a352a395a29592a4a574a2749273527391739253a7914271428021803270a19497839873827391738073975394535371437170313270) = box27919_8_gram119_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0xa174a754a793a593a193a753a543a352a395a29592a4a574a2749273527391739253a7914271428021803270a19497839873827391738073975394535371437170313270 box27919_8_gram119_run0_eq (box27919_8_gram119_run32_eq)

def box27919_8_gram119 : Tree 12 := .close 34 0xa174a754a793a593a193a753a543a352a395a29592a4a574a2749273527391739253a7914271428021803270a19497839873827391738073975394535371437170313270
private theorem box27919_8_gram119_checked : box27919_8_gram119.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram118_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram119_run (by decide +kernel)

private def box27919_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram118_right.bind (run row27919Orientation.signs 15 0x21b6b285618461828571847182715271218061b882738173807332717031))).map Grid.toRows)
private def box27919_8_gram120_run0 : Option (Grid 12) := box27919_8_gram120_run0Rows.map Grid.ofRows
private theorem box27919_8_gram120_run0_eq : (box27919_8_gram118_right.bind (run row27919Orientation.signs 15 0x21b6b285618461828571847182715271218061b882738173807332717031)) = box27919_8_gram120_run0 := by decide +kernel

private theorem box27919_8_gram120_run : box27919_8_gram118_right.bind (run row27919Orientation.signs 15 0x21b6b285618461828571847182715271218061b882738173807332717031) = box27919_8_gram120_run0 :=
  box27919_8_gram120_run0_eq

def box27919_8_gram120 : Tree 12 := .close 15 0x21b6b285618461828571847182715271218061b882738173807332717031
private theorem box27919_8_gram120_checked : box27919_8_gram120.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram118_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram120_run (by decide +kernel)

def box27919_8_gram118 : Tree 12 := .split 9 0xb175b7858571827132708173547132717031 3 7 (85784143489685) box27919_8_gram119 box27919_8_gram120
private theorem box27919_8_gram118_checked : box27919_8_gram118.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram117_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram118_run box27919_8_gram118_left_eq box27919_8_gram118_right_eq box27919_8_gram119_checked box27919_8_gram120_checked

private def box27919_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram117_right.bind (run row27919Orientation.signs 7 0xb175b78585713270817354717031))).map Grid.toRows)
private def box27919_8_gram121_run0 : Option (Grid 12) := box27919_8_gram121_run0Rows.map Grid.ofRows
private theorem box27919_8_gram121_run0_eq : (box27919_8_gram117_right.bind (run row27919Orientation.signs 7 0xb175b78585713270817354717031)) = box27919_8_gram121_run0 := by decide +kernel

private theorem box27919_8_gram121_run : box27919_8_gram117_right.bind (run row27919Orientation.signs 7 0xb175b78585713270817354717031) = box27919_8_gram121_run0 :=
  box27919_8_gram121_run0_eq

private def box27919_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram121_run0 0 0 3 7 (85784143489685) false).map Grid.toRows)
private def box27919_8_gram121_left : Option (Grid 12) := box27919_8_gram121_leftRows.map Grid.ofRows
private theorem box27919_8_gram121_left_eq : splitChild? row27919Orientation.signs box27919_8_gram121_run0 0 0 3 7 (85784143489685) false = box27919_8_gram121_left := by decide +kernel

private def box27919_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram121_run0 0 0 3 7 (85784143489685) true).map Grid.toRows)
private def box27919_8_gram121_right : Option (Grid 12) := box27919_8_gram121_rightRows.map Grid.ofRows
private theorem box27919_8_gram121_right_eq : splitChild? row27919Orientation.signs box27919_8_gram121_run0 0 0 3 7 (85784143489685) true = box27919_8_gram121_right := by decide +kernel

private def box27919_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram121_left.bind (run row27919Orientation.signs 32 0xa893a862a352a8212180a395a29592a4a574a274a17492738273a7914271428021803270a8b9a1949783987382735273917381738073975394539253537143717031))).map Grid.toRows)
private def box27919_8_gram122_run0 : Option (Grid 12) := box27919_8_gram122_run0Rows.map Grid.ofRows
private theorem box27919_8_gram122_run0_eq : (box27919_8_gram121_left.bind (run row27919Orientation.signs 32 0xa893a862a352a8212180a395a29592a4a574a274a17492738273a7914271428021803270a8b9a1949783987382735273917381738073975394539253537143717031)) = box27919_8_gram122_run0 := by decide +kernel

private def box27919_8_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram122_run0.bind (run row27919Orientation.signs 1 0xa893))).map Grid.toRows)
private def box27919_8_gram122_run32 : Option (Grid 12) := box27919_8_gram122_run32Rows.map Grid.ofRows
private theorem box27919_8_gram122_run32_eq : (box27919_8_gram122_run0.bind (run row27919Orientation.signs 1 0xa893)) = box27919_8_gram122_run32 := by decide +kernel

private theorem box27919_8_gram122_run : box27919_8_gram121_left.bind (run row27919Orientation.signs 33 0xa893a862a352a8212180a395a29592a4a574a274a17492738273a7914271428021803270a8b9a1949783987382735273917381738073975394539253537143717031) = box27919_8_gram122_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0xa893a862a352a8212180a395a29592a4a574a274a17492738273a7914271428021803270a8b9a1949783987382735273917381738073975394539253537143717031 box27919_8_gram122_run0_eq (box27919_8_gram122_run32_eq)

def box27919_8_gram122 : Tree 12 := .close 33 0xa893a862a352a8212180a395a29592a4a574a274a17492738273a7914271428021803270a8b9a1949783987382735273917381738073975394539253537143717031
private theorem box27919_8_gram122_checked : box27919_8_gram122.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram121_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram122_run (by decide +kernel)

private def box27919_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram121_right.bind (run row27919Orientation.signs 15 0x21b6b285618452736182857182712180327061b882738173807353717031))).map Grid.toRows)
private def box27919_8_gram123_run0 : Option (Grid 12) := box27919_8_gram123_run0Rows.map Grid.ofRows
private theorem box27919_8_gram123_run0_eq : (box27919_8_gram121_right.bind (run row27919Orientation.signs 15 0x21b6b285618452736182857182712180327061b882738173807353717031)) = box27919_8_gram123_run0 := by decide +kernel

private theorem box27919_8_gram123_run : box27919_8_gram121_right.bind (run row27919Orientation.signs 15 0x21b6b285618452736182857182712180327061b882738173807353717031) = box27919_8_gram123_run0 :=
  box27919_8_gram123_run0_eq

def box27919_8_gram123 : Tree 12 := .close 15 0x21b6b285618452736182857182712180327061b882738173807353717031
private theorem box27919_8_gram123_checked : box27919_8_gram123.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram121_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram123_run (by decide +kernel)

def box27919_8_gram121 : Tree 12 := .split 7 0xb175b78585713270817354717031 3 7 (85784143489685) box27919_8_gram122 box27919_8_gram123
private theorem box27919_8_gram121_checked : box27919_8_gram121.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram117_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram121_run box27919_8_gram121_left_eq box27919_8_gram121_right_eq box27919_8_gram122_checked box27919_8_gram123_checked

def box27919_8_gram117 : Tree 12 := .split 2 0x97839871 1 7 (-74229032745759) box27919_8_gram118 box27919_8_gram121
private theorem box27919_8_gram117_checked : box27919_8_gram117.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram109_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram117_run box27919_8_gram117_left_eq box27919_8_gram117_right_eq box27919_8_gram118_checked box27919_8_gram121_checked

def box27919_8_gram109 : Tree 12 := .split 9 0x917397839875437597838173975385715371 3 7 (80006588117722) box27919_8_gram110 box27919_8_gram117
private theorem box27919_8_gram109_checked : box27919_8_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram97_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram109_run box27919_8_gram109_left_eq box27919_8_gram109_right_eq box27919_8_gram110_checked box27919_8_gram117_checked

def box27919_8_gram97 : Tree 12 := .split 0 0x0 1 7 (-80006588117722) box27919_8_gram98 box27919_8_gram109
private theorem box27919_8_gram97_checked : box27919_8_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram96_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram97_run box27919_8_gram97_left_eq box27919_8_gram97_right_eq box27919_8_gram98_checked box27919_8_gram109_checked

private def box27919_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram96_right.bind (run row27919Orientation.signs 16 0x98713210917597834251502121303210b0952130987597839753504343713271))).map Grid.toRows)
private def box27919_8_gram124_run0 : Option (Grid 12) := box27919_8_gram124_run0Rows.map Grid.ofRows
private theorem box27919_8_gram124_run0_eq : (box27919_8_gram96_right.bind (run row27919Orientation.signs 16 0x98713210917597834251502121303210b0952130987597839753504343713271)) = box27919_8_gram124_run0 := by decide +kernel

private theorem box27919_8_gram124_run : box27919_8_gram96_right.bind (run row27919Orientation.signs 16 0x98713210917597834251502121303210b0952130987597839753504343713271) = box27919_8_gram124_run0 :=
  box27919_8_gram124_run0_eq

private def box27919_8_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram124_run0 0 0 1 7 (-80006588117722) false).map Grid.toRows)
private def box27919_8_gram124_left : Option (Grid 12) := box27919_8_gram124_leftRows.map Grid.ofRows
private theorem box27919_8_gram124_left_eq : splitChild? row27919Orientation.signs box27919_8_gram124_run0 0 0 1 7 (-80006588117722) false = box27919_8_gram124_left := by decide +kernel

private def box27919_8_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram124_run0 0 0 1 7 (-80006588117722) true).map Grid.toRows)
private def box27919_8_gram124_right : Option (Grid 12) := box27919_8_gram124_rightRows.map Grid.ofRows
private theorem box27919_8_gram124_right_eq : splitChild? row27919Orientation.signs box27919_8_gram124_run0 0 0 1 7 (-80006588117722) true = box27919_8_gram124_right := by decide +kernel

private def box27919_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram124_left.bind (run row27919Orientation.signs 10 0x3210827353214350213032102130547182713271))).map Grid.toRows)
private def box27919_8_gram125_run0 : Option (Grid 12) := box27919_8_gram125_run0Rows.map Grid.ofRows
private theorem box27919_8_gram125_run0_eq : (box27919_8_gram124_left.bind (run row27919Orientation.signs 10 0x3210827353214350213032102130547182713271)) = box27919_8_gram125_run0 := by decide +kernel

private theorem box27919_8_gram125_run : box27919_8_gram124_left.bind (run row27919Orientation.signs 10 0x3210827353214350213032102130547182713271) = box27919_8_gram125_run0 :=
  box27919_8_gram125_run0_eq

private def box27919_8_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram125_run0 0 0 3 7 (103116809605574) false).map Grid.toRows)
private def box27919_8_gram125_left : Option (Grid 12) := box27919_8_gram125_leftRows.map Grid.ofRows
private theorem box27919_8_gram125_left_eq : splitChild? row27919Orientation.signs box27919_8_gram125_run0 0 0 3 7 (103116809605574) false = box27919_8_gram125_left := by decide +kernel

private def box27919_8_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram125_run0 0 0 3 7 (103116809605574) true).map Grid.toRows)
private def box27919_8_gram125_right : Option (Grid 12) := box27919_8_gram125_rightRows.map Grid.ofRows
private theorem box27919_8_gram125_right_eq : splitChild? row27919Orientation.signs box27919_8_gram125_run0 0 0 3 7 (103116809605574) true = box27919_8_gram125_right := by decide +kernel

private def box27919_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram125_left.bind (run row27919Orientation.signs 20 0x20868673638260828062763263716021632061826152605265828573827381738073504343717031))).map Grid.toRows)
private def box27919_8_gram126_run0 : Option (Grid 12) := box27919_8_gram126_run0Rows.map Grid.ofRows
private theorem box27919_8_gram126_run0_eq : (box27919_8_gram125_left.bind (run row27919Orientation.signs 20 0x20868673638260828062763263716021632061826152605265828573827381738073504343717031)) = box27919_8_gram126_run0 := by decide +kernel

private theorem box27919_8_gram126_run : box27919_8_gram125_left.bind (run row27919Orientation.signs 20 0x20868673638260828062763263716021632061826152605265828573827381738073504343717031) = box27919_8_gram126_run0 :=
  box27919_8_gram126_run0_eq

def box27919_8_gram126 : Tree 12 := .close 20 0x20868673638260828062763263716021632061826152605265828573827381738073504343717031
private theorem box27919_8_gram126_checked : box27919_8_gram126.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram125_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram126_run (by decide +kernel)

private def box27919_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram125_right.bind (run row27919Orientation.signs 29 0x60b5b0848073b45365826082803270328471527140517031732153215021435021303210b398b475987382732173b75397535043813243713271))).map Grid.toRows)
private def box27919_8_gram127_run0 : Option (Grid 12) := box27919_8_gram127_run0Rows.map Grid.ofRows
private theorem box27919_8_gram127_run0_eq : (box27919_8_gram125_right.bind (run row27919Orientation.signs 29 0x60b5b0848073b45365826082803270328471527140517031732153215021435021303210b398b475987382732173b75397535043813243713271)) = box27919_8_gram127_run0 := by decide +kernel

private theorem box27919_8_gram127_run : box27919_8_gram125_right.bind (run row27919Orientation.signs 29 0x60b5b0848073b45365826082803270328471527140517031732153215021435021303210b398b475987382732173b75397535043813243713271) = box27919_8_gram127_run0 :=
  box27919_8_gram127_run0_eq

def box27919_8_gram127 : Tree 12 := .close 29 0x60b5b0848073b45365826082803270328471527140517031732153215021435021303210b398b475987382732173b75397535043813243713271
private theorem box27919_8_gram127_checked : box27919_8_gram127.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram125_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram127_run (by decide +kernel)

def box27919_8_gram125 : Tree 12 := .split 10 0x3210827353214350213032102130547182713271 3 7 (103116809605574) box27919_8_gram126 box27919_8_gram127
private theorem box27919_8_gram125_checked : box27919_8_gram125.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram124_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram125_run box27919_8_gram125_left_eq box27919_8_gram125_right_eq box27919_8_gram126_checked box27919_8_gram127_checked

private def box27919_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram124_right.bind (run row27919Orientation.signs 2 0x43505471))).map Grid.toRows)
private def box27919_8_gram128_run0 : Option (Grid 12) := box27919_8_gram128_run0Rows.map Grid.ofRows
private theorem box27919_8_gram128_run0_eq : (box27919_8_gram124_right.bind (run row27919Orientation.signs 2 0x43505471)) = box27919_8_gram128_run0 := by decide +kernel

private theorem box27919_8_gram128_run : box27919_8_gram124_right.bind (run row27919Orientation.signs 2 0x43505471) = box27919_8_gram128_run0 :=
  box27919_8_gram128_run0_eq

private def box27919_8_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram128_run0 0 0 3 7 (103116809605574) false).map Grid.toRows)
private def box27919_8_gram128_left : Option (Grid 12) := box27919_8_gram128_leftRows.map Grid.ofRows
private theorem box27919_8_gram128_left_eq : splitChild? row27919Orientation.signs box27919_8_gram128_run0 0 0 3 7 (103116809605574) false = box27919_8_gram128_left := by decide +kernel

private def box27919_8_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram128_run0 0 0 3 7 (103116809605574) true).map Grid.toRows)
private def box27919_8_gram128_right : Option (Grid 12) := box27919_8_gram128_rightRows.map Grid.ofRows
private theorem box27919_8_gram128_right_eq : splitChild? row27919Orientation.signs box27919_8_gram128_run0 0 0 3 7 (103116809605574) true = box27919_8_gram128_right := by decide +kernel

private def box27919_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram128_left.bind (run row27919Orientation.signs 12 0xb75321809475957397839873827381738073975353717031))).map Grid.toRows)
private def box27919_8_gram129_run0 : Option (Grid 12) := box27919_8_gram129_run0Rows.map Grid.ofRows
private theorem box27919_8_gram129_run0_eq : (box27919_8_gram128_left.bind (run row27919Orientation.signs 12 0xb75321809475957397839873827381738073975353717031)) = box27919_8_gram129_run0 := by decide +kernel

private theorem box27919_8_gram129_run : box27919_8_gram128_left.bind (run row27919Orientation.signs 12 0xb75321809475957397839873827381738073975353717031) = box27919_8_gram129_run0 :=
  box27919_8_gram129_run0_eq

private def box27919_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram129_run0 0 0 1 7 (-74229032745759) false).map Grid.toRows)
private def box27919_8_gram129_left : Option (Grid 12) := box27919_8_gram129_leftRows.map Grid.ofRows
private theorem box27919_8_gram129_left_eq : splitChild? row27919Orientation.signs box27919_8_gram129_run0 0 0 1 7 (-74229032745759) false = box27919_8_gram129_left := by decide +kernel

private def box27919_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram129_run0 0 0 1 7 (-74229032745759) true).map Grid.toRows)
private def box27919_8_gram129_right : Option (Grid 12) := box27919_8_gram129_rightRows.map Grid.ofRows
private theorem box27919_8_gram129_right_eq : splitChild? row27919Orientation.signs box27919_8_gram129_run0 0 0 1 7 (-74229032745759) true = box27919_8_gram129_right := by decide +kernel

private def box27919_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram129_left.bind (run row27919Orientation.signs 32 0x765176212130321065b861b86587328785b682a6b175a89365b26182a362763265718271b761b26182618621762161802180a840632032106387a395a295b175a574a764b75364826182a06280627632a791a2916481608163718271213063203210b39760b5b084a274a1749273b75365826182a791827121303210b39761b5b475b175a394a1946184b75365828271527142719480648021303210b397b785b7538571847140312130a8b9b3975097b78591738173807397539453925350438571547153714371327170313210))).map Grid.toRows)
private def box27919_8_gram130_run0 : Option (Grid 12) := box27919_8_gram130_run0Rows.map Grid.ofRows
private theorem box27919_8_gram130_run0_eq : (box27919_8_gram129_left.bind (run row27919Orientation.signs 32 0x765176212130321065b861b86587328785b682a6b175a89365b26182a362763265718271b761b26182618621762161802180a840632032106387a395a295b175a574a764b75364826182a06280627632a791a2916481608163718271213063203210b39760b5b084a274a1749273b75365826182a791827121303210b39761b5b475b175a394a1946184b75365828271527142719480648021303210b397b785b7538571847140312130a8b9b3975097b78591738173807397539453925350438571547153714371327170313210)) = box27919_8_gram130_run0 := by decide +kernel

private def box27919_8_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram130_run0.bind (run row27919Orientation.signs 32 0x765176212130321065b861b86587328785b682a6b175a89365b26182a362763265718271b761b26182618621762161802180a840632032106387a395a295b175a574a764b75364826182a06280627632a791a2916481608163718271213063203210b39760b5b084a274a1749273b75365826182a791827121303210b39761b5b475b175a394a1946184b7536582))).map Grid.toRows)
private def box27919_8_gram130_run32 : Option (Grid 12) := box27919_8_gram130_run32Rows.map Grid.ofRows
private theorem box27919_8_gram130_run32_eq : (box27919_8_gram130_run0.bind (run row27919Orientation.signs 32 0x765176212130321065b861b86587328785b682a6b175a89365b26182a362763265718271b761b26182618621762161802180a840632032106387a395a295b175a574a764b75364826182a06280627632a791a2916481608163718271213063203210b39760b5b084a274a1749273b75365826182a791827121303210b39761b5b475b175a394a1946184b7536582)) = box27919_8_gram130_run32 := by decide +kernel

private def box27919_8_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram130_run32.bind (run row27919Orientation.signs 32 0x765176212130321065b861b86587328785b682a6b175a89365b26182a362763265718271b761b26182618621762161802180a840632032106387a395a295b175a574a764b75364826182a0628062))).map Grid.toRows)
private def box27919_8_gram130_run64 : Option (Grid 12) := box27919_8_gram130_run64Rows.map Grid.ofRows
private theorem box27919_8_gram130_run64_eq : (box27919_8_gram130_run32.bind (run row27919Orientation.signs 32 0x765176212130321065b861b86587328785b682a6b175a89365b26182a362763265718271b761b26182618621762161802180a840632032106387a395a295b175a574a764b75364826182a0628062)) = box27919_8_gram130_run64 := by decide +kernel

private def box27919_8_gram130_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram130_run64.bind (run row27919Orientation.signs 7 0x765176212130321065b861b86587))).map Grid.toRows)
private def box27919_8_gram130_run96 : Option (Grid 12) := box27919_8_gram130_run96Rows.map Grid.ofRows
private theorem box27919_8_gram130_run96_eq : (box27919_8_gram130_run64.bind (run row27919Orientation.signs 7 0x765176212130321065b861b86587)) = box27919_8_gram130_run96 := by decide +kernel

private theorem box27919_8_gram130_run : box27919_8_gram129_left.bind (run row27919Orientation.signs 103 0x765176212130321065b861b86587328785b682a6b175a89365b26182a362763265718271b761b26182618621762161802180a840632032106387a395a295b175a574a764b75364826182a06280627632a791a2916481608163718271213063203210b39760b5b084a274a1749273b75365826182a791827121303210b39761b5b475b175a394a1946184b75365828271527142719480648021303210b397b785b7538571847140312130a8b9b3975097b78591738173807397539453925350438571547153714371327170313210) = box27919_8_gram130_run96 :=
  run_from_eq row27919Orientation.signs 32 71 0x765176212130321065b861b86587328785b682a6b175a89365b26182a362763265718271b761b26182618621762161802180a840632032106387a395a295b175a574a764b75364826182a06280627632a791a2916481608163718271213063203210b39760b5b084a274a1749273b75365826182a791827121303210b39761b5b475b175a394a1946184b75365828271527142719480648021303210b397b785b7538571847140312130a8b9b3975097b78591738173807397539453925350438571547153714371327170313210 box27919_8_gram130_run0_eq (run_from_eq row27919Orientation.signs 32 39 0x765176212130321065b861b86587328785b682a6b175a89365b26182a362763265718271b761b26182618621762161802180a840632032106387a395a295b175a574a764b75364826182a06280627632a791a2916481608163718271213063203210b39760b5b084a274a1749273b75365826182a791827121303210b39761b5b475b175a394a1946184b7536582 box27919_8_gram130_run32_eq (run_from_eq row27919Orientation.signs 32 7 0x765176212130321065b861b86587328785b682a6b175a89365b26182a362763265718271b761b26182618621762161802180a840632032106387a395a295b175a574a764b75364826182a0628062 box27919_8_gram130_run64_eq (box27919_8_gram130_run96_eq)))

def box27919_8_gram130 : Tree 12 := .close 103 0x765176212130321065b861b86587328785b682a6b175a89365b26182a362763265718271b761b26182618621762161802180a840632032106387a395a295b175a574a764b75364826182a06280627632a791a2916481608163718271213063203210b39760b5b084a274a1749273b75365826182a791827121303210b39761b5b475b175a394a1946184b75365828271527142719480648021303210b397b785b7538571847140312130a8b9b3975097b78591738173807397539453925350438571547153714371327170313210
private theorem box27919_8_gram130_checked : box27919_8_gram130.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram129_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram130_run (by decide +kernel)

private def box27919_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram129_right.bind (run row27919Orientation.signs 32 0xa893a862a352a281827182618621a890a5906180a84021305297329792a5a395a095a184a574a893a253a5436082a0628062a352a7916081a395a295a574a274a1746182a791827152714271218061b5b175a17492736582a79184718271218032705097b785a19461849173817390738073975394539253857154715371437182717031))).map Grid.toRows)
private def box27919_8_gram131_run0 : Option (Grid 12) := box27919_8_gram131_run0Rows.map Grid.ofRows
private theorem box27919_8_gram131_run0_eq : (box27919_8_gram129_right.bind (run row27919Orientation.signs 32 0xa893a862a352a281827182618621a890a5906180a84021305297329792a5a395a095a184a574a893a253a5436082a0628062a352a7916081a395a295a574a274a1746182a791827152714271218061b5b175a17492736582a79184718271218032705097b785a19461849173817390738073975394539253857154715371437182717031)) = box27919_8_gram131_run0 := by decide +kernel

private def box27919_8_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram131_run0.bind (run row27919Orientation.signs 32 0xa893a862a352a281827182618621a890a5906180a84021305297329792a5a395a095a184a574a893a253a5436082a0628062a352a7916081a395a295a574a274a1746182))).map Grid.toRows)
private def box27919_8_gram131_run32 : Option (Grid 12) := box27919_8_gram131_run32Rows.map Grid.ofRows
private theorem box27919_8_gram131_run32_eq : (box27919_8_gram131_run0.bind (run row27919Orientation.signs 32 0xa893a862a352a281827182618621a890a5906180a84021305297329792a5a395a095a184a574a893a253a5436082a0628062a352a7916081a395a295a574a274a1746182)) = box27919_8_gram131_run32 := by decide +kernel

private def box27919_8_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram131_run32.bind (run row27919Orientation.signs 2 0xa893a862))).map Grid.toRows)
private def box27919_8_gram131_run64 : Option (Grid 12) := box27919_8_gram131_run64Rows.map Grid.ofRows
private theorem box27919_8_gram131_run64_eq : (box27919_8_gram131_run32.bind (run row27919Orientation.signs 2 0xa893a862)) = box27919_8_gram131_run64 := by decide +kernel

private theorem box27919_8_gram131_run : box27919_8_gram129_right.bind (run row27919Orientation.signs 66 0xa893a862a352a281827182618621a890a5906180a84021305297329792a5a395a095a184a574a893a253a5436082a0628062a352a7916081a395a295a574a274a1746182a791827152714271218061b5b175a17492736582a79184718271218032705097b785a19461849173817390738073975394539253857154715371437182717031) = box27919_8_gram131_run64 :=
  run_from_eq row27919Orientation.signs 32 34 0xa893a862a352a281827182618621a890a5906180a84021305297329792a5a395a095a184a574a893a253a5436082a0628062a352a7916081a395a295a574a274a1746182a791827152714271218061b5b175a17492736582a79184718271218032705097b785a19461849173817390738073975394539253857154715371437182717031 box27919_8_gram131_run0_eq (run_from_eq row27919Orientation.signs 32 2 0xa893a862a352a281827182618621a890a5906180a84021305297329792a5a395a095a184a574a893a253a5436082a0628062a352a7916081a395a295a574a274a1746182 box27919_8_gram131_run32_eq (box27919_8_gram131_run64_eq))

def box27919_8_gram131 : Tree 12 := .close 66 0xa893a862a352a281827182618621a890a5906180a84021305297329792a5a395a095a184a574a893a253a5436082a0628062a352a7916081a395a295a574a274a1746182a791827152714271218061b5b175a17492736582a79184718271218032705097b785a19461849173817390738073975394539253857154715371437182717031
private theorem box27919_8_gram131_checked : box27919_8_gram131.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram129_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram131_run (by decide +kernel)

def box27919_8_gram129 : Tree 12 := .split 12 0xb75321809475957397839873827381738073975353717031 1 7 (-74229032745759) box27919_8_gram130 box27919_8_gram131
private theorem box27919_8_gram129_checked : box27919_8_gram129.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram128_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram129_run box27919_8_gram129_left_eq box27919_8_gram129_right_eq box27919_8_gram130_checked box27919_8_gram131_checked

private def box27919_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram128_right.bind (run row27919Orientation.signs 26 0x20868673827363826082806276326371602163206182615260522130321065828571527121308273817380735043437132717031))).map Grid.toRows)
private def box27919_8_gram132_run0 : Option (Grid 12) := box27919_8_gram132_run0Rows.map Grid.ofRows
private theorem box27919_8_gram132_run0_eq : (box27919_8_gram128_right.bind (run row27919Orientation.signs 26 0x20868673827363826082806276326371602163206182615260522130321065828571527121308273817380735043437132717031)) = box27919_8_gram132_run0 := by decide +kernel

private theorem box27919_8_gram132_run : box27919_8_gram128_right.bind (run row27919Orientation.signs 26 0x20868673827363826082806276326371602163206182615260522130321065828571527121308273817380735043437132717031) = box27919_8_gram132_run0 :=
  box27919_8_gram132_run0_eq

def box27919_8_gram132 : Tree 12 := .close 26 0x20868673827363826082806276326371602163206182615260522130321065828571527121308273817380735043437132717031
private theorem box27919_8_gram132_checked : box27919_8_gram132.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram128_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram132_run (by decide +kernel)

def box27919_8_gram128 : Tree 12 := .split 2 0x43505471 3 7 (103116809605574) box27919_8_gram129 box27919_8_gram132
private theorem box27919_8_gram128_checked : box27919_8_gram128.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram124_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram128_run box27919_8_gram128_left_eq box27919_8_gram128_right_eq box27919_8_gram129_checked box27919_8_gram132_checked

def box27919_8_gram124 : Tree 12 := .split 16 0x98713210917597834251502121303210b0952130987597839753504343713271 1 7 (-80006588117722) box27919_8_gram125 box27919_8_gram128
private theorem box27919_8_gram124_checked : box27919_8_gram124.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram96_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram124_run box27919_8_gram124_left_eq box27919_8_gram124_right_eq box27919_8_gram125_checked box27919_8_gram128_checked

def box27919_8_gram96 : Tree 12 := .split 3 0x985385415471 3 7 (91561698861648) box27919_8_gram97 box27919_8_gram124
theorem box27919_8_gram96_checked : box27919_8_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram78_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram96_run box27919_8_gram96_left_eq box27919_8_gram96_right_eq box27919_8_gram97_checked box27919_8_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
