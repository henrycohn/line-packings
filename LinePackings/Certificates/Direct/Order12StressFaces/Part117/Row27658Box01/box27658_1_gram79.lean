module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.Bounds

/-! # Gram checks for row 27658 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram78_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_1_gram79_run0 : Option (Grid 12) := box27658_1_gram79_run0Rows.map Grid.ofRows
private theorem box27658_1_gram79_run0_eq : (box27658_1_gram78_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_1_gram79_run0 := by decide +kernel

private theorem box27658_1_gram79_run : box27658_1_gram78_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_1_gram79_run0 :=
  box27658_1_gram79_run0_eq

private def box27658_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram79_run0 0 0 0 7 (152792736460850) false).map Grid.toRows)
private def box27658_1_gram79_left : Option (Grid 12) := box27658_1_gram79_leftRows.map Grid.ofRows
private theorem box27658_1_gram79_left_eq : splitChild? row27658Orientation.signs box27658_1_gram79_run0 0 0 0 7 (152792736460850) false = box27658_1_gram79_left := by decide +kernel

private def box27658_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram79_run0 0 0 0 7 (152792736460850) true).map Grid.toRows)
private def box27658_1_gram79_right : Option (Grid 12) := box27658_1_gram79_rightRows.map Grid.ofRows
private theorem box27658_1_gram79_right_eq : splitChild? row27658Orientation.signs box27658_1_gram79_run0 0 0 0 7 (152792736460850) true = box27658_1_gram79_right := by decide +kernel

private theorem box27658_1_gram80_run : box27658_1_gram79_left.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram79_left :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram79_left

private def box27658_1_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram79_left 0 0 1 7 (-100935529118248) false).map Grid.toRows)
private def box27658_1_gram80_left : Option (Grid 12) := box27658_1_gram80_leftRows.map Grid.ofRows
private theorem box27658_1_gram80_left_eq : splitChild? row27658Orientation.signs box27658_1_gram79_left 0 0 1 7 (-100935529118248) false = box27658_1_gram80_left := by decide +kernel

private def box27658_1_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram79_left 0 0 1 7 (-100935529118248) true).map Grid.toRows)
private def box27658_1_gram80_right : Option (Grid 12) := box27658_1_gram80_rightRows.map Grid.ofRows
private theorem box27658_1_gram80_right_eq : splitChild? row27658Orientation.signs box27658_1_gram79_left 0 0 1 7 (-100935529118248) true = box27658_1_gram80_right := by decide +kernel

private def box27658_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram80_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_1_gram81_run0 : Option (Grid 12) := box27658_1_gram81_run0Rows.map Grid.ofRows
private theorem box27658_1_gram81_run0_eq : (box27658_1_gram80_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_1_gram81_run0 := by decide +kernel

private theorem box27658_1_gram81_run : box27658_1_gram80_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_1_gram81_run0 :=
  box27658_1_gram81_run0_eq

def box27658_1_gram81 : Tree 12 := .close 1 0x7210
private theorem box27658_1_gram81_checked : box27658_1_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram80_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram81_run (by decide +kernel)

private def box27658_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram80_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071))).map Grid.toRows)
private def box27658_1_gram82_run0 : Option (Grid 12) := box27658_1_gram82_run0Rows.map Grid.ofRows
private theorem box27658_1_gram82_run0_eq : (box27658_1_gram80_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071)) = box27658_1_gram82_run0 := by decide +kernel

private theorem box27658_1_gram82_run : box27658_1_gram80_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071) = box27658_1_gram82_run0 :=
  box27658_1_gram82_run0_eq

private def box27658_1_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram82_run0 0 0 0 7 (131198240525929) false).map Grid.toRows)
private def box27658_1_gram82_left : Option (Grid 12) := box27658_1_gram82_leftRows.map Grid.ofRows
private theorem box27658_1_gram82_left_eq : splitChild? row27658Orientation.signs box27658_1_gram82_run0 0 0 0 7 (131198240525929) false = box27658_1_gram82_left := by decide +kernel

private def box27658_1_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram82_run0 0 0 0 7 (131198240525929) true).map Grid.toRows)
private def box27658_1_gram82_right : Option (Grid 12) := box27658_1_gram82_rightRows.map Grid.ofRows
private theorem box27658_1_gram82_right_eq : splitChild? row27658Orientation.signs box27658_1_gram82_run0 0 0 0 7 (131198240525929) true = box27658_1_gram82_right := by decide +kernel

private def box27658_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram82_left.bind (run row27658Orientation.signs 1 0x7653))).map Grid.toRows)
private def box27658_1_gram83_run0 : Option (Grid 12) := box27658_1_gram83_run0Rows.map Grid.ofRows
private theorem box27658_1_gram83_run0_eq : (box27658_1_gram82_left.bind (run row27658Orientation.signs 1 0x7653)) = box27658_1_gram83_run0 := by decide +kernel

private theorem box27658_1_gram83_run : box27658_1_gram82_left.bind (run row27658Orientation.signs 1 0x7653) = box27658_1_gram83_run0 :=
  box27658_1_gram83_run0_eq

private def box27658_1_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram83_run0 0 0 1 7 (-89221644864252) false).map Grid.toRows)
private def box27658_1_gram83_left : Option (Grid 12) := box27658_1_gram83_leftRows.map Grid.ofRows
private theorem box27658_1_gram83_left_eq : splitChild? row27658Orientation.signs box27658_1_gram83_run0 0 0 1 7 (-89221644864252) false = box27658_1_gram83_left := by decide +kernel

private def box27658_1_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram83_run0 0 0 1 7 (-89221644864252) true).map Grid.toRows)
private def box27658_1_gram83_right : Option (Grid 12) := box27658_1_gram83_rightRows.map Grid.ofRows
private theorem box27658_1_gram83_right_eq : splitChild? row27658Orientation.signs box27658_1_gram83_run0 0 0 1 7 (-89221644864252) true = box27658_1_gram83_right := by decide +kernel

private def box27658_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram83_left.bind (run row27658Orientation.signs 19 0x954065ba9053b5409540b0849753905353415041403143509540b08354714371827180715071))).map Grid.toRows)
private def box27658_1_gram84_run0 : Option (Grid 12) := box27658_1_gram84_run0Rows.map Grid.ofRows
private theorem box27658_1_gram84_run0_eq : (box27658_1_gram83_left.bind (run row27658Orientation.signs 19 0x954065ba9053b5409540b0849753905353415041403143509540b08354714371827180715071)) = box27658_1_gram84_run0 := by decide +kernel

private theorem box27658_1_gram84_run : box27658_1_gram83_left.bind (run row27658Orientation.signs 19 0x954065ba9053b5409540b0849753905353415041403143509540b08354714371827180715071) = box27658_1_gram84_run0 :=
  box27658_1_gram84_run0_eq

private def box27658_1_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram84_run0 0 0 0 7 (120400992558469) false).map Grid.toRows)
private def box27658_1_gram84_left : Option (Grid 12) := box27658_1_gram84_leftRows.map Grid.ofRows
private theorem box27658_1_gram84_left_eq : splitChild? row27658Orientation.signs box27658_1_gram84_run0 0 0 0 7 (120400992558469) false = box27658_1_gram84_left := by decide +kernel

private def box27658_1_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram84_run0 0 0 0 7 (120400992558469) true).map Grid.toRows)
private def box27658_1_gram84_right : Option (Grid 12) := box27658_1_gram84_rightRows.map Grid.ofRows
private theorem box27658_1_gram84_right_eq : splitChild? row27658Orientation.signs box27658_1_gram84_run0 0 0 0 7 (120400992558469) true = box27658_1_gram84_right := by decide +kernel

private def box27658_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram84_left.bind (run row27658Orientation.signs 32 0x105353a2507252baa3b9a397b287a9b6a796a296b6a5b593b763b352a95065bab6a5b2a5b593b352a052b2a6a29665baa9b6b6a5b593a0626532b3845273607376324371b290927082703270b74097407310))).map Grid.toRows)
private def box27658_1_gram85_run0 : Option (Grid 12) := box27658_1_gram85_run0Rows.map Grid.ofRows
private theorem box27658_1_gram85_run0_eq : (box27658_1_gram84_left.bind (run row27658Orientation.signs 32 0x105353a2507252baa3b9a397b287a9b6a796a296b6a5b593b763b352a95065bab6a5b2a5b593b352a052b2a6a29665baa9b6b6a5b593a0626532b3845273607376324371b290927082703270b74097407310)) = box27658_1_gram85_run0 := by decide +kernel

private def box27658_1_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram85_run0.bind (run row27658Orientation.signs 9 0x105353a2507252baa3b9a397b287a9b6a796))).map Grid.toRows)
private def box27658_1_gram85_run32 : Option (Grid 12) := box27658_1_gram85_run32Rows.map Grid.ofRows
private theorem box27658_1_gram85_run32_eq : (box27658_1_gram85_run0.bind (run row27658Orientation.signs 9 0x105353a2507252baa3b9a397b287a9b6a796)) = box27658_1_gram85_run32 := by decide +kernel

private theorem box27658_1_gram85_run : box27658_1_gram84_left.bind (run row27658Orientation.signs 41 0x105353a2507252baa3b9a397b287a9b6a796a296b6a5b593b763b352a95065bab6a5b2a5b593b352a052b2a6a29665baa9b6b6a5b593a0626532b3845273607376324371b290927082703270b74097407310) = box27658_1_gram85_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x105353a2507252baa3b9a397b287a9b6a796a296b6a5b593b763b352a95065bab6a5b2a5b593b352a052b2a6a29665baa9b6b6a5b593a0626532b3845273607376324371b290927082703270b74097407310 box27658_1_gram85_run0_eq (box27658_1_gram85_run32_eq)

def box27658_1_gram85 : Tree 12 := .close 41 0x105353a2507252baa3b9a397b287a9b6a796a296b6a5b593b763b352a95065bab6a5b2a5b593b352a052b2a6a29665baa9b6b6a5b593a0626532b3845273607376324371b290927082703270b74097407310
private theorem box27658_1_gram85_checked : box27658_1_gram85.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram84_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram85_run (by decide +kernel)

private def box27658_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram84_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_1_gram86_run0 : Option (Grid 12) := box27658_1_gram86_run0Rows.map Grid.ofRows
private theorem box27658_1_gram86_run0_eq : (box27658_1_gram84_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_1_gram86_run0 := by decide +kernel

private theorem box27658_1_gram86_run : box27658_1_gram84_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_1_gram86_run0 :=
  box27658_1_gram86_run0_eq

def box27658_1_gram86 : Tree 12 := .close 1 0x7210
private theorem box27658_1_gram86_checked : box27658_1_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram84_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram86_run (by decide +kernel)

def box27658_1_gram84 : Tree 12 := .split 19 0x954065ba9053b5409540b0849753905353415041403143509540b08354714371827180715071 0 7 (120400992558469) box27658_1_gram85 box27658_1_gram86
private theorem box27658_1_gram84_checked : box27658_1_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram83_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram84_run box27658_1_gram84_left_eq box27658_1_gram84_right_eq box27658_1_gram85_checked box27658_1_gram86_checked

private def box27658_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram83_right.bind (run row27658Orientation.signs 3 0x975395405471))).map Grid.toRows)
private def box27658_1_gram87_run0 : Option (Grid 12) := box27658_1_gram87_run0Rows.map Grid.ofRows
private theorem box27658_1_gram87_run0_eq : (box27658_1_gram83_right.bind (run row27658Orientation.signs 3 0x975395405471)) = box27658_1_gram87_run0 := by decide +kernel

private theorem box27658_1_gram87_run : box27658_1_gram83_right.bind (run row27658Orientation.signs 3 0x975395405471) = box27658_1_gram87_run0 :=
  box27658_1_gram87_run0_eq

private def box27658_1_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram87_run0 0 0 0 7 (120400992558469) false).map Grid.toRows)
private def box27658_1_gram87_left : Option (Grid 12) := box27658_1_gram87_leftRows.map Grid.ofRows
private theorem box27658_1_gram87_left_eq : splitChild? row27658Orientation.signs box27658_1_gram87_run0 0 0 0 7 (120400992558469) false = box27658_1_gram87_left := by decide +kernel

private def box27658_1_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram87_run0 0 0 0 7 (120400992558469) true).map Grid.toRows)
private def box27658_1_gram87_right : Option (Grid 12) := box27658_1_gram87_rightRows.map Grid.ofRows
private theorem box27658_1_gram87_right_eq : splitChild? row27658Orientation.signs box27658_1_gram87_run0 0 0 0 7 (120400992558469) true = box27658_1_gram87_right := by decide +kernel

private theorem box27658_1_gram88_run : box27658_1_gram87_left.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram87_left :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram87_left

private def box27658_1_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram87_left 0 0 1 7 (-83364702737254) false).map Grid.toRows)
private def box27658_1_gram88_left : Option (Grid 12) := box27658_1_gram88_leftRows.map Grid.ofRows
private theorem box27658_1_gram88_left_eq : splitChild? row27658Orientation.signs box27658_1_gram87_left 0 0 1 7 (-83364702737254) false = box27658_1_gram88_left := by decide +kernel

private def box27658_1_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram87_left 0 0 1 7 (-83364702737254) true).map Grid.toRows)
private def box27658_1_gram88_right : Option (Grid 12) := box27658_1_gram88_rightRows.map Grid.ofRows
private theorem box27658_1_gram88_right_eq : splitChild? row27658Orientation.signs box27658_1_gram87_left 0 0 1 7 (-83364702737254) true = box27658_1_gram88_right := by decide +kernel

private def box27658_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram88_left.bind (run row27658Orientation.signs 21 0xb184b19365ba9174b593974095409053534140319540b384b08386727632847154714371507132707310))).map Grid.toRows)
private def box27658_1_gram89_run0 : Option (Grid 12) := box27658_1_gram89_run0Rows.map Grid.ofRows
private theorem box27658_1_gram89_run0_eq : (box27658_1_gram88_left.bind (run row27658Orientation.signs 21 0xb184b19365ba9174b593974095409053534140319540b384b08386727632847154714371507132707310)) = box27658_1_gram89_run0 := by decide +kernel

private theorem box27658_1_gram89_run : box27658_1_gram88_left.bind (run row27658Orientation.signs 21 0xb184b19365ba9174b593974095409053534140319540b384b08386727632847154714371507132707310) = box27658_1_gram89_run0 :=
  box27658_1_gram89_run0_eq

private def box27658_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram89_run0 0 0 0 7 (115002368574739) false).map Grid.toRows)
private def box27658_1_gram89_left : Option (Grid 12) := box27658_1_gram89_leftRows.map Grid.ofRows
private theorem box27658_1_gram89_left_eq : splitChild? row27658Orientation.signs box27658_1_gram89_run0 0 0 0 7 (115002368574739) false = box27658_1_gram89_left := by decide +kernel

private def box27658_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram89_run0 0 0 0 7 (115002368574739) true).map Grid.toRows)
private def box27658_1_gram89_right : Option (Grid 12) := box27658_1_gram89_rightRows.map Grid.ofRows
private theorem box27658_1_gram89_right_eq : splitChild? row27658Orientation.signs box27658_1_gram89_run0 0 0 0 7 (115002368574739) true = box27658_1_gram89_right := by decide +kernel

private def box27658_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram89_left.bind (run row27658Orientation.signs 22 0x21b8b296b176b6a592536532b6718271527153412170b740b5402130b0846173807376324371407132707310))).map Grid.toRows)
private def box27658_1_gram90_run0 : Option (Grid 12) := box27658_1_gram90_run0Rows.map Grid.ofRows
private theorem box27658_1_gram90_run0_eq : (box27658_1_gram89_left.bind (run row27658Orientation.signs 22 0x21b8b296b176b6a592536532b6718271527153412170b740b5402130b0846173807376324371407132707310)) = box27658_1_gram90_run0 := by decide +kernel

private theorem box27658_1_gram90_run : box27658_1_gram89_left.bind (run row27658Orientation.signs 22 0x21b8b296b176b6a592536532b6718271527153412170b740b5402130b0846173807376324371407132707310) = box27658_1_gram90_run0 :=
  box27658_1_gram90_run0_eq

def box27658_1_gram90 : Tree 12 := .close 22 0x21b8b296b176b6a592536532b6718271527153412170b740b5402130b0846173807376324371407132707310
private theorem box27658_1_gram90_checked : box27658_1_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram89_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram90_run (by decide +kernel)

private def box27658_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram89_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586b4b684b683b6718671b761645165ba86b961b9b6a5b695b59365326132b7909870984097409540b384b0845273617390537632437180715071327021707310))).map Grid.toRows)
private def box27658_1_gram91_run0 : Option (Grid 12) := box27658_1_gram91_run0Rows.map Grid.ofRows
private theorem box27658_1_gram91_run0_eq : (box27658_1_gram89_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586b4b684b683b6718671b761645165ba86b961b9b6a5b695b59365326132b7909870984097409540b384b0845273617390537632437180715071327021707310)) = box27658_1_gram91_run0 := by decide +kernel

private def box27658_1_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram91_run0.bind (run row27658Orientation.signs 3 0xb186b176b6a5))).map Grid.toRows)
private def box27658_1_gram91_run32 : Option (Grid 12) := box27658_1_gram91_run32Rows.map Grid.ofRows
private theorem box27658_1_gram91_run32_eq : (box27658_1_gram91_run0.bind (run row27658Orientation.signs 3 0xb186b176b6a5)) = box27658_1_gram91_run32 := by decide +kernel

private theorem box27658_1_gram91_run : box27658_1_gram89_right.bind (run row27658Orientation.signs 35 0xb186b176b6a586b4b684b683b6718671b761645165ba86b961b9b6a5b695b59365326132b7909870984097409540b384b0845273617390537632437180715071327021707310) = box27658_1_gram91_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0xb186b176b6a586b4b684b683b6718671b761645165ba86b961b9b6a5b695b59365326132b7909870984097409540b384b0845273617390537632437180715071327021707310 box27658_1_gram91_run0_eq (box27658_1_gram91_run32_eq)

def box27658_1_gram91 : Tree 12 := .close 35 0xb186b176b6a586b4b684b683b6718671b761645165ba86b961b9b6a5b695b59365326132b7909870984097409540b384b0845273617390537632437180715071327021707310
private theorem box27658_1_gram91_checked : box27658_1_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram89_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram91_run (by decide +kernel)

def box27658_1_gram89 : Tree 12 := .split 21 0xb184b19365ba9174b593974095409053534140319540b384b08386727632847154714371507132707310 0 7 (115002368574739) box27658_1_gram90 box27658_1_gram91
private theorem box27658_1_gram89_checked : box27658_1_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram88_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram89_run box27658_1_gram89_left_eq box27658_1_gram89_right_eq box27658_1_gram90_checked box27658_1_gram91_checked

private def box27658_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram88_right.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b59365ba86b9b376b6a5b67165bab781b67186716197b184b1939740917490536132984097409540619791749053b7409740b5409540b08450749053653240715341403195402130b384b083807386727632847154714371507132707310))).map Grid.toRows)
private def box27658_1_gram92_run0 : Option (Grid 12) := box27658_1_gram92_run0Rows.map Grid.ofRows
private theorem box27658_1_gram92_run0_eq : (box27658_1_gram88_right.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b59365ba86b9b376b6a5b67165bab781b67186716197b184b1939740917490536132984097409540619791749053b7409740b5409540b08450749053653240715341403195402130b384b083807386727632847154714371507132707310)) = box27658_1_gram92_run0 := by decide +kernel

private def box27658_1_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram92_run0.bind (run row27658Orientation.signs 19 0xb186b176b6a56175b59365ba86b9b376b6a5b67165bab781b67186716197b184b19397409174))).map Grid.toRows)
private def box27658_1_gram92_run32 : Option (Grid 12) := box27658_1_gram92_run32Rows.map Grid.ofRows
private theorem box27658_1_gram92_run32_eq : (box27658_1_gram92_run0.bind (run row27658Orientation.signs 19 0xb186b176b6a56175b59365ba86b9b376b6a5b67165bab781b67186716197b184b19397409174)) = box27658_1_gram92_run32 := by decide +kernel

private theorem box27658_1_gram92_run : box27658_1_gram88_right.bind (run row27658Orientation.signs 51 0xb186b176b6a56175b59365ba86b9b376b6a5b67165bab781b67186716197b184b1939740917490536132984097409540619791749053b7409740b5409540b08450749053653240715341403195402130b384b083807386727632847154714371507132707310) = box27658_1_gram92_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0xb186b176b6a56175b59365ba86b9b376b6a5b67165bab781b67186716197b184b1939740917490536132984097409540619791749053b7409740b5409540b08450749053653240715341403195402130b384b083807386727632847154714371507132707310 box27658_1_gram92_run0_eq (box27658_1_gram92_run32_eq)

def box27658_1_gram92 : Tree 12 := .close 51 0xb186b176b6a56175b59365ba86b9b376b6a5b67165bab781b67186716197b184b1939740917490536132984097409540619791749053b7409740b5409540b08450749053653240715341403195402130b384b083807386727632847154714371507132707310
private theorem box27658_1_gram92_checked : box27658_1_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram88_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram92_run (by decide +kernel)

def box27658_1_gram88 : Tree 12 := .split 0 0x0 1 7 (-83364702737254) box27658_1_gram89 box27658_1_gram92
private theorem box27658_1_gram88_checked : box27658_1_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram87_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram88_run box27658_1_gram88_left_eq box27658_1_gram88_right_eq box27658_1_gram89_checked box27658_1_gram92_checked

private def box27658_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram87_right.bind (run row27658Orientation.signs 19 0xb193954091409174425097409053534140319540b384b0838672763243718071507132707310))).map Grid.toRows)
private def box27658_1_gram93_run0 : Option (Grid 12) := box27658_1_gram93_run0Rows.map Grid.ofRows
private theorem box27658_1_gram93_run0_eq : (box27658_1_gram87_right.bind (run row27658Orientation.signs 19 0xb193954091409174425097409053534140319540b384b0838672763243718071507132707310)) = box27658_1_gram93_run0 := by decide +kernel

private theorem box27658_1_gram93_run : box27658_1_gram87_right.bind (run row27658Orientation.signs 19 0xb193954091409174425097409053534140319540b384b0838672763243718071507132707310) = box27658_1_gram93_run0 :=
  box27658_1_gram93_run0_eq

private def box27658_1_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram93_run0 0 0 1 7 (-83364702737254) false).map Grid.toRows)
private def box27658_1_gram93_left : Option (Grid 12) := box27658_1_gram93_leftRows.map Grid.ofRows
private theorem box27658_1_gram93_left_eq : splitChild? row27658Orientation.signs box27658_1_gram93_run0 0 0 1 7 (-83364702737254) false = box27658_1_gram93_left := by decide +kernel

private def box27658_1_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram93_run0 0 0 1 7 (-83364702737254) true).map Grid.toRows)
private def box27658_1_gram93_right : Option (Grid 12) := box27658_1_gram93_rightRows.map Grid.ofRows
private theorem box27658_1_gram93_right_eq : splitChild? row27658Orientation.signs box27658_1_gram93_run0 0 0 1 7 (-83364702737254) true = box27658_1_gram93_right := by decide +kernel

private def box27658_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram93_left.bind (run row27658Orientation.signs 20 0x635265bab6a5b695527365325341b5909540b0845273905384715471437180715071407132707310))).map Grid.toRows)
private def box27658_1_gram94_run0 : Option (Grid 12) := box27658_1_gram94_run0Rows.map Grid.ofRows
private theorem box27658_1_gram94_run0_eq : (box27658_1_gram93_left.bind (run row27658Orientation.signs 20 0x635265bab6a5b695527365325341b5909540b0845273905384715471437180715071407132707310)) = box27658_1_gram94_run0 := by decide +kernel

private theorem box27658_1_gram94_run : box27658_1_gram93_left.bind (run row27658Orientation.signs 20 0x635265bab6a5b695527365325341b5909540b0845273905384715471437180715071407132707310) = box27658_1_gram94_run0 :=
  box27658_1_gram94_run0_eq

def box27658_1_gram94 : Tree 12 := .close 20 0x635265bab6a5b695527365325341b5909540b0845273905384715471437180715071407132707310
private theorem box27658_1_gram94_checked : box27658_1_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram93_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram94_run (by decide +kernel)

private def box27658_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram93_right.bind (run row27658Orientation.signs 26 0xb590954065bab6a59053b5909840954065ba905365325031b5909540b08452739053534140319540b18485718471547143715071))).map Grid.toRows)
private def box27658_1_gram95_run0 : Option (Grid 12) := box27658_1_gram95_run0Rows.map Grid.ofRows
private theorem box27658_1_gram95_run0_eq : (box27658_1_gram93_right.bind (run row27658Orientation.signs 26 0xb590954065bab6a59053b5909840954065ba905365325031b5909540b08452739053534140319540b18485718471547143715071)) = box27658_1_gram95_run0 := by decide +kernel

private theorem box27658_1_gram95_run : box27658_1_gram93_right.bind (run row27658Orientation.signs 26 0xb590954065bab6a59053b5909840954065ba905365325031b5909540b08452739053534140319540b18485718471547143715071) = box27658_1_gram95_run0 :=
  box27658_1_gram95_run0_eq

private def box27658_1_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram95_run0 0 0 0 7 (125799616542199) false).map Grid.toRows)
private def box27658_1_gram95_left : Option (Grid 12) := box27658_1_gram95_leftRows.map Grid.ofRows
private theorem box27658_1_gram95_left_eq : splitChild? row27658Orientation.signs box27658_1_gram95_run0 0 0 0 7 (125799616542199) false = box27658_1_gram95_left := by decide +kernel

private def box27658_1_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram95_run0 0 0 0 7 (125799616542199) true).map Grid.toRows)
private def box27658_1_gram95_right : Option (Grid 12) := box27658_1_gram95_rightRows.map Grid.ofRows
private theorem box27658_1_gram95_right_eq : splitChild? row27658Orientation.signs box27658_1_gram95_run0 0 0 0 7 (125799616542199) true = box27658_1_gram95_right := by decide +kernel

private def box27658_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram95_left.bind (run row27658Orientation.signs 32 0x7186617586b4b684b6718671647165ba86b961b964b8b587b187b6a5b593b76365326132b671867165ba86b961b9b6a5b695b3849174217452736173b763763265324371b790987042703270217097407310))).map Grid.toRows)
private def box27658_1_gram96_run0 : Option (Grid 12) := box27658_1_gram96_run0Rows.map Grid.ofRows
private theorem box27658_1_gram96_run0_eq : (box27658_1_gram95_left.bind (run row27658Orientation.signs 32 0x7186617586b4b684b6718671647165ba86b961b964b8b587b187b6a5b593b76365326132b671867165ba86b961b9b6a5b695b3849174217452736173b763763265324371b790987042703270217097407310)) = box27658_1_gram96_run0 := by decide +kernel

private def box27658_1_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram96_run0.bind (run row27658Orientation.signs 9 0x7186617586b4b684b6718671647165ba86b9))).map Grid.toRows)
private def box27658_1_gram96_run32 : Option (Grid 12) := box27658_1_gram96_run32Rows.map Grid.ofRows
private theorem box27658_1_gram96_run32_eq : (box27658_1_gram96_run0.bind (run row27658Orientation.signs 9 0x7186617586b4b684b6718671647165ba86b9)) = box27658_1_gram96_run32 := by decide +kernel

private theorem box27658_1_gram96_run : box27658_1_gram95_left.bind (run row27658Orientation.signs 41 0x7186617586b4b684b6718671647165ba86b961b964b8b587b187b6a5b593b76365326132b671867165ba86b961b9b6a5b695b3849174217452736173b763763265324371b790987042703270217097407310) = box27658_1_gram96_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x7186617586b4b684b6718671647165ba86b961b964b8b587b187b6a5b593b76365326132b671867165ba86b961b9b6a5b695b3849174217452736173b763763265324371b790987042703270217097407310 box27658_1_gram96_run0_eq (box27658_1_gram96_run32_eq)

def box27658_1_gram96 : Tree 12 := .close 41 0x7186617586b4b684b6718671647165ba86b961b964b8b587b187b6a5b593b76365326132b671867165ba86b961b9b6a5b695b3849174217452736173b763763265324371b790987042703270217097407310
private theorem box27658_1_gram96_checked : box27658_1_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram95_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram96_run (by decide +kernel)

private def box27658_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram95_right.bind (run row27658Orientation.signs 8 0x65bab67365737632b7813270b7407310))).map Grid.toRows)
private def box27658_1_gram97_run0 : Option (Grid 12) := box27658_1_gram97_run0Rows.map Grid.ofRows
private theorem box27658_1_gram97_run0_eq : (box27658_1_gram95_right.bind (run row27658Orientation.signs 8 0x65bab67365737632b7813270b7407310)) = box27658_1_gram97_run0 := by decide +kernel

private theorem box27658_1_gram97_run : box27658_1_gram95_right.bind (run row27658Orientation.signs 8 0x65bab67365737632b7813270b7407310) = box27658_1_gram97_run0 :=
  box27658_1_gram97_run0_eq

def box27658_1_gram97 : Tree 12 := .close 8 0x65bab67365737632b7813270b7407310
private theorem box27658_1_gram97_checked : box27658_1_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram95_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram97_run (by decide +kernel)

def box27658_1_gram95 : Tree 12 := .split 26 0xb590954065bab6a59053b5909840954065ba905365325031b5909540b08452739053534140319540b18485718471547143715071 0 7 (125799616542199) box27658_1_gram96 box27658_1_gram97
private theorem box27658_1_gram95_checked : box27658_1_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram93_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram95_run box27658_1_gram95_left_eq box27658_1_gram95_right_eq box27658_1_gram96_checked box27658_1_gram97_checked

def box27658_1_gram93 : Tree 12 := .split 19 0xb193954091409174425097409053534140319540b384b0838672763243718071507132707310 1 7 (-83364702737254) box27658_1_gram94 box27658_1_gram95
private theorem box27658_1_gram93_checked : box27658_1_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram87_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram93_run box27658_1_gram93_left_eq box27658_1_gram93_right_eq box27658_1_gram94_checked box27658_1_gram95_checked

def box27658_1_gram87 : Tree 12 := .split 3 0x975395405471 0 7 (120400992558469) box27658_1_gram88 box27658_1_gram93
private theorem box27658_1_gram87_checked : box27658_1_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram83_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram87_run box27658_1_gram87_left_eq box27658_1_gram87_right_eq box27658_1_gram88_checked box27658_1_gram93_checked

def box27658_1_gram83 : Tree 12 := .split 1 0x7653 1 7 (-89221644864252) box27658_1_gram84 box27658_1_gram87
private theorem box27658_1_gram83_checked : box27658_1_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram82_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram83_run box27658_1_gram83_left_eq box27658_1_gram83_right_eq box27658_1_gram84_checked box27658_1_gram87_checked

private def box27658_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram82_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_1_gram98_run0 : Option (Grid 12) := box27658_1_gram98_run0Rows.map Grid.ofRows
private theorem box27658_1_gram98_run0_eq : (box27658_1_gram82_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_1_gram98_run0 := by decide +kernel

private theorem box27658_1_gram98_run : box27658_1_gram82_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_1_gram98_run0 :=
  box27658_1_gram98_run0_eq

def box27658_1_gram98 : Tree 12 := .close 1 0x7210
private theorem box27658_1_gram98_checked : box27658_1_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram82_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram98_run (by decide +kernel)

def box27658_1_gram82 : Tree 12 := .split 5 0xb3848541435054715071 0 7 (131198240525929) box27658_1_gram83 box27658_1_gram98
private theorem box27658_1_gram82_checked : box27658_1_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram80_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram82_run box27658_1_gram82_left_eq box27658_1_gram82_right_eq box27658_1_gram83_checked box27658_1_gram98_checked

def box27658_1_gram80 : Tree 12 := .split 0 0x0 1 7 (-100935529118248) box27658_1_gram81 box27658_1_gram82
private theorem box27658_1_gram80_checked : box27658_1_gram80.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram79_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram80_run box27658_1_gram80_left_eq box27658_1_gram80_right_eq box27658_1_gram81_checked box27658_1_gram82_checked

private def box27658_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram79_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_1_gram99_run0 : Option (Grid 12) := box27658_1_gram99_run0Rows.map Grid.ofRows
private theorem box27658_1_gram99_run0_eq : (box27658_1_gram79_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_1_gram99_run0 := by decide +kernel

private theorem box27658_1_gram99_run : box27658_1_gram79_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_1_gram99_run0 :=
  box27658_1_gram99_run0_eq

def box27658_1_gram99 : Tree 12 := .close 1 0x7210
private theorem box27658_1_gram99_checked : box27658_1_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram79_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram99_run (by decide +kernel)

def box27658_1_gram79 : Tree 12 := .split 1 0x8071 0 7 (152792736460850) box27658_1_gram80 box27658_1_gram99
theorem box27658_1_gram79_checked : box27658_1_gram79.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram78_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram79_run box27658_1_gram79_left_eq box27658_1_gram79_right_eq box27658_1_gram80_checked box27658_1_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
