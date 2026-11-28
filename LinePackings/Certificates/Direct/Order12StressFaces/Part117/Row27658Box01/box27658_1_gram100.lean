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
private def box27658_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram78_right.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27658_1_gram100_run0 : Option (Grid 12) := box27658_1_gram100_run0Rows.map Grid.ofRows
private theorem box27658_1_gram100_run0_eq : (box27658_1_gram78_right.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_1_gram100_run0 := by decide +kernel

private theorem box27658_1_gram100_run : box27658_1_gram78_right.bind (run row27658Orientation.signs 2 0x85415471) = box27658_1_gram100_run0 :=
  box27658_1_gram100_run0_eq

private def box27658_1_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram100_run0 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27658_1_gram100_left : Option (Grid 12) := box27658_1_gram100_leftRows.map Grid.ofRows
private theorem box27658_1_gram100_left_eq : splitChild? row27658Orientation.signs box27658_1_gram100_run0 0 0 0 7 (157065249771694) false = box27658_1_gram100_left := by decide +kernel

private def box27658_1_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram100_run0 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27658_1_gram100_right : Option (Grid 12) := box27658_1_gram100_rightRows.map Grid.ofRows
private theorem box27658_1_gram100_right_eq : splitChild? row27658Orientation.signs box27658_1_gram100_run0 0 0 0 7 (157065249771694) true = box27658_1_gram100_right := by decide +kernel

private theorem box27658_1_gram101_run : box27658_1_gram100_left.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram100_left :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram100_left

private def box27658_1_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram100_left 0 0 1 7 (-46526256857450) false).map Grid.toRows)
private def box27658_1_gram101_left : Option (Grid 12) := box27658_1_gram101_leftRows.map Grid.ofRows
private theorem box27658_1_gram101_left_eq : splitChild? row27658Orientation.signs box27658_1_gram100_left 0 0 1 7 (-46526256857450) false = box27658_1_gram101_left := by decide +kernel

private def box27658_1_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram100_left 0 0 1 7 (-46526256857450) true).map Grid.toRows)
private def box27658_1_gram101_right : Option (Grid 12) := box27658_1_gram101_rightRows.map Grid.ofRows
private theorem box27658_1_gram101_right_eq : splitChild? row27658Orientation.signs box27658_1_gram100_left 0 0 1 7 (-46526256857450) true = box27658_1_gram101_right := by decide +kernel

private theorem box27658_1_gram102_run : box27658_1_gram101_left.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram101_left :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram101_left

private def box27658_1_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram101_left 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27658_1_gram102_left : Option (Grid 12) := box27658_1_gram102_leftRows.map Grid.ofRows
private theorem box27658_1_gram102_left_eq : splitChild? row27658Orientation.signs box27658_1_gram101_left 0 0 0 7 (133334497181351) false = box27658_1_gram102_left := by decide +kernel

private def box27658_1_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram101_left 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27658_1_gram102_right : Option (Grid 12) := box27658_1_gram102_rightRows.map Grid.ofRows
private theorem box27658_1_gram102_right_eq : splitChild? row27658Orientation.signs box27658_1_gram101_left 0 0 0 7 (133334497181351) true = box27658_1_gram102_right := by decide +kernel

private theorem box27658_1_gram103_run : box27658_1_gram102_left.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram102_left :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram102_left

private def box27658_1_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram102_left 0 0 1 7 (-62017008733853) false).map Grid.toRows)
private def box27658_1_gram103_left : Option (Grid 12) := box27658_1_gram103_leftRows.map Grid.ofRows
private theorem box27658_1_gram103_left_eq : splitChild? row27658Orientation.signs box27658_1_gram102_left 0 0 1 7 (-62017008733853) false = box27658_1_gram103_left := by decide +kernel

private def box27658_1_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram102_left 0 0 1 7 (-62017008733853) true).map Grid.toRows)
private def box27658_1_gram103_right : Option (Grid 12) := box27658_1_gram103_rightRows.map Grid.ofRows
private theorem box27658_1_gram103_right_eq : splitChild? row27658Orientation.signs box27658_1_gram102_left 0 0 1 7 (-62017008733853) true = box27658_1_gram103_right := by decide +kernel

private theorem box27658_1_gram104_run : box27658_1_gram103_left.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram103_left :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram103_left

private def box27658_1_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram103_left 0 0 0 7 (121469120886180) false).map Grid.toRows)
private def box27658_1_gram104_left : Option (Grid 12) := box27658_1_gram104_leftRows.map Grid.ofRows
private theorem box27658_1_gram104_left_eq : splitChild? row27658Orientation.signs box27658_1_gram103_left 0 0 0 7 (121469120886180) false = box27658_1_gram104_left := by decide +kernel

private def box27658_1_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram103_left 0 0 0 7 (121469120886180) true).map Grid.toRows)
private def box27658_1_gram104_right : Option (Grid 12) := box27658_1_gram104_rightRows.map Grid.ofRows
private theorem box27658_1_gram104_right_eq : splitChild? row27658Orientation.signs box27658_1_gram103_left 0 0 0 7 (121469120886180) true = box27658_1_gram104_right := by decide +kernel

private def box27658_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram104_left.bind (run row27658Orientation.signs 8 0x2130b083807376536532973132707310))).map Grid.toRows)
private def box27658_1_gram105_run0 : Option (Grid 12) := box27658_1_gram105_run0Rows.map Grid.ofRows
private theorem box27658_1_gram105_run0_eq : (box27658_1_gram104_left.bind (run row27658Orientation.signs 8 0x2130b083807376536532973132707310)) = box27658_1_gram105_run0 := by decide +kernel

private theorem box27658_1_gram105_run : box27658_1_gram104_left.bind (run row27658Orientation.signs 8 0x2130b083807376536532973132707310) = box27658_1_gram105_run0 :=
  box27658_1_gram105_run0_eq

private def box27658_1_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram105_run0 0 0 1 7 (-69762384672055) false).map Grid.toRows)
private def box27658_1_gram105_left : Option (Grid 12) := box27658_1_gram105_leftRows.map Grid.ofRows
private theorem box27658_1_gram105_left_eq : splitChild? row27658Orientation.signs box27658_1_gram105_run0 0 0 1 7 (-69762384672055) false = box27658_1_gram105_left := by decide +kernel

private def box27658_1_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram105_run0 0 0 1 7 (-69762384672055) true).map Grid.toRows)
private def box27658_1_gram105_right : Option (Grid 12) := box27658_1_gram105_rightRows.map Grid.ofRows
private theorem box27658_1_gram105_right_eq : splitChild? row27658Orientation.signs box27658_1_gram105_run0 0 0 1 7 (-69762384672055) true = box27658_1_gram105_right := by decide +kernel

private def box27658_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram105_left.bind (run row27658Orientation.signs 17 0x954065bab673b3844350b740b540b084807361527632547180715071407132707310))).map Grid.toRows)
private def box27658_1_gram106_run0 : Option (Grid 12) := box27658_1_gram106_run0Rows.map Grid.ofRows
private theorem box27658_1_gram106_run0_eq : (box27658_1_gram105_left.bind (run row27658Orientation.signs 17 0x954065bab673b3844350b740b540b084807361527632547180715071407132707310)) = box27658_1_gram106_run0 := by decide +kernel

private theorem box27658_1_gram106_run : box27658_1_gram105_left.bind (run row27658Orientation.signs 17 0x954065bab673b3844350b740b540b084807361527632547180715071407132707310) = box27658_1_gram106_run0 :=
  box27658_1_gram106_run0_eq

private def box27658_1_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram106_run0 0 0 0 7 (115536432738594) false).map Grid.toRows)
private def box27658_1_gram106_left : Option (Grid 12) := box27658_1_gram106_leftRows.map Grid.ofRows
private theorem box27658_1_gram106_left_eq : splitChild? row27658Orientation.signs box27658_1_gram106_run0 0 0 0 7 (115536432738594) false = box27658_1_gram106_left := by decide +kernel

private def box27658_1_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram106_run0 0 0 0 7 (115536432738594) true).map Grid.toRows)
private def box27658_1_gram106_right : Option (Grid 12) := box27658_1_gram106_rightRows.map Grid.ofRows
private theorem box27658_1_gram106_right_eq : splitChild? row27658Orientation.signs box27658_1_gram106_run0 0 0 0 7 (115536432738594) true = box27658_1_gram106_right := by decide +kernel

private def box27658_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram106_left.bind (run row27658Orientation.signs 15 0x32b8b296b376b6a5b67392537632653282715271532132702170b7407310))).map Grid.toRows)
private def box27658_1_gram107_run0 : Option (Grid 12) := box27658_1_gram107_run0Rows.map Grid.ofRows
private theorem box27658_1_gram107_run0_eq : (box27658_1_gram106_left.bind (run row27658Orientation.signs 15 0x32b8b296b376b6a5b67392537632653282715271532132702170b7407310)) = box27658_1_gram107_run0 := by decide +kernel

private theorem box27658_1_gram107_run : box27658_1_gram106_left.bind (run row27658Orientation.signs 15 0x32b8b296b376b6a5b67392537632653282715271532132702170b7407310) = box27658_1_gram107_run0 :=
  box27658_1_gram107_run0_eq

def box27658_1_gram107 : Tree 12 := .close 15 0x32b8b296b376b6a5b67392537632653282715271532132702170b7407310
private theorem box27658_1_gram107_checked : box27658_1_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram106_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram107_run (by decide +kernel)

private def box27658_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram106_right.bind (run row27658Orientation.signs 18 0x21b8b296b176b6a5b184b67392537632653261328271527153213270b1702170b7407310))).map Grid.toRows)
private def box27658_1_gram108_run0 : Option (Grid 12) := box27658_1_gram108_run0Rows.map Grid.ofRows
private theorem box27658_1_gram108_run0_eq : (box27658_1_gram106_right.bind (run row27658Orientation.signs 18 0x21b8b296b176b6a5b184b67392537632653261328271527153213270b1702170b7407310)) = box27658_1_gram108_run0 := by decide +kernel

private theorem box27658_1_gram108_run : box27658_1_gram106_right.bind (run row27658Orientation.signs 18 0x21b8b296b176b6a5b184b67392537632653261328271527153213270b1702170b7407310) = box27658_1_gram108_run0 :=
  box27658_1_gram108_run0_eq

def box27658_1_gram108 : Tree 12 := .close 18 0x21b8b296b176b6a5b184b67392537632653261328271527153213270b1702170b7407310
private theorem box27658_1_gram108_checked : box27658_1_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram106_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram108_run (by decide +kernel)

def box27658_1_gram106 : Tree 12 := .split 17 0x954065bab673b3844350b740b540b084807361527632547180715071407132707310 0 7 (115536432738594) box27658_1_gram107 box27658_1_gram108
private theorem box27658_1_gram106_checked : box27658_1_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram105_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram106_run box27658_1_gram106_left_eq box27658_1_gram106_right_eq box27658_1_gram107_checked box27658_1_gram108_checked

private def box27658_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram105_right.bind (run row27658Orientation.signs 32 0x32b8b397b387b796b296b6a5b6217621b521974065ba6197b296b284b1849174b67392539053653281326132b28182715321b290b7409740b5409540b1406120b397b084507480736073763281325471827152714271807150714071327021707310))).map Grid.toRows)
private def box27658_1_gram109_run0 : Option (Grid 12) := box27658_1_gram109_run0Rows.map Grid.ofRows
private theorem box27658_1_gram109_run0_eq : (box27658_1_gram105_right.bind (run row27658Orientation.signs 32 0x32b8b397b387b796b296b6a5b6217621b521974065ba6197b296b284b1849174b67392539053653281326132b28182715321b290b7409740b5409540b1406120b397b084507480736073763281325471827152714271807150714071327021707310)) = box27658_1_gram109_run0 := by decide +kernel

private def box27658_1_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram109_run0.bind (run row27658Orientation.signs 17 0x32b8b397b387b796b296b6a5b6217621b521974065ba6197b296b284b1849174b673))).map Grid.toRows)
private def box27658_1_gram109_run32 : Option (Grid 12) := box27658_1_gram109_run32Rows.map Grid.ofRows
private theorem box27658_1_gram109_run32_eq : (box27658_1_gram109_run0.bind (run row27658Orientation.signs 17 0x32b8b397b387b796b296b6a5b6217621b521974065ba6197b296b284b1849174b673)) = box27658_1_gram109_run32 := by decide +kernel

private theorem box27658_1_gram109_run : box27658_1_gram105_right.bind (run row27658Orientation.signs 49 0x32b8b397b387b796b296b6a5b6217621b521974065ba6197b296b284b1849174b67392539053653281326132b28182715321b290b7409740b5409540b1406120b397b084507480736073763281325471827152714271807150714071327021707310) = box27658_1_gram109_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0x32b8b397b387b796b296b6a5b6217621b521974065ba6197b296b284b1849174b67392539053653281326132b28182715321b290b7409740b5409540b1406120b397b084507480736073763281325471827152714271807150714071327021707310 box27658_1_gram109_run0_eq (box27658_1_gram109_run32_eq)

def box27658_1_gram109 : Tree 12 := .close 49 0x32b8b397b387b796b296b6a5b6217621b521974065ba6197b296b284b1849174b67392539053653281326132b28182715321b290b7409740b5409540b1406120b397b084507480736073763281325471827152714271807150714071327021707310
private theorem box27658_1_gram109_checked : box27658_1_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram105_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram109_run (by decide +kernel)

def box27658_1_gram105 : Tree 12 := .split 8 0x2130b083807376536532973132707310 1 7 (-69762384672055) box27658_1_gram106 box27658_1_gram109
private theorem box27658_1_gram105_checked : box27658_1_gram105.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram104_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram105_run box27658_1_gram105_left_eq box27658_1_gram105_right_eq box27658_1_gram106_checked box27658_1_gram109_checked

private def box27658_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram104_right.bind (run row27658Orientation.signs 10 0xb384435095407653607265328071507132707310))).map Grid.toRows)
private def box27658_1_gram110_run0 : Option (Grid 12) := box27658_1_gram110_run0Rows.map Grid.ofRows
private theorem box27658_1_gram110_run0_eq : (box27658_1_gram104_right.bind (run row27658Orientation.signs 10 0xb384435095407653607265328071507132707310)) = box27658_1_gram110_run0 := by decide +kernel

private theorem box27658_1_gram110_run : box27658_1_gram104_right.bind (run row27658Orientation.signs 10 0xb384435095407653607265328071507132707310) = box27658_1_gram110_run0 :=
  box27658_1_gram110_run0_eq

private def box27658_1_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram110_run0 0 0 1 7 (-69762384672055) false).map Grid.toRows)
private def box27658_1_gram110_left : Option (Grid 12) := box27658_1_gram110_leftRows.map Grid.ofRows
private theorem box27658_1_gram110_left_eq : splitChild? row27658Orientation.signs box27658_1_gram110_run0 0 0 1 7 (-69762384672055) false = box27658_1_gram110_left := by decide +kernel

private def box27658_1_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram110_run0 0 0 1 7 (-69762384672055) true).map Grid.toRows)
private def box27658_1_gram110_right : Option (Grid 12) := box27658_1_gram110_rightRows.map Grid.ofRows
private theorem box27658_1_gram110_right_eq : splitChild? row27658Orientation.signs box27658_1_gram110_run0 0 0 1 7 (-69762384672055) true = box27658_1_gram110_right := by decide +kernel

private def box27658_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram110_left.bind (run row27658Orientation.signs 12 0x90539540b083975390535341403154714371807150717310))).map Grid.toRows)
private def box27658_1_gram111_run0 : Option (Grid 12) := box27658_1_gram111_run0Rows.map Grid.ofRows
private theorem box27658_1_gram111_run0_eq : (box27658_1_gram110_left.bind (run row27658Orientation.signs 12 0x90539540b083975390535341403154714371807150717310)) = box27658_1_gram111_run0 := by decide +kernel

private theorem box27658_1_gram111_run : box27658_1_gram110_left.bind (run row27658Orientation.signs 12 0x90539540b083975390535341403154714371807150717310) = box27658_1_gram111_run0 :=
  box27658_1_gram111_run0_eq

private def box27658_1_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram111_run0 0 0 0 7 (127401809033765) false).map Grid.toRows)
private def box27658_1_gram111_left : Option (Grid 12) := box27658_1_gram111_leftRows.map Grid.ofRows
private theorem box27658_1_gram111_left_eq : splitChild? row27658Orientation.signs box27658_1_gram111_run0 0 0 0 7 (127401809033765) false = box27658_1_gram111_left := by decide +kernel

private def box27658_1_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram111_run0 0 0 0 7 (127401809033765) true).map Grid.toRows)
private def box27658_1_gram111_right : Option (Grid 12) := box27658_1_gram111_rightRows.map Grid.ofRows
private theorem box27658_1_gram111_right_eq : splitChild? row27658Orientation.signs box27658_1_gram111_run0 0 0 0 7 (127401809033765) true = box27658_1_gram111_right := by decide +kernel

private def box27658_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram111_left.bind (run row27658Orientation.signs 32 0x7062765165ba61b8b176b6a561756132b781b64065ba86b96197b6a5b1849174b193b67364709840b7409740b5409140b084867390538632653286714071534140318270b38491746173217380736073867276324371327097407310))).map Grid.toRows)
private def box27658_1_gram112_run0 : Option (Grid 12) := box27658_1_gram112_run0Rows.map Grid.ofRows
private theorem box27658_1_gram112_run0_eq : (box27658_1_gram111_left.bind (run row27658Orientation.signs 32 0x7062765165ba61b8b176b6a561756132b781b64065ba86b96197b6a5b1849174b193b67364709840b7409740b5409140b084867390538632653286714071534140318270b38491746173217380736073867276324371327097407310)) = box27658_1_gram112_run0 := by decide +kernel

private def box27658_1_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram112_run0.bind (run row27658Orientation.signs 14 0x7062765165ba61b8b176b6a561756132b781b64065ba86b96197b6a5))).map Grid.toRows)
private def box27658_1_gram112_run32 : Option (Grid 12) := box27658_1_gram112_run32Rows.map Grid.ofRows
private theorem box27658_1_gram112_run32_eq : (box27658_1_gram112_run0.bind (run row27658Orientation.signs 14 0x7062765165ba61b8b176b6a561756132b781b64065ba86b96197b6a5)) = box27658_1_gram112_run32 := by decide +kernel

private theorem box27658_1_gram112_run : box27658_1_gram111_left.bind (run row27658Orientation.signs 46 0x7062765165ba61b8b176b6a561756132b781b64065ba86b96197b6a5b1849174b193b67364709840b7409740b5409140b084867390538632653286714071534140318270b38491746173217380736073867276324371327097407310) = box27658_1_gram112_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x7062765165ba61b8b176b6a561756132b781b64065ba86b96197b6a5b1849174b193b67364709840b7409740b5409140b084867390538632653286714071534140318270b38491746173217380736073867276324371327097407310 box27658_1_gram112_run0_eq (box27658_1_gram112_run32_eq)

def box27658_1_gram112 : Tree 12 := .close 46 0x7062765165ba61b8b176b6a561756132b781b64065ba86b96197b6a5b1849174b193b67364709840b7409740b5409140b084867390538632653286714071534140318270b38491746173217380736073867276324371327097407310
private theorem box27658_1_gram112_checked : box27658_1_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram111_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram112_run (by decide +kernel)

private def box27658_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram111_right.bind (run row27658Orientation.signs 29 0x65bab695b5909840954065ba9053b590b7409540b184b084b19390536532534140319540b3849174617386727632437180715071327097407310))).map Grid.toRows)
private def box27658_1_gram113_run0 : Option (Grid 12) := box27658_1_gram113_run0Rows.map Grid.ofRows
private theorem box27658_1_gram113_run0_eq : (box27658_1_gram111_right.bind (run row27658Orientation.signs 29 0x65bab695b5909840954065ba9053b590b7409540b184b084b19390536532534140319540b3849174617386727632437180715071327097407310)) = box27658_1_gram113_run0 := by decide +kernel

private theorem box27658_1_gram113_run : box27658_1_gram111_right.bind (run row27658Orientation.signs 29 0x65bab695b5909840954065ba9053b590b7409540b184b084b19390536532534140319540b3849174617386727632437180715071327097407310) = box27658_1_gram113_run0 :=
  box27658_1_gram113_run0_eq

private def box27658_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram113_run0 0 0 1 7 (-73635072641156) false).map Grid.toRows)
private def box27658_1_gram113_left : Option (Grid 12) := box27658_1_gram113_leftRows.map Grid.ofRows
private theorem box27658_1_gram113_left_eq : splitChild? row27658Orientation.signs box27658_1_gram113_run0 0 0 1 7 (-73635072641156) false = box27658_1_gram113_left := by decide +kernel

private def box27658_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram113_run0 0 0 1 7 (-73635072641156) true).map Grid.toRows)
private def box27658_1_gram113_right : Option (Grid 12) := box27658_1_gram113_rightRows.map Grid.ofRows
private theorem box27658_1_gram113_right_eq : splitChild? row27658Orientation.signs box27658_1_gram113_run0 0 0 1 7 (-73635072641156) true = box27658_1_gram113_right := by decide +kernel

private def box27658_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram113_left.bind (run row27658Orientation.signs 17 0x65bab5a6b6a5b6736532b781b590b184b08452739053763284718071507132707310))).map Grid.toRows)
private def box27658_1_gram114_run0 : Option (Grid 12) := box27658_1_gram114_run0Rows.map Grid.ofRows
private theorem box27658_1_gram114_run0_eq : (box27658_1_gram113_left.bind (run row27658Orientation.signs 17 0x65bab5a6b6a5b6736532b781b590b184b08452739053763284718071507132707310)) = box27658_1_gram114_run0 := by decide +kernel

private theorem box27658_1_gram114_run : box27658_1_gram113_left.bind (run row27658Orientation.signs 17 0x65bab5a6b6a5b6736532b781b590b184b08452739053763284718071507132707310) = box27658_1_gram114_run0 :=
  box27658_1_gram114_run0_eq

def box27658_1_gram114 : Tree 12 := .close 17 0x65bab5a6b6a5b6736532b781b590b184b08452739053763284718071507132707310
private theorem box27658_1_gram114_checked : box27658_1_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram113_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram114_run (by decide +kernel)

private def box27658_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram113_right.bind (run row27658Orientation.signs 23 0xb186b176b6a58675617565325341b590954065ba86b9b6a5b184b084b6739053b781867185718471547143715071))).map Grid.toRows)
private def box27658_1_gram115_run0 : Option (Grid 12) := box27658_1_gram115_run0Rows.map Grid.ofRows
private theorem box27658_1_gram115_run0_eq : (box27658_1_gram113_right.bind (run row27658Orientation.signs 23 0xb186b176b6a58675617565325341b590954065ba86b9b6a5b184b084b6739053b781867185718471547143715071)) = box27658_1_gram115_run0 := by decide +kernel

private theorem box27658_1_gram115_run : box27658_1_gram113_right.bind (run row27658Orientation.signs 23 0xb186b176b6a58675617565325341b590954065ba86b9b6a5b184b084b6739053b781867185718471547143715071) = box27658_1_gram115_run0 :=
  box27658_1_gram115_run0_eq

def box27658_1_gram115 : Tree 12 := .close 23 0xb186b176b6a58675617565325341b590954065ba86b9b6a5b184b084b6739053b781867185718471547143715071
private theorem box27658_1_gram115_checked : box27658_1_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram113_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram115_run (by decide +kernel)

def box27658_1_gram113 : Tree 12 := .split 29 0x65bab695b5909840954065ba9053b590b7409540b184b084b19390536532534140319540b3849174617386727632437180715071327097407310 1 7 (-73635072641156) box27658_1_gram114 box27658_1_gram115
private theorem box27658_1_gram113_checked : box27658_1_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram111_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram113_run box27658_1_gram113_left_eq box27658_1_gram113_right_eq box27658_1_gram114_checked box27658_1_gram115_checked

def box27658_1_gram111 : Tree 12 := .split 12 0x90539540b083975390535341403154714371807150717310 0 7 (127401809033765) box27658_1_gram112 box27658_1_gram113
private theorem box27658_1_gram111_checked : box27658_1_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram110_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram111_run box27658_1_gram111_left_eq box27658_1_gram111_right_eq box27658_1_gram112_checked box27658_1_gram113_checked

private def box27658_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram110_right.bind (run row27658Orientation.signs 29 0x6471619791749053613297409540b384217490534270425040715341403143509540b084b0836173807397536152763254714371507132707310))).map Grid.toRows)
private def box27658_1_gram116_run0 : Option (Grid 12) := box27658_1_gram116_run0Rows.map Grid.ofRows
private theorem box27658_1_gram116_run0_eq : (box27658_1_gram110_right.bind (run row27658Orientation.signs 29 0x6471619791749053613297409540b384217490534270425040715341403143509540b084b0836173807397536152763254714371507132707310)) = box27658_1_gram116_run0 := by decide +kernel

private theorem box27658_1_gram116_run : box27658_1_gram110_right.bind (run row27658Orientation.signs 29 0x6471619791749053613297409540b384217490534270425040715341403143509540b084b0836173807397536152763254714371507132707310) = box27658_1_gram116_run0 :=
  box27658_1_gram116_run0_eq

private def box27658_1_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram116_run0 0 0 0 7 (127401809033765) false).map Grid.toRows)
private def box27658_1_gram116_left : Option (Grid 12) := box27658_1_gram116_leftRows.map Grid.ofRows
private theorem box27658_1_gram116_left_eq : splitChild? row27658Orientation.signs box27658_1_gram116_run0 0 0 0 7 (127401809033765) false = box27658_1_gram116_left := by decide +kernel

private def box27658_1_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram116_run0 0 0 0 7 (127401809033765) true).map Grid.toRows)
private def box27658_1_gram116_right : Option (Grid 12) := box27658_1_gram116_rightRows.map Grid.ofRows
private theorem box27658_1_gram116_right_eq : splitChild? row27658Orientation.signs box27658_1_gram116_run0 0 0 0 7 (127401809033765) true = box27658_1_gram116_right := by decide +kernel

private def box27658_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram116_left.bind (run row27658Orientation.signs 31 0xb296b6a5b28492536532b281847182715321b640b5409540b1406497b08480736073b643763281324371827152714071b290927042703270217097407310))).map Grid.toRows)
private def box27658_1_gram117_run0 : Option (Grid 12) := box27658_1_gram117_run0Rows.map Grid.ofRows
private theorem box27658_1_gram117_run0_eq : (box27658_1_gram116_left.bind (run row27658Orientation.signs 31 0xb296b6a5b28492536532b281847182715321b640b5409540b1406497b08480736073b643763281324371827152714071b290927042703270217097407310)) = box27658_1_gram117_run0 := by decide +kernel

private theorem box27658_1_gram117_run : box27658_1_gram116_left.bind (run row27658Orientation.signs 31 0xb296b6a5b28492536532b281847182715321b640b5409540b1406497b08480736073b643763281324371827152714071b290927042703270217097407310) = box27658_1_gram117_run0 :=
  box27658_1_gram117_run0_eq

def box27658_1_gram117 : Tree 12 := .close 31 0xb296b6a5b28492536532b281847182715321b640b5409540b1406497b08480736073b643763281324371827152714071b290927042703270217097407310
private theorem box27658_1_gram117_checked : box27658_1_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram116_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram117_run (by decide +kernel)

private def box27658_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram116_right.bind (run row27658Orientation.signs 19 0x65ba65325341b640b5406497b084b67380736072763243718071507140713270b74097407310))).map Grid.toRows)
private def box27658_1_gram118_run0 : Option (Grid 12) := box27658_1_gram118_run0Rows.map Grid.ofRows
private theorem box27658_1_gram118_run0_eq : (box27658_1_gram116_right.bind (run row27658Orientation.signs 19 0x65ba65325341b640b5406497b084b67380736072763243718071507140713270b74097407310)) = box27658_1_gram118_run0 := by decide +kernel

private theorem box27658_1_gram118_run : box27658_1_gram116_right.bind (run row27658Orientation.signs 19 0x65ba65325341b640b5406497b084b67380736072763243718071507140713270b74097407310) = box27658_1_gram118_run0 :=
  box27658_1_gram118_run0_eq

def box27658_1_gram118 : Tree 12 := .close 19 0x65ba65325341b640b5406497b084b67380736072763243718071507140713270b74097407310
private theorem box27658_1_gram118_checked : box27658_1_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram116_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram118_run (by decide +kernel)

def box27658_1_gram116 : Tree 12 := .split 29 0x6471619791749053613297409540b384217490534270425040715341403143509540b084b0836173807397536152763254714371507132707310 0 7 (127401809033765) box27658_1_gram117 box27658_1_gram118
private theorem box27658_1_gram116_checked : box27658_1_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram110_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram116_run box27658_1_gram116_left_eq box27658_1_gram116_right_eq box27658_1_gram117_checked box27658_1_gram118_checked

def box27658_1_gram110 : Tree 12 := .split 10 0xb384435095407653607265328071507132707310 1 7 (-69762384672055) box27658_1_gram111 box27658_1_gram116
private theorem box27658_1_gram110_checked : box27658_1_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram104_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram110_run box27658_1_gram110_left_eq box27658_1_gram110_right_eq box27658_1_gram111_checked box27658_1_gram116_checked

def box27658_1_gram104 : Tree 12 := .split 0 0x0 0 7 (121469120886180) box27658_1_gram105 box27658_1_gram110
private theorem box27658_1_gram104_checked : box27658_1_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram103_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram104_run box27658_1_gram104_left_eq box27658_1_gram104_right_eq box27658_1_gram105_checked box27658_1_gram110_checked

private def box27658_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram103_right.bind (run row27658Orientation.signs 32 0x50714071b384b084217450747154b193807390536053547153414270435095407310407171549053547143718071507195409140507471545471507140715341403143507154b08380734253547143718071507132707310b3977154547197307310))).map Grid.toRows)
private def box27658_1_gram119_run0 : Option (Grid 12) := box27658_1_gram119_run0Rows.map Grid.ofRows
private theorem box27658_1_gram119_run0_eq : (box27658_1_gram103_right.bind (run row27658Orientation.signs 32 0x50714071b384b084217450747154b193807390536053547153414270435095407310407171549053547143718071507195409140507471545471507140715341403143507154b08380734253547143718071507132707310b3977154547197307310)) = box27658_1_gram119_run0 := by decide +kernel

private def box27658_1_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram119_run0.bind (run row27658Orientation.signs 17 0x50714071b384b084217450747154b193807390536053547153414270435095407310))).map Grid.toRows)
private def box27658_1_gram119_run32 : Option (Grid 12) := box27658_1_gram119_run32Rows.map Grid.ofRows
private theorem box27658_1_gram119_run32_eq : (box27658_1_gram119_run0.bind (run row27658Orientation.signs 17 0x50714071b384b084217450747154b193807390536053547153414270435095407310)) = box27658_1_gram119_run32 := by decide +kernel

private theorem box27658_1_gram119_run : box27658_1_gram103_right.bind (run row27658Orientation.signs 49 0x50714071b384b084217450747154b193807390536053547153414270435095407310407171549053547143718071507195409140507471545471507140715341403143507154b08380734253547143718071507132707310b3977154547197307310) = box27658_1_gram119_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0x50714071b384b084217450747154b193807390536053547153414270435095407310407171549053547143718071507195409140507471545471507140715341403143507154b08380734253547143718071507132707310b3977154547197307310 box27658_1_gram119_run0_eq (box27658_1_gram119_run32_eq)

private def box27658_1_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram119_run32 0 0 0 7 (121469120886180) false).map Grid.toRows)
private def box27658_1_gram119_left : Option (Grid 12) := box27658_1_gram119_leftRows.map Grid.ofRows
private theorem box27658_1_gram119_left_eq : splitChild? row27658Orientation.signs box27658_1_gram119_run32 0 0 0 7 (121469120886180) false = box27658_1_gram119_left := by decide +kernel

private def box27658_1_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram119_run32 0 0 0 7 (121469120886180) true).map Grid.toRows)
private def box27658_1_gram119_right : Option (Grid 12) := box27658_1_gram119_rightRows.map Grid.ofRows
private theorem box27658_1_gram119_right_eq : splitChild? row27658Orientation.signs box27658_1_gram119_run32 0 0 0 7 (121469120886180) true = box27658_1_gram119_right := by decide +kernel

private def box27658_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram119_left.bind (run row27658Orientation.signs 22 0xb48284718271b296b2849253b643645265328132b28143718271527142715321b29092703270217097407310))).map Grid.toRows)
private def box27658_1_gram120_run0 : Option (Grid 12) := box27658_1_gram120_run0Rows.map Grid.ofRows
private theorem box27658_1_gram120_run0_eq : (box27658_1_gram119_left.bind (run row27658Orientation.signs 22 0xb48284718271b296b2849253b643645265328132b28143718271527142715321b29092703270217097407310)) = box27658_1_gram120_run0 := by decide +kernel

private theorem box27658_1_gram120_run : box27658_1_gram119_left.bind (run row27658Orientation.signs 22 0xb48284718271b296b2849253b643645265328132b28143718271527142715321b29092703270217097407310) = box27658_1_gram120_run0 :=
  box27658_1_gram120_run0_eq

def box27658_1_gram120 : Tree 12 := .close 22 0xb48284718271b296b2849253b643645265328132b28143718271527142715321b29092703270217097407310
private theorem box27658_1_gram120_checked : box27658_1_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram119_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram120_run (by decide +kernel)

private def box27658_1_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram119_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59253b6426532813282715341b6216470b17021704350b54065ba6197b296b284b084917471546493b67361738073607392536152763265328132b781b281547143718271527142718071507140715321b29092703270b1702170b7409740b540954076207310))).map Grid.toRows)
private def box27658_1_gram121_run0 : Option (Grid 12) := box27658_1_gram121_run0Rows.map Grid.ofRows
private theorem box27658_1_gram121_run0_eq : (box27658_1_gram119_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59253b6426532813282715341b6216470b17021704350b54065ba6197b296b284b084917471546493b67361738073607392536152763265328132b781b281547143718271527142718071507140715321b29092703270b1702170b7409740b540954076207310)) = box27658_1_gram121_run0 := by decide +kernel

private def box27658_1_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram121_run0.bind (run row27658Orientation.signs 22 0x21b8b296b6a59253b6426532813282715341b6216470b17021704350b54065ba6197b296b284b08491747154))).map Grid.toRows)
private def box27658_1_gram121_run32 : Option (Grid 12) := box27658_1_gram121_run32Rows.map Grid.ofRows
private theorem box27658_1_gram121_run32_eq : (box27658_1_gram121_run0.bind (run row27658Orientation.signs 22 0x21b8b296b6a59253b6426532813282715341b6216470b17021704350b54065ba6197b296b284b08491747154)) = box27658_1_gram121_run32 := by decide +kernel

private theorem box27658_1_gram121_run : box27658_1_gram119_right.bind (run row27658Orientation.signs 54 0x21b8b296b6a59253b6426532813282715341b6216470b17021704350b54065ba6197b296b284b084917471546493b67361738073607392536152763265328132b781b281547143718271527142718071507140715321b29092703270b1702170b7409740b540954076207310) = box27658_1_gram121_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0x21b8b296b6a59253b6426532813282715341b6216470b17021704350b54065ba6197b296b284b084917471546493b67361738073607392536152763265328132b781b281547143718271527142718071507140715321b29092703270b1702170b7409740b540954076207310 box27658_1_gram121_run0_eq (box27658_1_gram121_run32_eq)

def box27658_1_gram121 : Tree 12 := .close 54 0x21b8b296b6a59253b6426532813282715341b6216470b17021704350b54065ba6197b296b284b084917471546493b67361738073607392536152763265328132b781b281547143718271527142718071507140715321b29092703270b1702170b7409740b540954076207310
private theorem box27658_1_gram121_checked : box27658_1_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram119_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram121_run (by decide +kernel)

def box27658_1_gram119 : Tree 12 := .split 49 0x50714071b384b084217450747154b193807390536053547153414270435095407310407171549053547143718071507195409140507471545471507140715341403143507154b08380734253547143718071507132707310b3977154547197307310 0 7 (121469120886180) box27658_1_gram120 box27658_1_gram121
private theorem box27658_1_gram119_checked : box27658_1_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram103_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram119_run box27658_1_gram119_left_eq box27658_1_gram119_right_eq box27658_1_gram120_checked box27658_1_gram121_checked

def box27658_1_gram103 : Tree 12 := .split 0 0x0 1 7 (-62017008733853) box27658_1_gram104 box27658_1_gram119
private theorem box27658_1_gram103_checked : box27658_1_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram102_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram103_run box27658_1_gram103_left_eq box27658_1_gram103_right_eq box27658_1_gram104_checked box27658_1_gram119_checked

private def box27658_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram102_right.bind (run row27658Orientation.signs 4 0xb384435060725071))).map Grid.toRows)
private def box27658_1_gram122_run0 : Option (Grid 12) := box27658_1_gram122_run0Rows.map Grid.ofRows
private theorem box27658_1_gram122_run0_eq : (box27658_1_gram102_right.bind (run row27658Orientation.signs 4 0xb384435060725071)) = box27658_1_gram122_run0 := by decide +kernel

private theorem box27658_1_gram122_run : box27658_1_gram102_right.bind (run row27658Orientation.signs 4 0xb384435060725071) = box27658_1_gram122_run0 :=
  box27658_1_gram122_run0_eq

private def box27658_1_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram122_run0 0 0 1 7 (-62017008733853) false).map Grid.toRows)
private def box27658_1_gram122_left : Option (Grid 12) := box27658_1_gram122_leftRows.map Grid.ofRows
private theorem box27658_1_gram122_left_eq : splitChild? row27658Orientation.signs box27658_1_gram122_run0 0 0 1 7 (-62017008733853) false = box27658_1_gram122_left := by decide +kernel

private def box27658_1_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram122_run0 0 0 1 7 (-62017008733853) true).map Grid.toRows)
private def box27658_1_gram122_right : Option (Grid 12) := box27658_1_gram122_rightRows.map Grid.ofRows
private theorem box27658_1_gram122_right_eq : splitChild? row27658Orientation.signs box27658_1_gram122_run0 0 0 1 7 (-62017008733853) true = box27658_1_gram122_right := by decide +kernel

private def box27658_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram122_left.bind (run row27658Orientation.signs 11 0x95409053403143509540b08376535471437180715071))).map Grid.toRows)
private def box27658_1_gram123_run0 : Option (Grid 12) := box27658_1_gram123_run0Rows.map Grid.ofRows
private theorem box27658_1_gram123_run0_eq : (box27658_1_gram122_left.bind (run row27658Orientation.signs 11 0x95409053403143509540b08376535471437180715071)) = box27658_1_gram123_run0 := by decide +kernel

private theorem box27658_1_gram123_run : box27658_1_gram122_left.bind (run row27658Orientation.signs 11 0x95409053403143509540b08376535471437180715071) = box27658_1_gram123_run0 :=
  box27658_1_gram123_run0_eq

private def box27658_1_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram123_run0 0 0 0 7 (145199873476522) false).map Grid.toRows)
private def box27658_1_gram123_left : Option (Grid 12) := box27658_1_gram123_leftRows.map Grid.ofRows
private theorem box27658_1_gram123_left_eq : splitChild? row27658Orientation.signs box27658_1_gram123_run0 0 0 0 7 (145199873476522) false = box27658_1_gram123_left := by decide +kernel

private def box27658_1_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram123_run0 0 0 0 7 (145199873476522) true).map Grid.toRows)
private def box27658_1_gram123_right : Option (Grid 12) := box27658_1_gram123_rightRows.map Grid.ofRows
private theorem box27658_1_gram123_right_eq : splitChild? row27658Orientation.signs box27658_1_gram123_run0 0 0 0 7 (145199873476522) true = box27658_1_gram123_right := by decide +kernel

private def box27658_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram123_left.bind (run row27658Orientation.signs 5 0x86727632827032707310))).map Grid.toRows)
private def box27658_1_gram124_run0 : Option (Grid 12) := box27658_1_gram124_run0Rows.map Grid.ofRows
private theorem box27658_1_gram124_run0_eq : (box27658_1_gram123_left.bind (run row27658Orientation.signs 5 0x86727632827032707310)) = box27658_1_gram124_run0 := by decide +kernel

private theorem box27658_1_gram124_run : box27658_1_gram123_left.bind (run row27658Orientation.signs 5 0x86727632827032707310) = box27658_1_gram124_run0 :=
  box27658_1_gram124_run0_eq

private def box27658_1_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram124_run0 0 0 1 7 (-69762384672055) false).map Grid.toRows)
private def box27658_1_gram124_left : Option (Grid 12) := box27658_1_gram124_leftRows.map Grid.ofRows
private theorem box27658_1_gram124_left_eq : splitChild? row27658Orientation.signs box27658_1_gram124_run0 0 0 1 7 (-69762384672055) false = box27658_1_gram124_left := by decide +kernel

private def box27658_1_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram124_run0 0 0 1 7 (-69762384672055) true).map Grid.toRows)
private def box27658_1_gram124_right : Option (Grid 12) := box27658_1_gram124_rightRows.map Grid.ofRows
private theorem box27658_1_gram124_right_eq : splitChild? row27658Orientation.signs box27658_1_gram124_run0 0 0 1 7 (-69762384672055) true = box27658_1_gram124_right := by decide +kernel

private def box27658_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram124_left.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a5a2655273617376326532b781b5903250b740954065bab695b184b084b193b28352739053653253414031b5908270915095409140b384b0849053547153714371827180715071327021707310))).map Grid.toRows)
private def box27658_1_gram125_run0 : Option (Grid 12) := box27658_1_gram125_run0Rows.map Grid.ofRows
private theorem box27658_1_gram125_run0_eq : (box27658_1_gram124_left.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a5a2655273617376326532b781b5903250b740954065bab695b184b084b193b28352739053653253414031b5908270915095409140b384b0849053547153714371827180715071327021707310)) = box27658_1_gram125_run0 := by decide +kernel

private def box27658_1_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram125_run0.bind (run row27658Orientation.signs 10 0x21b8b176b6a5b2a5a2655273617376326532b781))).map Grid.toRows)
private def box27658_1_gram125_run32 : Option (Grid 12) := box27658_1_gram125_run32Rows.map Grid.ofRows
private theorem box27658_1_gram125_run32_eq : (box27658_1_gram125_run0.bind (run row27658Orientation.signs 10 0x21b8b176b6a5b2a5a2655273617376326532b781)) = box27658_1_gram125_run32 := by decide +kernel

private theorem box27658_1_gram125_run : box27658_1_gram124_left.bind (run row27658Orientation.signs 42 0x21b8b176b6a5b2a5a2655273617376326532b781b5903250b740954065bab695b184b084b193b28352739053653253414031b5908270915095409140b384b0849053547153714371827180715071327021707310) = box27658_1_gram125_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0x21b8b176b6a5b2a5a2655273617376326532b781b5903250b740954065bab695b184b084b193b28352739053653253414031b5908270915095409140b384b0849053547153714371827180715071327021707310 box27658_1_gram125_run0_eq (box27658_1_gram125_run32_eq)

def box27658_1_gram125 : Tree 12 := .close 42 0x21b8b176b6a5b2a5a2655273617376326532b781b5903250b740954065bab695b184b084b193b28352739053653253414031b5908270915095409140b384b0849053547153714371827180715071327021707310
private theorem box27658_1_gram125_checked : box27658_1_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram124_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram125_run (by decide +kernel)

private def box27658_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram124_right.bind (run row27658Orientation.signs 25 0x65bab673b781b59098409540b184b19390539174b740974095409140b0849053534140319540b38490538571547143715071))).map Grid.toRows)
private def box27658_1_gram126_run0 : Option (Grid 12) := box27658_1_gram126_run0Rows.map Grid.ofRows
private theorem box27658_1_gram126_run0_eq : (box27658_1_gram124_right.bind (run row27658Orientation.signs 25 0x65bab673b781b59098409540b184b19390539174b740974095409140b0849053534140319540b38490538571547143715071)) = box27658_1_gram126_run0 := by decide +kernel

private theorem box27658_1_gram126_run : box27658_1_gram124_right.bind (run row27658Orientation.signs 25 0x65bab673b781b59098409540b184b19390539174b740974095409140b0849053534140319540b38490538571547143715071) = box27658_1_gram126_run0 :=
  box27658_1_gram126_run0_eq

private def box27658_1_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram126_run0 0 0 0 7 (139267185328936) false).map Grid.toRows)
private def box27658_1_gram126_left : Option (Grid 12) := box27658_1_gram126_leftRows.map Grid.ofRows
private theorem box27658_1_gram126_left_eq : splitChild? row27658Orientation.signs box27658_1_gram126_run0 0 0 0 7 (139267185328936) false = box27658_1_gram126_left := by decide +kernel

private def box27658_1_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram126_run0 0 0 0 7 (139267185328936) true).map Grid.toRows)
private def box27658_1_gram126_right : Option (Grid 12) := box27658_1_gram126_rightRows.map Grid.ofRows
private theorem box27658_1_gram126_right_eq : splitChild? row27658Orientation.signs box27658_1_gram126_run0 0 0 0 7 (139267185328936) true = box27658_1_gram126_right := by decide +kernel

private def box27658_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram126_left.bind (run row27658Orientation.signs 29 0x965395625362635265bab5a6b593b68386328670954086b9b376b6a592539053605365325341403165bab6737632437182718270327021707310))).map Grid.toRows)
private def box27658_1_gram127_run0 : Option (Grid 12) := box27658_1_gram127_run0Rows.map Grid.ofRows
private theorem box27658_1_gram127_run0_eq : (box27658_1_gram126_left.bind (run row27658Orientation.signs 29 0x965395625362635265bab5a6b593b68386328670954086b9b376b6a592539053605365325341403165bab6737632437182718270327021707310)) = box27658_1_gram127_run0 := by decide +kernel

private theorem box27658_1_gram127_run : box27658_1_gram126_left.bind (run row27658Orientation.signs 29 0x965395625362635265bab5a6b593b68386328670954086b9b376b6a592539053605365325341403165bab6737632437182718270327021707310) = box27658_1_gram127_run0 :=
  box27658_1_gram127_run0_eq

def box27658_1_gram127 : Tree 12 := .close 29 0x965395625362635265bab5a6b593b68386328670954086b9b376b6a592539053605365325341403165bab6737632437182718270327021707310
private theorem box27658_1_gram127_checked : box27658_1_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram126_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram127_run (by decide +kernel)

private def box27658_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram126_right.bind (run row27658Orientation.signs 19 0x867586b4b68364908670647065ba86b9b376b6a5b67390536053607276326532507132707310))).map Grid.toRows)
private def box27658_1_gram128_run0 : Option (Grid 12) := box27658_1_gram128_run0Rows.map Grid.ofRows
private theorem box27658_1_gram128_run0_eq : (box27658_1_gram126_right.bind (run row27658Orientation.signs 19 0x867586b4b68364908670647065ba86b9b376b6a5b67390536053607276326532507132707310)) = box27658_1_gram128_run0 := by decide +kernel

private theorem box27658_1_gram128_run : box27658_1_gram126_right.bind (run row27658Orientation.signs 19 0x867586b4b68364908670647065ba86b9b376b6a5b67390536053607276326532507132707310) = box27658_1_gram128_run0 :=
  box27658_1_gram128_run0_eq

def box27658_1_gram128 : Tree 12 := .close 19 0x867586b4b68364908670647065ba86b9b376b6a5b67390536053607276326532507132707310
private theorem box27658_1_gram128_checked : box27658_1_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram126_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram128_run (by decide +kernel)

def box27658_1_gram126 : Tree 12 := .split 25 0x65bab673b781b59098409540b184b19390539174b740974095409140b0849053534140319540b38490538571547143715071 0 7 (139267185328936) box27658_1_gram127 box27658_1_gram128
private theorem box27658_1_gram126_checked : box27658_1_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram124_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram126_run box27658_1_gram126_left_eq box27658_1_gram126_right_eq box27658_1_gram127_checked box27658_1_gram128_checked

def box27658_1_gram124 : Tree 12 := .split 5 0x86727632827032707310 1 7 (-69762384672055) box27658_1_gram125 box27658_1_gram126
private theorem box27658_1_gram124_checked : box27658_1_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram123_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram124_run box27658_1_gram124_left_eq box27658_1_gram124_right_eq box27658_1_gram125_checked box27658_1_gram126_checked

private def box27658_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram123_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_1_gram129_run0 : Option (Grid 12) := box27658_1_gram129_run0Rows.map Grid.ofRows
private theorem box27658_1_gram129_run0_eq : (box27658_1_gram123_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_1_gram129_run0 := by decide +kernel

private theorem box27658_1_gram129_run : box27658_1_gram123_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_1_gram129_run0 :=
  box27658_1_gram129_run0_eq

def box27658_1_gram129 : Tree 12 := .close 1 0x7210
private theorem box27658_1_gram129_checked : box27658_1_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram123_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram129_run (by decide +kernel)

def box27658_1_gram123 : Tree 12 := .split 11 0x95409053403143509540b08376535471437180715071 0 7 (145199873476522) box27658_1_gram124 box27658_1_gram129
private theorem box27658_1_gram123_checked : box27658_1_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram122_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram123_run box27658_1_gram123_left_eq box27658_1_gram123_right_eq box27658_1_gram124_checked box27658_1_gram129_checked

private def box27658_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram122_right.bind (run row27658Orientation.signs 32 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a052547143715071a296715492536053b590a9509540213065bab6959053a062a052653253414031b59043503250a265b08465bab6956532547143718071507153414031b59043503250954065bab695b084715490536053547143718071507153414031b5904350954065bab695b084715490536532547143718071507153414031b590435032509540b08471549053547143718071507153414031435095407154b08390535471437180715071715454715341403143509540a4757154547143715071))).map Grid.toRows)
private def box27658_1_gram130_run0 : Option (Grid 12) := box27658_1_gram130_run0Rows.map Grid.ofRows
private theorem box27658_1_gram130_run0_eq : (box27658_1_gram122_right.bind (run row27658Orientation.signs 32 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a052547143715071a296715492536053b590a9509540213065bab6959053a062a052653253414031b59043503250a265b08465bab6956532547143718071507153414031b59043503250954065bab695b084715490536053547143718071507153414031b5904350954065bab695b084715490536532547143718071507153414031b590435032509540b08471549053547143718071507153414031435095407154b08390535471437180715071715454715341403143509540a4757154547143715071)) = box27658_1_gram130_run0 := by decide +kernel

private def box27658_1_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram130_run0.bind (run row27658Orientation.signs 32 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a052547143715071a296715492536053b590a9509540213065bab6959053a062a052653253414031b59043503250a265b08465bab6956532547143718071507153414031b59043503250954065bab695b084715490536053547143718071507153414031b5904350954065bab695b084715490536532547143718071507153414031b590))).map Grid.toRows)
private def box27658_1_gram130_run32 : Option (Grid 12) := box27658_1_gram130_run32Rows.map Grid.ofRows
private theorem box27658_1_gram130_run32_eq : (box27658_1_gram130_run0.bind (run row27658Orientation.signs 32 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a052547143715071a296715492536053b590a9509540213065bab6959053a062a052653253414031b59043503250a265b08465bab6956532547143718071507153414031b59043503250954065bab695b084715490536053547143718071507153414031b5904350954065bab695b084715490536532547143718071507153414031b590)) = box27658_1_gram130_run32 := by decide +kernel

private def box27658_1_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram130_run32.bind (run row27658Orientation.signs 32 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a052547143715071a296715492536053b590a9509540213065bab6959053a062a052653253414031b59043503250a265b08465bab6956532547143718071507153414031))).map Grid.toRows)
private def box27658_1_gram130_run64 : Option (Grid 12) := box27658_1_gram130_run64Rows.map Grid.ofRows
private theorem box27658_1_gram130_run64_eq : (box27658_1_gram130_run32.bind (run row27658Orientation.signs 32 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a052547143715071a296715492536053b590a9509540213065bab6959053a062a052653253414031b59043503250a265b08465bab6956532547143718071507153414031)) = box27658_1_gram130_run64 := by decide +kernel

private def box27658_1_gram130_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram130_run64.bind (run row27658Orientation.signs 28 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a0525471))).map Grid.toRows)
private def box27658_1_gram130_run96 : Option (Grid 12) := box27658_1_gram130_run96Rows.map Grid.ofRows
private theorem box27658_1_gram130_run96_eq : (box27658_1_gram130_run64.bind (run row27658Orientation.signs 28 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a0525471)) = box27658_1_gram130_run96 := by decide +kernel

private theorem box27658_1_gram130_run : box27658_1_gram122_right.bind (run row27658Orientation.signs 124 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a052547143715071a296715492536053b590a9509540213065bab6959053a062a052653253414031b59043503250a265b08465bab6956532547143718071507153414031b59043503250954065bab695b084715490536053547143718071507153414031b5904350954065bab695b084715490536532547143718071507153414031b590435032509540b08471549053547143718071507153414031435095407154b08390535471437180715071715454715341403143509540a4757154547143715071) = box27658_1_gram130_run96 :=
  run_from_eq row27658Orientation.signs 32 92 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a052547143715071a296715492536053b590a9509540213065bab6959053a062a052653253414031b59043503250a265b08465bab6956532547143718071507153414031b59043503250954065bab695b084715490536053547143718071507153414031b5904350954065bab695b084715490536532547143718071507153414031b590435032509540b08471549053547143718071507153414031435095407154b08390535471437180715071715454715341403143509540a4757154547143715071 box27658_1_gram130_run0_eq (run_from_eq row27658Orientation.signs 32 60 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a052547143715071a296715492536053b590a9509540213065bab6959053a062a052653253414031b59043503250a265b08465bab6956532547143718071507153414031b59043503250954065bab695b084715490536053547143718071507153414031b5904350954065bab695b084715490536532547143718071507153414031b590 box27658_1_gram130_run32_eq (run_from_eq row27658Orientation.signs 32 28 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a052547143715071a296715492536053b590a9509540213065bab6959053a062a052653253414031b59043503250a265b08465bab6956532547143718071507153414031 box27658_1_gram130_run64_eq (box27658_1_gram130_run96_eq)))

def box27658_1_gram130 : Tree 12 := .close 124 0xa287a29682a5a785a8b4a853a7539253a352857182715341b490a390a950a450435032509540a296b0a5b08471549053a062a952a052547143715071a296715492536053b590a9509540213065bab6959053a062a052653253414031b59043503250a265b08465bab6956532547143718071507153414031b59043503250954065bab695b084715490536053547143718071507153414031b5904350954065bab695b084715490536532547143718071507153414031b590435032509540b08471549053547143718071507153414031435095407154b08390535471437180715071715454715341403143509540a4757154547143715071
private theorem box27658_1_gram130_checked : box27658_1_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram122_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram130_run (by decide +kernel)

def box27658_1_gram122 : Tree 12 := .split 4 0xb384435060725071 1 7 (-62017008733853) box27658_1_gram123 box27658_1_gram130
private theorem box27658_1_gram122_checked : box27658_1_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram102_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram122_run box27658_1_gram122_left_eq box27658_1_gram122_right_eq box27658_1_gram123_checked box27658_1_gram130_checked

def box27658_1_gram102 : Tree 12 := .split 0 0x0 0 7 (133334497181351) box27658_1_gram103 box27658_1_gram122
private theorem box27658_1_gram102_checked : box27658_1_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram101_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram102_run box27658_1_gram102_left_eq box27658_1_gram102_right_eq box27658_1_gram103_checked box27658_1_gram122_checked

private def box27658_1_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram101_right.bind (run row27658Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27658_1_gram131_run0 : Option (Grid 12) := box27658_1_gram131_run0Rows.map Grid.ofRows
private theorem box27658_1_gram131_run0_eq : (box27658_1_gram101_right.bind (run row27658Orientation.signs 1 0x7541)) = box27658_1_gram131_run0 := by decide +kernel

private theorem box27658_1_gram131_run : box27658_1_gram101_right.bind (run row27658Orientation.signs 1 0x7541) = box27658_1_gram131_run0 :=
  box27658_1_gram131_run0_eq

def box27658_1_gram131 : Tree 12 := .close 1 0x7541
private theorem box27658_1_gram131_checked : box27658_1_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram101_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram131_run (by decide +kernel)

def box27658_1_gram101 : Tree 12 := .split 0 0x0 1 7 (-46526256857450) box27658_1_gram102 box27658_1_gram131
private theorem box27658_1_gram101_checked : box27658_1_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram100_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram101_run box27658_1_gram101_left_eq box27658_1_gram101_right_eq box27658_1_gram102_checked box27658_1_gram131_checked

private def box27658_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram100_right.bind (run row27658Orientation.signs 32 0x65bab5a6b6a5b590b64065ba6497b0849053607276326532b5909750325097409540731070954075b084b0839053807150719540b39750747154547097407320))).map Grid.toRows)
private def box27658_1_gram132_run0 : Option (Grid 12) := box27658_1_gram132_run0Rows.map Grid.ofRows
private theorem box27658_1_gram132_run0_eq : (box27658_1_gram100_right.bind (run row27658Orientation.signs 32 0x65bab5a6b6a5b590b64065ba6497b0849053607276326532b5909750325097409540731070954075b084b0839053807150719540b39750747154547097407320)) = box27658_1_gram132_run0 := by decide +kernel

private theorem box27658_1_gram132_run : box27658_1_gram100_right.bind (run row27658Orientation.signs 32 0x65bab5a6b6a5b590b64065ba6497b0849053607276326532b5909750325097409540731070954075b084b0839053807150719540b39750747154547097407320) = box27658_1_gram132_run0 :=
  box27658_1_gram132_run0_eq

def box27658_1_gram132 : Tree 12 := .close 32 0x65bab5a6b6a5b590b64065ba6497b0849053607276326532b5909750325097409540731070954075b084b0839053807150719540b39750747154547097407320
private theorem box27658_1_gram132_checked : box27658_1_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram100_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram132_run (by decide +kernel)

def box27658_1_gram100 : Tree 12 := .split 2 0x85415471 0 7 (157065249771694) box27658_1_gram101 box27658_1_gram132
theorem box27658_1_gram100_checked : box27658_1_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram78_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram100_run box27658_1_gram100_left_eq box27658_1_gram100_right_eq box27658_1_gram101_checked box27658_1_gram132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
