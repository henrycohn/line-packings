module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

/-! # Gram checks for row 30493 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram0_right.bind (run row30493Orientation.signs 3 0x537298322130))).map Grid.toRows)
private def box30493_1_gram104_run0 : Option (Grid 12) := box30493_1_gram104_run0Rows.map Grid.ofRows
private theorem box30493_1_gram104_run0_eq : (box30493_1_gram0_right.bind (run row30493Orientation.signs 3 0x537298322130)) = box30493_1_gram104_run0 := by decide +kernel

private theorem box30493_1_gram104_run : box30493_1_gram0_right.bind (run row30493Orientation.signs 3 0x537298322130) = box30493_1_gram104_run0 :=
  box30493_1_gram104_run0_eq

private def box30493_1_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram104_run0 0 0 3 5 (-82113814793140) false).map Grid.toRows)
private def box30493_1_gram104_left : Option (Grid 12) := box30493_1_gram104_leftRows.map Grid.ofRows
private theorem box30493_1_gram104_left_eq : splitChild? row30493Orientation.signs box30493_1_gram104_run0 0 0 3 5 (-82113814793140) false = box30493_1_gram104_left := by decide +kernel

private def box30493_1_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram104_run0 0 0 3 5 (-82113814793140) true).map Grid.toRows)
private def box30493_1_gram104_right : Option (Grid 12) := box30493_1_gram104_rightRows.map Grid.ofRows
private theorem box30493_1_gram104_right_eq : splitChild? row30493Orientation.signs box30493_1_gram104_run0 0 0 3 5 (-82113814793140) true = box30493_1_gram104_right := by decide +kernel

private def box30493_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram104_left.bind (run row30493Orientation.signs 10 0x549664104310b372403181203120326521539532))).map Grid.toRows)
private def box30493_1_gram105_run0 : Option (Grid 12) := box30493_1_gram105_run0Rows.map Grid.ofRows
private theorem box30493_1_gram105_run0_eq : (box30493_1_gram104_left.bind (run row30493Orientation.signs 10 0x549664104310b372403181203120326521539532)) = box30493_1_gram105_run0 := by decide +kernel

private theorem box30493_1_gram105_run : box30493_1_gram104_left.bind (run row30493Orientation.signs 10 0x549664104310b372403181203120326521539532) = box30493_1_gram105_run0 :=
  box30493_1_gram105_run0_eq

private def box30493_1_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram105_run0 0 0 3 5 (-110631254779112) false).map Grid.toRows)
private def box30493_1_gram105_left : Option (Grid 12) := box30493_1_gram105_leftRows.map Grid.ofRows
private theorem box30493_1_gram105_left_eq : splitChild? row30493Orientation.signs box30493_1_gram105_run0 0 0 3 5 (-110631254779112) false = box30493_1_gram105_left := by decide +kernel

private def box30493_1_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram105_run0 0 0 3 5 (-110631254779112) true).map Grid.toRows)
private def box30493_1_gram105_right : Option (Grid 12) := box30493_1_gram105_rightRows.map Grid.ofRows
private theorem box30493_1_gram105_right_eq : splitChild? row30493Orientation.signs box30493_1_gram105_run0 0 0 3 5 (-110631254779112) true = box30493_1_gram105_right := by decide +kernel

private def box30493_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram105_left.bind (run row30493Orientation.signs 1 0x3251))).map Grid.toRows)
private def box30493_1_gram106_run0 : Option (Grid 12) := box30493_1_gram106_run0Rows.map Grid.ofRows
private theorem box30493_1_gram106_run0_eq : (box30493_1_gram105_left.bind (run row30493Orientation.signs 1 0x3251)) = box30493_1_gram106_run0 := by decide +kernel

private theorem box30493_1_gram106_run : box30493_1_gram105_left.bind (run row30493Orientation.signs 1 0x3251) = box30493_1_gram106_run0 :=
  box30493_1_gram106_run0_eq

def box30493_1_gram106 : Tree 12 := .close 1 0x3251
private theorem box30493_1_gram106_checked : box30493_1_gram106.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram105_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram106_run (by decide +kernel)

private def box30493_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram105_right.bind (run row30493Orientation.signs 10 0x7562957176317120879263527032503232657153))).map Grid.toRows)
private def box30493_1_gram107_run0 : Option (Grid 12) := box30493_1_gram107_run0Rows.map Grid.ofRows
private theorem box30493_1_gram107_run0_eq : (box30493_1_gram105_right.bind (run row30493Orientation.signs 10 0x7562957176317120879263527032503232657153)) = box30493_1_gram107_run0 := by decide +kernel

private theorem box30493_1_gram107_run : box30493_1_gram105_right.bind (run row30493Orientation.signs 10 0x7562957176317120879263527032503232657153) = box30493_1_gram107_run0 :=
  box30493_1_gram107_run0_eq

private def box30493_1_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram107_run0 0 0 3 5 (-96372534786126) false).map Grid.toRows)
private def box30493_1_gram107_left : Option (Grid 12) := box30493_1_gram107_leftRows.map Grid.ofRows
private theorem box30493_1_gram107_left_eq : splitChild? row30493Orientation.signs box30493_1_gram107_run0 0 0 3 5 (-96372534786126) false = box30493_1_gram107_left := by decide +kernel

private def box30493_1_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram107_run0 0 0 3 5 (-96372534786126) true).map Grid.toRows)
private def box30493_1_gram107_right : Option (Grid 12) := box30493_1_gram107_rightRows.map Grid.ofRows
private theorem box30493_1_gram107_right_eq : splitChild? row30493Orientation.signs box30493_1_gram107_run0 0 0 3 5 (-96372534786126) true = box30493_1_gram107_right := by decide +kernel

private def box30493_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram107_left.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_1_gram108_run0 : Option (Grid 12) := box30493_1_gram108_run0Rows.map Grid.ofRows
private theorem box30493_1_gram108_run0_eq : (box30493_1_gram107_left.bind (run row30493Orientation.signs 1 0x2153)) = box30493_1_gram108_run0 := by decide +kernel

private theorem box30493_1_gram108_run : box30493_1_gram107_left.bind (run row30493Orientation.signs 1 0x2153) = box30493_1_gram108_run0 :=
  box30493_1_gram108_run0_eq

def box30493_1_gram108 : Tree 12 := .close 1 0x2153
private theorem box30493_1_gram108_checked : box30493_1_gram108.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram107_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram108_run (by decide +kernel)

private def box30493_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram107_right.bind (run row30493Orientation.signs 25 0xb163615363b1b37171b5b1a4a184b163712084bab475b85374926352703242317450b3753265749397839853875381535431))).map Grid.toRows)
private def box30493_1_gram109_run0 : Option (Grid 12) := box30493_1_gram109_run0Rows.map Grid.ofRows
private theorem box30493_1_gram109_run0_eq : (box30493_1_gram107_right.bind (run row30493Orientation.signs 25 0xb163615363b1b37171b5b1a4a184b163712084bab475b85374926352703242317450b3753265749397839853875381535431)) = box30493_1_gram109_run0 := by decide +kernel

private theorem box30493_1_gram109_run : box30493_1_gram107_right.bind (run row30493Orientation.signs 25 0xb163615363b1b37171b5b1a4a184b163712084bab475b85374926352703242317450b3753265749397839853875381535431) = box30493_1_gram109_run0 :=
  box30493_1_gram109_run0_eq

def box30493_1_gram109 : Tree 12 := .close 25 0xb163615363b1b37171b5b1a4a184b163712084bab475b85374926352703242317450b3753265749397839853875381535431
private theorem box30493_1_gram109_checked : box30493_1_gram109.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram107_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram109_run (by decide +kernel)

def box30493_1_gram107 : Tree 12 := .split 10 0x7562957176317120879263527032503232657153 3 5 (-96372534786126) box30493_1_gram108 box30493_1_gram109
private theorem box30493_1_gram107_checked : box30493_1_gram107.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram105_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram107_run box30493_1_gram107_left_eq box30493_1_gram107_right_eq box30493_1_gram108_checked box30493_1_gram109_checked

def box30493_1_gram105 : Tree 12 := .split 10 0x549664104310b372403181203120326521539532 3 5 (-110631254779112) box30493_1_gram106 box30493_1_gram107
private theorem box30493_1_gram105_checked : box30493_1_gram105.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram104_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram105_run box30493_1_gram105_left_eq box30493_1_gram105_right_eq box30493_1_gram106_checked box30493_1_gram107_checked

private def box30493_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram104_right.bind (run row30493Orientation.signs 2 0xb3753265))).map Grid.toRows)
private def box30493_1_gram110_run0 : Option (Grid 12) := box30493_1_gram110_run0Rows.map Grid.ofRows
private theorem box30493_1_gram110_run0_eq : (box30493_1_gram104_right.bind (run row30493Orientation.signs 2 0xb3753265)) = box30493_1_gram110_run0 := by decide +kernel

private theorem box30493_1_gram110_run : box30493_1_gram104_right.bind (run row30493Orientation.signs 2 0xb3753265) = box30493_1_gram110_run0 :=
  box30493_1_gram110_run0_eq

private def box30493_1_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram110_run0 0 0 2 3 (147358118871836) false).map Grid.toRows)
private def box30493_1_gram110_left : Option (Grid 12) := box30493_1_gram110_leftRows.map Grid.ofRows
private theorem box30493_1_gram110_left_eq : splitChild? row30493Orientation.signs box30493_1_gram110_run0 0 0 2 3 (147358118871836) false = box30493_1_gram110_left := by decide +kernel

private def box30493_1_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram110_run0 0 0 2 3 (147358118871836) true).map Grid.toRows)
private def box30493_1_gram110_right : Option (Grid 12) := box30493_1_gram110_rightRows.map Grid.ofRows
private theorem box30493_1_gram110_right_eq : splitChild? row30493Orientation.signs box30493_1_gram110_run0 0 0 2 3 (147358118871836) true = box30493_1_gram110_right := by decide +kernel

private def box30493_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram110_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_1_gram111_run0 : Option (Grid 12) := box30493_1_gram111_run0Rows.map Grid.ofRows
private theorem box30493_1_gram111_run0_eq : (box30493_1_gram110_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_1_gram111_run0 := by decide +kernel

private theorem box30493_1_gram111_run : box30493_1_gram110_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_1_gram111_run0 :=
  box30493_1_gram111_run0_eq

private def box30493_1_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram111_run0 0 0 3 5 (-48397274511390) false).map Grid.toRows)
private def box30493_1_gram111_left : Option (Grid 12) := box30493_1_gram111_leftRows.map Grid.ofRows
private theorem box30493_1_gram111_left_eq : splitChild? row30493Orientation.signs box30493_1_gram111_run0 0 0 3 5 (-48397274511390) false = box30493_1_gram111_left := by decide +kernel

private def box30493_1_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram111_run0 0 0 3 5 (-48397274511390) true).map Grid.toRows)
private def box30493_1_gram111_right : Option (Grid 12) := box30493_1_gram111_rightRows.map Grid.ofRows
private theorem box30493_1_gram111_right_eq : splitChild? row30493Orientation.signs box30493_1_gram111_run0 0 0 3 5 (-48397274511390) true = box30493_1_gram111_right := by decide +kernel

private def box30493_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram111_left.bind (run row30493Orientation.signs 5 0x40313120b37571532153))).map Grid.toRows)
private def box30493_1_gram112_run0 : Option (Grid 12) := box30493_1_gram112_run0Rows.map Grid.ofRows
private theorem box30493_1_gram112_run0_eq : (box30493_1_gram111_left.bind (run row30493Orientation.signs 5 0x40313120b37571532153)) = box30493_1_gram112_run0 := by decide +kernel

private theorem box30493_1_gram112_run : box30493_1_gram111_left.bind (run row30493Orientation.signs 5 0x40313120b37571532153) = box30493_1_gram112_run0 :=
  box30493_1_gram112_run0_eq

private def box30493_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram112_run0 0 0 2 3 (128480931731422) false).map Grid.toRows)
private def box30493_1_gram112_left : Option (Grid 12) := box30493_1_gram112_leftRows.map Grid.ofRows
private theorem box30493_1_gram112_left_eq : splitChild? row30493Orientation.signs box30493_1_gram112_run0 0 0 2 3 (128480931731422) false = box30493_1_gram112_left := by decide +kernel

private def box30493_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram112_run0 0 0 2 3 (128480931731422) true).map Grid.toRows)
private def box30493_1_gram112_right : Option (Grid 12) := box30493_1_gram112_rightRows.map Grid.ofRows
private theorem box30493_1_gram112_right_eq : splitChild? row30493Orientation.signs box30493_1_gram112_run0 0 0 2 3 (128480931731422) true = box30493_1_gram112_right := by decide +kernel

private def box30493_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram112_left.bind (run row30493Orientation.signs 2 0xb0737032))).map Grid.toRows)
private def box30493_1_gram113_run0 : Option (Grid 12) := box30493_1_gram113_run0Rows.map Grid.ofRows
private theorem box30493_1_gram113_run0_eq : (box30493_1_gram112_left.bind (run row30493Orientation.signs 2 0xb0737032)) = box30493_1_gram113_run0 := by decide +kernel

private theorem box30493_1_gram113_run : box30493_1_gram112_left.bind (run row30493Orientation.signs 2 0xb0737032) = box30493_1_gram113_run0 :=
  box30493_1_gram113_run0_eq

private def box30493_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram113_run0 0 0 3 5 (-65255544652265) false).map Grid.toRows)
private def box30493_1_gram113_left : Option (Grid 12) := box30493_1_gram113_leftRows.map Grid.ofRows
private theorem box30493_1_gram113_left_eq : splitChild? row30493Orientation.signs box30493_1_gram113_run0 0 0 3 5 (-65255544652265) false = box30493_1_gram113_left := by decide +kernel

private def box30493_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram113_run0 0 0 3 5 (-65255544652265) true).map Grid.toRows)
private def box30493_1_gram113_right : Option (Grid 12) := box30493_1_gram113_rightRows.map Grid.ofRows
private theorem box30493_1_gram113_right_eq : splitChild? row30493Orientation.signs box30493_1_gram113_run0 0 0 3 5 (-65255544652265) true = box30493_1_gram113_right := by decide +kernel

private def box30493_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram113_left.bind (run row30493Orientation.signs 15 0x64106052506161534031816031205073b853865376537153215363529532))).map Grid.toRows)
private def box30493_1_gram114_run0 : Option (Grid 12) := box30493_1_gram114_run0Rows.map Grid.ofRows
private theorem box30493_1_gram114_run0_eq : (box30493_1_gram113_left.bind (run row30493Orientation.signs 15 0x64106052506161534031816031205073b853865376537153215363529532)) = box30493_1_gram114_run0 := by decide +kernel

private theorem box30493_1_gram114_run : box30493_1_gram113_left.bind (run row30493Orientation.signs 15 0x64106052506161534031816031205073b853865376537153215363529532) = box30493_1_gram114_run0 :=
  box30493_1_gram114_run0_eq

private def box30493_1_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram114_run0 0 0 2 3 (119042338161215) false).map Grid.toRows)
private def box30493_1_gram114_left : Option (Grid 12) := box30493_1_gram114_leftRows.map Grid.ofRows
private theorem box30493_1_gram114_left_eq : splitChild? row30493Orientation.signs box30493_1_gram114_run0 0 0 2 3 (119042338161215) false = box30493_1_gram114_left := by decide +kernel

private def box30493_1_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram114_run0 0 0 2 3 (119042338161215) true).map Grid.toRows)
private def box30493_1_gram114_right : Option (Grid 12) := box30493_1_gram114_rightRows.map Grid.ofRows
private theorem box30493_1_gram114_right_eq : splitChild? row30493Orientation.signs box30493_1_gram114_run0 0 0 2 3 (119042338161215) true = box30493_1_gram114_right := by decide +kernel

private def box30493_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram114_left.bind (run row30493Orientation.signs 32 0x821081baa1b771b5b1a4a7838753a3b18720b410b1a4b4314310b496b1a4a1b36410a3b8b496a185b075a5b3b953b853b153815360525032957171206410a3b8b375507361536072635275327032))).map Grid.toRows)
private def box30493_1_gram115_run0 : Option (Grid 12) := box30493_1_gram115_run0Rows.map Grid.ofRows
private theorem box30493_1_gram115_run0_eq : (box30493_1_gram114_left.bind (run row30493Orientation.signs 32 0x821081baa1b771b5b1a4a7838753a3b18720b410b1a4b4314310b496b1a4a1b36410a3b8b496a185b075a5b3b953b853b153815360525032957171206410a3b8b375507361536072635275327032)) = box30493_1_gram115_run0 := by decide +kernel

private def box30493_1_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram115_run0.bind (run row30493Orientation.signs 7 0x821081baa1b771b5b1a4a7838753))).map Grid.toRows)
private def box30493_1_gram115_run32 : Option (Grid 12) := box30493_1_gram115_run32Rows.map Grid.ofRows
private theorem box30493_1_gram115_run32_eq : (box30493_1_gram115_run0.bind (run row30493Orientation.signs 7 0x821081baa1b771b5b1a4a7838753)) = box30493_1_gram115_run32 := by decide +kernel

private theorem box30493_1_gram115_run : box30493_1_gram114_left.bind (run row30493Orientation.signs 39 0x821081baa1b771b5b1a4a7838753a3b18720b410b1a4b4314310b496b1a4a1b36410a3b8b496a185b075a5b3b953b853b153815360525032957171206410a3b8b375507361536072635275327032) = box30493_1_gram115_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x821081baa1b771b5b1a4a7838753a3b18720b410b1a4b4314310b496b1a4a1b36410a3b8b496a185b075a5b3b953b853b153815360525032957171206410a3b8b375507361536072635275327032 box30493_1_gram115_run0_eq (box30493_1_gram115_run32_eq)

def box30493_1_gram115 : Tree 12 := .close 39 0x821081baa1b771b5b1a4a7838753a3b18720b410b1a4b4314310b496b1a4a1b36410a3b8b496a185b075a5b3b953b853b153815360525032957171206410a3b8b375507361536072635275327032
private theorem box30493_1_gram115_checked : box30493_1_gram115.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram114_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram115_run (by decide +kernel)

private def box30493_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram114_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b410b1a4a154a5b3b163b43154314310a3b843b5b375b075b453b1536153756276315431403171203120431054966153215363529532703221303120))).map Grid.toRows)
private def box30493_1_gram116_run0 : Option (Grid 12) := box30493_1_gram116_run0Rows.map Grid.ofRows
private theorem box30493_1_gram116_run0_eq : (box30493_1_gram114_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b410b1a4a154a5b3b163b43154314310a3b843b5b375b075b453b1536153756276315431403171203120431054966153215363529532703221303120)) = box30493_1_gram116_run0 := by decide +kernel

private theorem box30493_1_gram116_run : box30493_1_gram114_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b410b1a4a154a5b3b163b43154314310a3b843b5b375b075b453b1536153756276315431403171203120431054966153215363529532703221303120) = box30493_1_gram116_run0 :=
  box30493_1_gram116_run0_eq

def box30493_1_gram116 : Tree 12 := .close 32 0xb1a4a1b3b410b1a4a154a5b3b163b43154314310a3b843b5b375b075b453b1536153756276315431403171203120431054966153215363529532703221303120
private theorem box30493_1_gram116_checked : box30493_1_gram116.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram114_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram116_run (by decide +kernel)

def box30493_1_gram114 : Tree 12 := .split 15 0x64106052506161534031816031205073b853865376537153215363529532 2 3 (119042338161215) box30493_1_gram115 box30493_1_gram116
private theorem box30493_1_gram114_checked : box30493_1_gram114.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram113_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram114_run box30493_1_gram114_left_eq box30493_1_gram114_right_eq box30493_1_gram115_checked box30493_1_gram116_checked

private def box30493_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram113_right.bind (run row30493Orientation.signs 13 0xa185a5b381538160a3b887b3b8536052b3755073865363527532))).map Grid.toRows)
private def box30493_1_gram117_run0 : Option (Grid 12) := box30493_1_gram117_run0Rows.map Grid.ofRows
private theorem box30493_1_gram117_run0_eq : (box30493_1_gram113_right.bind (run row30493Orientation.signs 13 0xa185a5b381538160a3b887b3b8536052b3755073865363527532)) = box30493_1_gram117_run0 := by decide +kernel

private theorem box30493_1_gram117_run : box30493_1_gram113_right.bind (run row30493Orientation.signs 13 0xa185a5b381538160a3b887b3b8536052b3755073865363527532) = box30493_1_gram117_run0 :=
  box30493_1_gram117_run0_eq

private def box30493_1_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram117_run0 0 0 2 3 (119042338161215) false).map Grid.toRows)
private def box30493_1_gram117_left : Option (Grid 12) := box30493_1_gram117_leftRows.map Grid.ofRows
private theorem box30493_1_gram117_left_eq : splitChild? row30493Orientation.signs box30493_1_gram117_run0 0 0 2 3 (119042338161215) false = box30493_1_gram117_left := by decide +kernel

private def box30493_1_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram117_run0 0 0 2 3 (119042338161215) true).map Grid.toRows)
private def box30493_1_gram117_right : Option (Grid 12) := box30493_1_gram117_rightRows.map Grid.ofRows
private theorem box30493_1_gram117_right_eq : splitChild? row30493Orientation.signs box30493_1_gram117_run0 0 0 2 3 (119042338161215) true = box30493_1_gram117_right := by decide +kernel

private def box30493_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram117_left.bind (run row30493Orientation.signs 29 0x71b5b1a4a1b3b48084bab4968073b953b853b153b0724051872071206410b375b0758073507395638753b2536153215363526052753270325032))).map Grid.toRows)
private def box30493_1_gram118_run0 : Option (Grid 12) := box30493_1_gram118_run0Rows.map Grid.ofRows
private theorem box30493_1_gram118_run0_eq : (box30493_1_gram117_left.bind (run row30493Orientation.signs 29 0x71b5b1a4a1b3b48084bab4968073b953b853b153b0724051872071206410b375b0758073507395638753b2536153215363526052753270325032)) = box30493_1_gram118_run0 := by decide +kernel

private theorem box30493_1_gram118_run : box30493_1_gram117_left.bind (run row30493Orientation.signs 29 0x71b5b1a4a1b3b48084bab4968073b953b853b153b0724051872071206410b375b0758073507395638753b2536153215363526052753270325032) = box30493_1_gram118_run0 :=
  box30493_1_gram118_run0_eq

def box30493_1_gram118 : Tree 12 := .close 29 0x71b5b1a4a1b3b48084bab4968073b953b853b153b0724051872071206410b375b0758073507395638753b2536153215363526052753270325032
private theorem box30493_1_gram118_checked : box30493_1_gram118.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram117_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram118_run (by decide +kernel)

private def box30493_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram117_right.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a1b3a783a3b1b4314310b1a8b496b953b853b1538153405195318120712031206410b37580738753615321536052953275327032503240313120))).map Grid.toRows)
private def box30493_1_gram119_run0 : Option (Grid 12) := box30493_1_gram119_run0Rows.map Grid.ofRows
private theorem box30493_1_gram119_run0_eq : (box30493_1_gram117_right.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a1b3a783a3b1b4314310b1a8b496b953b853b1538153405195318120712031206410b37580738753615321536052953275327032503240313120)) = box30493_1_gram119_run0 := by decide +kernel

private def box30493_1_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram119_run0.bind (run row30493Orientation.signs 1 0x41ba))).map Grid.toRows)
private def box30493_1_gram119_run32 : Option (Grid 12) := box30493_1_gram119_run32Rows.map Grid.ofRows
private theorem box30493_1_gram119_run32_eq : (box30493_1_gram119_run0.bind (run row30493Orientation.signs 1 0x41ba)) = box30493_1_gram119_run32 := by decide +kernel

private theorem box30493_1_gram119_run : box30493_1_gram117_right.bind (run row30493Orientation.signs 33 0x41baa1b771b5b1a4a1b3a783a3b1b4314310b1a8b496b953b853b1538153405195318120712031206410b37580738753615321536052953275327032503240313120) = box30493_1_gram119_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x41baa1b771b5b1a4a1b3a783a3b1b4314310b1a8b496b953b853b1538153405195318120712031206410b37580738753615321536052953275327032503240313120 box30493_1_gram119_run0_eq (box30493_1_gram119_run32_eq)

def box30493_1_gram119 : Tree 12 := .close 33 0x41baa1b771b5b1a4a1b3a783a3b1b4314310b1a8b496b953b853b1538153405195318120712031206410b37580738753615321536052953275327032503240313120
private theorem box30493_1_gram119_checked : box30493_1_gram119.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram117_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram119_run (by decide +kernel)

def box30493_1_gram117 : Tree 12 := .split 13 0xa185a5b381538160a3b887b3b8536052b3755073865363527532 2 3 (119042338161215) box30493_1_gram118 box30493_1_gram119
private theorem box30493_1_gram117_checked : box30493_1_gram117.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram113_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram117_run box30493_1_gram117_left_eq box30493_1_gram117_right_eq box30493_1_gram118_checked box30493_1_gram119_checked

def box30493_1_gram113 : Tree 12 := .split 2 0xb0737032 3 5 (-65255544652265) box30493_1_gram114 box30493_1_gram117
private theorem box30493_1_gram113_checked : box30493_1_gram113.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram112_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram113_run box30493_1_gram113_left_eq box30493_1_gram113_right_eq box30493_1_gram114_checked box30493_1_gram117_checked

private def box30493_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram112_right.bind (run row30493Orientation.signs 32 0x31b6b375b1a4a1b3756276b1b361a341b53176b0b410b1a4a1848492b061b4104210b1a4a184849240b1b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075b1a4a184b4538492605250617631543143104210b1538153615354924031712031204210b07350738163b063865321536352983295327032403121303120))).map Grid.toRows)
private def box30493_1_gram120_run0 : Option (Grid 12) := box30493_1_gram120_run0Rows.map Grid.ofRows
private theorem box30493_1_gram120_run0_eq : (box30493_1_gram112_right.bind (run row30493Orientation.signs 32 0x31b6b375b1a4a1b3756276b1b361a341b53176b0b410b1a4a1848492b061b4104210b1a4a184849240b1b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075b1a4a184b4538492605250617631543143104210b1538153615354924031712031204210b07350738163b063865321536352983295327032403121303120)) = box30493_1_gram120_run0 := by decide +kernel

private def box30493_1_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram120_run0.bind (run row30493Orientation.signs 32 0x31b6b375b1a4a1b3756276b1b361a341b53176b0b410b1a4a1848492b061b4104210b1a4a184849240b1b04142314031b410421043b5b1a4a1848492b43154314231403143b5))).map Grid.toRows)
private def box30493_1_gram120_run32 : Option (Grid 12) := box30493_1_gram120_run32Rows.map Grid.ofRows
private theorem box30493_1_gram120_run32_eq : (box30493_1_gram120_run0.bind (run row30493Orientation.signs 32 0x31b6b375b1a4a1b3756276b1b361a341b53176b0b410b1a4a1848492b061b4104210b1a4a184849240b1b04142314031b410421043b5b1a4a1848492b43154314231403143b5)) = box30493_1_gram120_run32 := by decide +kernel

private def box30493_1_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram120_run32.bind (run row30493Orientation.signs 3 0x31b6b375b1a4))).map Grid.toRows)
private def box30493_1_gram120_run64 : Option (Grid 12) := box30493_1_gram120_run64Rows.map Grid.ofRows
private theorem box30493_1_gram120_run64_eq : (box30493_1_gram120_run32.bind (run row30493Orientation.signs 3 0x31b6b375b1a4)) = box30493_1_gram120_run64 := by decide +kernel

private theorem box30493_1_gram120_run : box30493_1_gram112_right.bind (run row30493Orientation.signs 67 0x31b6b375b1a4a1b3756276b1b361a341b53176b0b410b1a4a1848492b061b4104210b1a4a184849240b1b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075b1a4a184b4538492605250617631543143104210b1538153615354924031712031204210b07350738163b063865321536352983295327032403121303120) = box30493_1_gram120_run64 :=
  run_from_eq row30493Orientation.signs 32 35 0x31b6b375b1a4a1b3756276b1b361a341b53176b0b410b1a4a1848492b061b4104210b1a4a184849240b1b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075b1a4a184b4538492605250617631543143104210b1538153615354924031712031204210b07350738163b063865321536352983295327032403121303120 box30493_1_gram120_run0_eq (run_from_eq row30493Orientation.signs 32 3 0x31b6b375b1a4a1b3756276b1b361a341b53176b0b410b1a4a1848492b061b4104210b1a4a184849240b1b04142314031b410421043b5b1a4a1848492b43154314231403143b5 box30493_1_gram120_run32_eq (box30493_1_gram120_run64_eq))

def box30493_1_gram120 : Tree 12 := .close 67 0x31b6b375b1a4a1b3756276b1b361a341b53176b0b410b1a4a1848492b061b4104210b1a4a184849240b1b04142314031b410421043b5b1a4a1848492b43154314231403143b5b075b1a4a184b4538492605250617631543143104210b1538153615354924031712031204210b07350738163b063865321536352983295327032403121303120
private theorem box30493_1_gram120_checked : box30493_1_gram120.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram112_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram120_run (by decide +kernel)

def box30493_1_gram112 : Tree 12 := .split 5 0x40313120b37571532153 2 3 (128480931731422) box30493_1_gram113 box30493_1_gram120
private theorem box30493_1_gram112_checked : box30493_1_gram112.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram111_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram112_run box30493_1_gram112_left_eq box30493_1_gram112_right_eq box30493_1_gram113_checked box30493_1_gram120_checked

private def box30493_1_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram111_right.bind (run row30493Orientation.signs 2 0xb3755073))).map Grid.toRows)
private def box30493_1_gram121_run0 : Option (Grid 12) := box30493_1_gram121_run0Rows.map Grid.ofRows
private theorem box30493_1_gram121_run0_eq : (box30493_1_gram111_right.bind (run row30493Orientation.signs 2 0xb3755073)) = box30493_1_gram121_run0 := by decide +kernel

private theorem box30493_1_gram121_run : box30493_1_gram111_right.bind (run row30493Orientation.signs 2 0xb3755073) = box30493_1_gram121_run0 :=
  box30493_1_gram121_run0_eq

private def box30493_1_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram121_run0 0 0 2 3 (128480931731422) false).map Grid.toRows)
private def box30493_1_gram121_left : Option (Grid 12) := box30493_1_gram121_leftRows.map Grid.ofRows
private theorem box30493_1_gram121_left_eq : splitChild? row30493Orientation.signs box30493_1_gram121_run0 0 0 2 3 (128480931731422) false = box30493_1_gram121_left := by decide +kernel

private def box30493_1_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram121_run0 0 0 2 3 (128480931731422) true).map Grid.toRows)
private def box30493_1_gram121_right : Option (Grid 12) := box30493_1_gram121_rightRows.map Grid.ofRows
private theorem box30493_1_gram121_right_eq : splitChild? row30493Orientation.signs box30493_1_gram121_run0 0 0 2 3 (128480931731422) true = box30493_1_gram121_right := by decide +kernel

private def box30493_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram121_left.bind (run row30493Orientation.signs 9 0x403171203120216060524051507370325032))).map Grid.toRows)
private def box30493_1_gram122_run0 : Option (Grid 12) := box30493_1_gram122_run0Rows.map Grid.ofRows
private theorem box30493_1_gram122_run0_eq : (box30493_1_gram121_left.bind (run row30493Orientation.signs 9 0x403171203120216060524051507370325032)) = box30493_1_gram122_run0 := by decide +kernel

private theorem box30493_1_gram122_run : box30493_1_gram121_left.bind (run row30493Orientation.signs 9 0x403171203120216060524051507370325032) = box30493_1_gram122_run0 :=
  box30493_1_gram122_run0_eq

private def box30493_1_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram122_run0 0 0 3 5 (-31539004370515) false).map Grid.toRows)
private def box30493_1_gram122_left : Option (Grid 12) := box30493_1_gram122_leftRows.map Grid.ofRows
private theorem box30493_1_gram122_left_eq : splitChild? row30493Orientation.signs box30493_1_gram122_run0 0 0 3 5 (-31539004370515) false = box30493_1_gram122_left := by decide +kernel

private def box30493_1_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram122_run0 0 0 3 5 (-31539004370515) true).map Grid.toRows)
private def box30493_1_gram122_right : Option (Grid 12) := box30493_1_gram122_rightRows.map Grid.ofRows
private theorem box30493_1_gram122_right_eq : splitChild? row30493Orientation.signs box30493_1_gram122_run0 0 0 3 5 (-31539004370515) true = box30493_1_gram122_right := by decide +kernel

private def box30493_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram122_left.bind (run row30493Orientation.signs 26 0x8492a1858153a68081604210a073807387538732216087b3a5b3605240313120a3b8b37582655073b85386534253215363527532))).map Grid.toRows)
private def box30493_1_gram123_run0 : Option (Grid 12) := box30493_1_gram123_run0Rows.map Grid.ofRows
private theorem box30493_1_gram123_run0_eq : (box30493_1_gram122_left.bind (run row30493Orientation.signs 26 0x8492a1858153a68081604210a073807387538732216087b3a5b3605240313120a3b8b37582655073b85386534253215363527532)) = box30493_1_gram123_run0 := by decide +kernel

private theorem box30493_1_gram123_run : box30493_1_gram122_left.bind (run row30493Orientation.signs 26 0x8492a1858153a68081604210a073807387538732216087b3a5b3605240313120a3b8b37582655073b85386534253215363527532) = box30493_1_gram123_run0 :=
  box30493_1_gram123_run0_eq

private def box30493_1_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram123_run0 0 0 2 3 (119042338161215) false).map Grid.toRows)
private def box30493_1_gram123_left : Option (Grid 12) := box30493_1_gram123_leftRows.map Grid.ofRows
private theorem box30493_1_gram123_left_eq : splitChild? row30493Orientation.signs box30493_1_gram123_run0 0 0 2 3 (119042338161215) false = box30493_1_gram123_left := by decide +kernel

private def box30493_1_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram123_run0 0 0 2 3 (119042338161215) true).map Grid.toRows)
private def box30493_1_gram123_right : Option (Grid 12) := box30493_1_gram123_rightRows.map Grid.ofRows
private theorem box30493_1_gram123_right_eq : splitChild? row30493Orientation.signs box30493_1_gram123_run0 0 0 2 3 (119042338161215) true = box30493_1_gram123_right := by decide +kernel

private def box30493_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram123_left.bind (run row30493Orientation.signs 32 0x41baa1b7b49671b5b1a4a1b3b953b153b480a760712031206410a3b8b375b075a083807350739563b0638753765361532153b07263526052753270325032a04140313120))).map Grid.toRows)
private def box30493_1_gram124_run0 : Option (Grid 12) := box30493_1_gram124_run0Rows.map Grid.ofRows
private theorem box30493_1_gram124_run0_eq : (box30493_1_gram123_left.bind (run row30493Orientation.signs 32 0x41baa1b7b49671b5b1a4a1b3b953b153b480a760712031206410a3b8b375b075a083807350739563b0638753765361532153b07263526052753270325032a04140313120)) = box30493_1_gram124_run0 := by decide +kernel

private def box30493_1_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram124_run0.bind (run row30493Orientation.signs 2 0x41baa1b7))).map Grid.toRows)
private def box30493_1_gram124_run32 : Option (Grid 12) := box30493_1_gram124_run32Rows.map Grid.ofRows
private theorem box30493_1_gram124_run32_eq : (box30493_1_gram124_run0.bind (run row30493Orientation.signs 2 0x41baa1b7)) = box30493_1_gram124_run32 := by decide +kernel

private theorem box30493_1_gram124_run : box30493_1_gram123_left.bind (run row30493Orientation.signs 34 0x41baa1b7b49671b5b1a4a1b3b953b153b480a760712031206410a3b8b375b075a083807350739563b0638753765361532153b07263526052753270325032a04140313120) = box30493_1_gram124_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x41baa1b7b49671b5b1a4a1b3b953b153b480a760712031206410a3b8b375b075a083807350739563b0638753765361532153b07263526052753270325032a04140313120 box30493_1_gram124_run0_eq (box30493_1_gram124_run32_eq)

def box30493_1_gram124 : Tree 12 := .close 34 0x41baa1b7b49671b5b1a4a1b3b953b153b480a760712031206410a3b8b375b075a083807350739563b0638753765361532153b07263526052753270325032a04140313120
private theorem box30493_1_gram124_checked : box30493_1_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram123_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram124_run (by decide +kernel)

private def box30493_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram123_right.bind (run row30493Orientation.signs 15 0xb1a4a1b3b453b1535431312054104310a3b8b37521537532503240313120))).map Grid.toRows)
private def box30493_1_gram125_run0 : Option (Grid 12) := box30493_1_gram125_run0Rows.map Grid.ofRows
private theorem box30493_1_gram125_run0_eq : (box30493_1_gram123_right.bind (run row30493Orientation.signs 15 0xb1a4a1b3b453b1535431312054104310a3b8b37521537532503240313120)) = box30493_1_gram125_run0 := by decide +kernel

private theorem box30493_1_gram125_run : box30493_1_gram123_right.bind (run row30493Orientation.signs 15 0xb1a4a1b3b453b1535431312054104310a3b8b37521537532503240313120) = box30493_1_gram125_run0 :=
  box30493_1_gram125_run0_eq

def box30493_1_gram125 : Tree 12 := .close 15 0xb1a4a1b3b453b1535431312054104310a3b8b37521537532503240313120
private theorem box30493_1_gram125_checked : box30493_1_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram123_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram125_run (by decide +kernel)

def box30493_1_gram123 : Tree 12 := .split 26 0x8492a1858153a68081604210a073807387538732216087b3a5b3605240313120a3b8b37582655073b85386534253215363527532 2 3 (119042338161215) box30493_1_gram124 box30493_1_gram125
private theorem box30493_1_gram123_checked : box30493_1_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram122_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram123_run box30493_1_gram123_left_eq box30493_1_gram123_right_eq box30493_1_gram124_checked box30493_1_gram125_checked

private def box30493_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram122_right.bind (run row30493Orientation.signs 32 0xb1a4a1b771b5b1a4b153b4803120a176a685a7b3a5b380b3b853715361538492b0724051216031204210a3b876b5b3755493b853985386537653b253425321536352605275325032))).map Grid.toRows)
private def box30493_1_gram126_run0 : Option (Grid 12) := box30493_1_gram126_run0Rows.map Grid.ofRows
private theorem box30493_1_gram126_run0_eq : (box30493_1_gram122_right.bind (run row30493Orientation.signs 32 0xb1a4a1b771b5b1a4b153b4803120a176a685a7b3a5b380b3b853715361538492b0724051216031204210a3b876b5b3755493b853985386537653b253425321536352605275325032)) = box30493_1_gram126_run0 := by decide +kernel

private def box30493_1_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram126_run0.bind (run row30493Orientation.signs 4 0xb1a4a1b771b5b1a4))).map Grid.toRows)
private def box30493_1_gram126_run32 : Option (Grid 12) := box30493_1_gram126_run32Rows.map Grid.ofRows
private theorem box30493_1_gram126_run32_eq : (box30493_1_gram126_run0.bind (run row30493Orientation.signs 4 0xb1a4a1b771b5b1a4)) = box30493_1_gram126_run32 := by decide +kernel

private theorem box30493_1_gram126_run : box30493_1_gram122_right.bind (run row30493Orientation.signs 36 0xb1a4a1b771b5b1a4b153b4803120a176a685a7b3a5b380b3b853715361538492b0724051216031204210a3b876b5b3755493b853985386537653b253425321536352605275325032) = box30493_1_gram126_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xb1a4a1b771b5b1a4b153b4803120a176a685a7b3a5b380b3b853715361538492b0724051216031204210a3b876b5b3755493b853985386537653b253425321536352605275325032 box30493_1_gram126_run0_eq (box30493_1_gram126_run32_eq)

def box30493_1_gram126 : Tree 12 := .close 36 0xb1a4a1b771b5b1a4b153b4803120a176a685a7b3a5b380b3b853715361538492b0724051216031204210a3b876b5b3755493b853985386537653b253425321536352605275325032
private theorem box30493_1_gram126_checked : box30493_1_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram122_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram126_run (by decide +kernel)

def box30493_1_gram122 : Tree 12 := .split 9 0x403171203120216060524051507370325032 3 5 (-31539004370515) box30493_1_gram123 box30493_1_gram126
private theorem box30493_1_gram122_checked : box30493_1_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram121_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram122_run box30493_1_gram122_left_eq box30493_1_gram122_right_eq box30493_1_gram123_checked box30493_1_gram126_checked

private def box30493_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram121_right.bind (run row30493Orientation.signs 8 0x40515032403131205073215398327032))).map Grid.toRows)
private def box30493_1_gram127_run0 : Option (Grid 12) := box30493_1_gram127_run0Rows.map Grid.ofRows
private theorem box30493_1_gram127_run0_eq : (box30493_1_gram121_right.bind (run row30493Orientation.signs 8 0x40515032403131205073215398327032)) = box30493_1_gram127_run0 := by decide +kernel

private theorem box30493_1_gram127_run : box30493_1_gram121_right.bind (run row30493Orientation.signs 8 0x40515032403131205073215398327032) = box30493_1_gram127_run0 :=
  box30493_1_gram127_run0_eq

private def box30493_1_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram127_run0 0 0 3 5 (-31539004370515) false).map Grid.toRows)
private def box30493_1_gram127_left : Option (Grid 12) := box30493_1_gram127_leftRows.map Grid.ofRows
private theorem box30493_1_gram127_left_eq : splitChild? row30493Orientation.signs box30493_1_gram127_run0 0 0 3 5 (-31539004370515) false = box30493_1_gram127_left := by decide +kernel

private def box30493_1_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram127_run0 0 0 3 5 (-31539004370515) true).map Grid.toRows)
private def box30493_1_gram127_right : Option (Grid 12) := box30493_1_gram127_rightRows.map Grid.ofRows
private theorem box30493_1_gram127_right_eq : splitChild? row30493Orientation.signs box30493_1_gram127_run0 0 0 3 5 (-31539004370515) true = box30493_1_gram127_right := by decide +kernel

private def box30493_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram127_left.bind (run row30493Orientation.signs 27 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a341543143b554314382a3b143b1546164104210b1536153215340313120b37521536352))).map Grid.toRows)
private def box30493_1_gram128_run0 : Option (Grid 12) := box30493_1_gram128_run0Rows.map Grid.ofRows
private theorem box30493_1_gram128_run0_eq : (box30493_1_gram127_left.bind (run row30493Orientation.signs 27 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a341543143b554314382a3b143b1546164104210b1536153215340313120b37521536352)) = box30493_1_gram128_run0 := by decide +kernel

private theorem box30493_1_gram128_run : box30493_1_gram127_left.bind (run row30493Orientation.signs 27 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a341543143b554314382a3b143b1546164104210b1536153215340313120b37521536352) = box30493_1_gram128_run0 :=
  box30493_1_gram128_run0_eq

def box30493_1_gram128 : Tree 12 := .close 27 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a341543143b554314382a3b143b1546164104210b1536153215340313120b37521536352
private theorem box30493_1_gram128_checked : box30493_1_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram127_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram128_run (by decide +kernel)

private def box30493_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram127_right.bind (run row30493Orientation.signs 32 0xb1a4a154b453b15343825431312054104310421040b8a5b7a7b3b073b8538492b072a3b143b1b4614051216064104210a3b8b375b853b2534253b153615321536352605275325032))).map Grid.toRows)
private def box30493_1_gram129_run0 : Option (Grid 12) := box30493_1_gram129_run0Rows.map Grid.ofRows
private theorem box30493_1_gram129_run0_eq : (box30493_1_gram127_right.bind (run row30493Orientation.signs 32 0xb1a4a154b453b15343825431312054104310421040b8a5b7a7b3b073b8538492b072a3b143b1b4614051216064104210a3b8b375b853b2534253b153615321536352605275325032)) = box30493_1_gram129_run0 := by decide +kernel

private def box30493_1_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram129_run0.bind (run row30493Orientation.signs 4 0xb1a4a154b453b153))).map Grid.toRows)
private def box30493_1_gram129_run32 : Option (Grid 12) := box30493_1_gram129_run32Rows.map Grid.ofRows
private theorem box30493_1_gram129_run32_eq : (box30493_1_gram129_run0.bind (run row30493Orientation.signs 4 0xb1a4a154b453b153)) = box30493_1_gram129_run32 := by decide +kernel

private theorem box30493_1_gram129_run : box30493_1_gram127_right.bind (run row30493Orientation.signs 36 0xb1a4a154b453b15343825431312054104310421040b8a5b7a7b3b073b8538492b072a3b143b1b4614051216064104210a3b8b375b853b2534253b153615321536352605275325032) = box30493_1_gram129_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xb1a4a154b453b15343825431312054104310421040b8a5b7a7b3b073b8538492b072a3b143b1b4614051216064104210a3b8b375b853b2534253b153615321536352605275325032 box30493_1_gram129_run0_eq (box30493_1_gram129_run32_eq)

def box30493_1_gram129 : Tree 12 := .close 36 0xb1a4a154b453b15343825431312054104310421040b8a5b7a7b3b073b8538492b072a3b143b1b4614051216064104210a3b8b375b853b2534253b153615321536352605275325032
private theorem box30493_1_gram129_checked : box30493_1_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram127_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram129_run (by decide +kernel)

def box30493_1_gram127 : Tree 12 := .split 8 0x40515032403131205073215398327032 3 5 (-31539004370515) box30493_1_gram128 box30493_1_gram129
private theorem box30493_1_gram127_checked : box30493_1_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram121_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram127_run box30493_1_gram127_left_eq box30493_1_gram127_right_eq box30493_1_gram128_checked box30493_1_gram129_checked

def box30493_1_gram121 : Tree 12 := .split 2 0xb3755073 2 3 (128480931731422) box30493_1_gram122 box30493_1_gram127
private theorem box30493_1_gram121_checked : box30493_1_gram121.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram111_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram121_run box30493_1_gram121_left_eq box30493_1_gram121_right_eq box30493_1_gram122_checked box30493_1_gram127_checked

def box30493_1_gram111 : Tree 12 := .split 1 0x7032 3 5 (-48397274511390) box30493_1_gram112 box30493_1_gram121
private theorem box30493_1_gram111_checked : box30493_1_gram111.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram110_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram111_run box30493_1_gram111_left_eq box30493_1_gram111_right_eq box30493_1_gram112_checked box30493_1_gram121_checked

private def box30493_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram110_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b16361535362635263b153b1b361a341b4313120b3753265b1a4a1b3b1532153635253b1a341b531b43143b5b1a4a1b34382a341b4315431421043b5b1a4a18481b38492b43154314231403143b5b1a4b4535431b860a184819384925492438242109175b075b1534031502171303120b073507342532153983286329532703221303120))).map Grid.toRows)
private def box30493_1_gram130_run0 : Option (Grid 12) := box30493_1_gram130_run0Rows.map Grid.ofRows
private theorem box30493_1_gram130_run0_eq : (box30493_1_gram110_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b16361535362635263b153b1b361a341b4313120b3753265b1a4a1b3b1532153635253b1a341b531b43143b5b1a4a1b34382a341b4315431421043b5b1a4a18481b38492b43154314231403143b5b1a4b4535431b860a184819384925492438242109175b075b1534031502171303120b073507342532153983286329532703221303120)) = box30493_1_gram130_run0 := by decide +kernel

private def box30493_1_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram130_run0.bind (run row30493Orientation.signs 32 0xb1a4a1b3b16361535362635263b153b1b361a341b4313120b3753265b1a4a1b3b1532153635253b1a341b531b43143b5b1a4a1b34382a341b4315431421043b5b1a4a18481b38492))).map Grid.toRows)
private def box30493_1_gram130_run32 : Option (Grid 12) := box30493_1_gram130_run32Rows.map Grid.ofRows
private theorem box30493_1_gram130_run32_eq : (box30493_1_gram130_run0.bind (run row30493Orientation.signs 32 0xb1a4a1b3b16361535362635263b153b1b361a341b4313120b3753265b1a4a1b3b1532153635253b1a341b531b43143b5b1a4a1b34382a341b4315431421043b5b1a4a18481b38492)) = box30493_1_gram130_run32 := by decide +kernel

private def box30493_1_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram130_run32.bind (run row30493Orientation.signs 4 0xb1a4a1b3b1636153))).map Grid.toRows)
private def box30493_1_gram130_run64 : Option (Grid 12) := box30493_1_gram130_run64Rows.map Grid.ofRows
private theorem box30493_1_gram130_run64_eq : (box30493_1_gram130_run32.bind (run row30493Orientation.signs 4 0xb1a4a1b3b1636153)) = box30493_1_gram130_run64 := by decide +kernel

private theorem box30493_1_gram130_run : box30493_1_gram110_right.bind (run row30493Orientation.signs 68 0xb1a4a1b3b16361535362635263b153b1b361a341b4313120b3753265b1a4a1b3b1532153635253b1a341b531b43143b5b1a4a1b34382a341b4315431421043b5b1a4a18481b38492b43154314231403143b5b1a4b4535431b860a184819384925492438242109175b075b1534031502171303120b073507342532153983286329532703221303120) = box30493_1_gram130_run64 :=
  run_from_eq row30493Orientation.signs 32 36 0xb1a4a1b3b16361535362635263b153b1b361a341b4313120b3753265b1a4a1b3b1532153635253b1a341b531b43143b5b1a4a1b34382a341b4315431421043b5b1a4a18481b38492b43154314231403143b5b1a4b4535431b860a184819384925492438242109175b075b1534031502171303120b073507342532153983286329532703221303120 box30493_1_gram130_run0_eq (run_from_eq row30493Orientation.signs 32 4 0xb1a4a1b3b16361535362635263b153b1b361a341b4313120b3753265b1a4a1b3b1532153635253b1a341b531b43143b5b1a4a1b34382a341b4315431421043b5b1a4a18481b38492 box30493_1_gram130_run32_eq (box30493_1_gram130_run64_eq))

def box30493_1_gram130 : Tree 12 := .close 68 0xb1a4a1b3b16361535362635263b153b1b361a341b4313120b3753265b1a4a1b3b1532153635253b1a341b531b43143b5b1a4a1b34382a341b4315431421043b5b1a4a18481b38492b43154314231403143b5b1a4b4535431b860a184819384925492438242109175b075b1534031502171303120b073507342532153983286329532703221303120
private theorem box30493_1_gram130_checked : box30493_1_gram130.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram110_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram130_run (by decide +kernel)

def box30493_1_gram110 : Tree 12 := .split 2 0xb3753265 2 3 (147358118871836) box30493_1_gram111 box30493_1_gram130
private theorem box30493_1_gram110_checked : box30493_1_gram110.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram104_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram110_run box30493_1_gram110_left_eq box30493_1_gram110_right_eq box30493_1_gram111_checked box30493_1_gram130_checked

def box30493_1_gram104 : Tree 12 := .split 3 0x537298322130 3 5 (-82113814793140) box30493_1_gram105 box30493_1_gram110
theorem box30493_1_gram104_checked : box30493_1_gram104.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram104_run box30493_1_gram104_left_eq box30493_1_gram104_right_eq box30493_1_gram105_checked box30493_1_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
