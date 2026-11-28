module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_2_gram199_run : box36647_2_gram139_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram139_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram139_right

private def box36647_2_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram139_right 0 0 5 6 (169684363381540) false).map Grid.toRows)
private def box36647_2_gram199_left : Option (Grid 11) := box36647_2_gram199_leftRows.map Grid.ofRows
private theorem box36647_2_gram199_left_eq : splitChild? row36647Orientation.signs box36647_2_gram139_right 0 0 5 6 (169684363381540) false = box36647_2_gram199_left := by decide +kernel

private def box36647_2_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram139_right 0 0 5 6 (169684363381540) true).map Grid.toRows)
private def box36647_2_gram199_right : Option (Grid 11) := box36647_2_gram199_rightRows.map Grid.ofRows
private theorem box36647_2_gram199_right_eq : splitChild? row36647Orientation.signs box36647_2_gram139_right 0 0 5 6 (169684363381540) true = box36647_2_gram199_right := by decide +kernel

private def box36647_2_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram199_left.bind (run row36647Orientation.signs 4 0x42a621a5a465a265))).map Grid.toRows)
private def box36647_2_gram200_run0 : Option (Grid 11) := box36647_2_gram200_run0Rows.map Grid.ofRows
private theorem box36647_2_gram200_run0_eq : (box36647_2_gram199_left.bind (run row36647Orientation.signs 4 0x42a621a5a465a265)) = box36647_2_gram200_run0 := by decide +kernel

private theorem box36647_2_gram200_run : box36647_2_gram199_left.bind (run row36647Orientation.signs 4 0x42a621a5a465a265) = box36647_2_gram200_run0 :=
  box36647_2_gram200_run0_eq

private def box36647_2_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram200_run0 0 0 4 5 (14746568900760) false).map Grid.toRows)
private def box36647_2_gram200_left : Option (Grid 11) := box36647_2_gram200_leftRows.map Grid.ofRows
private theorem box36647_2_gram200_left_eq : splitChild? row36647Orientation.signs box36647_2_gram200_run0 0 0 4 5 (14746568900760) false = box36647_2_gram200_left := by decide +kernel

private def box36647_2_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram200_run0 0 0 4 5 (14746568900760) true).map Grid.toRows)
private def box36647_2_gram200_right : Option (Grid 11) := box36647_2_gram200_rightRows.map Grid.ofRows
private theorem box36647_2_gram200_right_eq : splitChild? row36647Orientation.signs box36647_2_gram200_run0 0 0 4 5 (14746568900760) true = box36647_2_gram200_right := by decide +kernel

private def box36647_2_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram200_left.bind (run row36647Orientation.signs 8 0x40a8a0988096a065a96498649054a062506264526052a06150619041604140214210216586a46194916461524051a46521656194956491542154645261525042426550626052425140515041))).map Grid.toRows)
private def box36647_2_gram201_run0 : Option (Grid 11) := box36647_2_gram201_run0Rows.map Grid.ofRows
private theorem box36647_2_gram201_run0_eq : (box36647_2_gram200_left.bind (run row36647Orientation.signs 8 0x40a8a0988096a065a96498649054a062506264526052a06150619041604140214210216586a46194916461524051a46521656194956491542154645261525042426550626052425140515041)) = box36647_2_gram201_run0 := by decide +kernel

private def box36647_2_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram201_run0.bind (run row36647Orientation.signs 8 0x40a8a0988096a065a96498649054a062506264526052a06150619041604140214210216586a46194916461524051a465216561949564915421546452))).map Grid.toRows)
private def box36647_2_gram201_run8 : Option (Grid 11) := box36647_2_gram201_run8Rows.map Grid.ofRows
private theorem box36647_2_gram201_run8_eq : (box36647_2_gram201_run0.bind (run row36647Orientation.signs 8 0x40a8a0988096a065a96498649054a062506264526052a06150619041604140214210216586a46194916461524051a465216561949564915421546452)) = box36647_2_gram201_run8 := by decide +kernel

private def box36647_2_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram201_run8.bind (run row36647Orientation.signs 8 0x40a8a0988096a065a96498649054a062506264526052a06150619041604140214210216586a4619491646152))).map Grid.toRows)
private def box36647_2_gram201_run16 : Option (Grid 11) := box36647_2_gram201_run16Rows.map Grid.ofRows
private theorem box36647_2_gram201_run16_eq : (box36647_2_gram201_run8.bind (run row36647Orientation.signs 8 0x40a8a0988096a065a96498649054a062506264526052a06150619041604140214210216586a4619491646152)) = box36647_2_gram201_run16 := by decide +kernel

private def box36647_2_gram201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram201_run16.bind (run row36647Orientation.signs 8 0x40a8a0988096a065a96498649054a062506264526052a06150619041))).map Grid.toRows)
private def box36647_2_gram201_run24 : Option (Grid 11) := box36647_2_gram201_run24Rows.map Grid.ofRows
private theorem box36647_2_gram201_run24_eq : (box36647_2_gram201_run16.bind (run row36647Orientation.signs 8 0x40a8a0988096a065a96498649054a062506264526052a06150619041)) = box36647_2_gram201_run24 := by decide +kernel

private def box36647_2_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram201_run24.bind (run row36647Orientation.signs 6 0x40a8a0988096a065a9649864))).map Grid.toRows)
private def box36647_2_gram201_run32 : Option (Grid 11) := box36647_2_gram201_run32Rows.map Grid.ofRows
private theorem box36647_2_gram201_run32_eq : (box36647_2_gram201_run24.bind (run row36647Orientation.signs 6 0x40a8a0988096a065a9649864)) = box36647_2_gram201_run32 := by decide +kernel

private theorem box36647_2_gram201_run : box36647_2_gram200_left.bind (run row36647Orientation.signs 38 0x40a8a0988096a065a96498649054a062506264526052a06150619041604140214210216586a46194916461524051a46521656194956491542154645261525042426550626052425140515041) = box36647_2_gram201_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x40a8a0988096a065a96498649054a062506264526052a06150619041604140214210216586a46194916461524051a46521656194956491542154645261525042426550626052425140515041 box36647_2_gram201_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x40a8a0988096a065a96498649054a062506264526052a06150619041604140214210216586a46194916461524051a465216561949564915421546452 box36647_2_gram201_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x40a8a0988096a065a96498649054a062506264526052a06150619041604140214210216586a4619491646152 box36647_2_gram201_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8a0988096a065a96498649054a062506264526052a06150619041 box36647_2_gram201_run24_eq (box36647_2_gram201_run32_eq))))

def box36647_2_gram201 : Tree 11 := .close 38 0x40a8a0988096a065a96498649054a062506264526052a06150619041604140214210216586a46194916461524051a46521656194956491542154645261525042426550626052425140515041
private theorem box36647_2_gram201_checked : box36647_2_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram200_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram201_run (by decide +kernel)

private def box36647_2_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram200_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_2_gram202_run0 : Option (Grid 11) := box36647_2_gram202_run0Rows.map Grid.ofRows
private theorem box36647_2_gram202_run0_eq : (box36647_2_gram200_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_2_gram202_run0 := by decide +kernel

private theorem box36647_2_gram202_run : box36647_2_gram200_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_2_gram202_run0 :=
  box36647_2_gram202_run0_eq

def box36647_2_gram202 : Tree 11 := .close 2 0x65424251
private theorem box36647_2_gram202_checked : box36647_2_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram200_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram202_run (by decide +kernel)

def box36647_2_gram200 : Tree 11 := .split 4 0x42a621a5a465a265 4 5 (14746568900760) box36647_2_gram201 box36647_2_gram202
private theorem box36647_2_gram200_checked : box36647_2_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram199_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram200_run box36647_2_gram200_left_eq box36647_2_gram200_right_eq box36647_2_gram201_checked box36647_2_gram202_checked

private def box36647_2_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram199_right.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
private def box36647_2_gram203_run0 : Option (Grid 11) := box36647_2_gram203_run0Rows.map Grid.ofRows
private theorem box36647_2_gram203_run0_eq : (box36647_2_gram199_right.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_2_gram203_run0 := by decide +kernel

private theorem box36647_2_gram203_run : box36647_2_gram199_right.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_2_gram203_run0 :=
  box36647_2_gram203_run0_eq

private def box36647_2_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram203_run0 0 0 4 5 (14746568900760) false).map Grid.toRows)
private def box36647_2_gram203_left : Option (Grid 11) := box36647_2_gram203_leftRows.map Grid.ofRows
private theorem box36647_2_gram203_left_eq : splitChild? row36647Orientation.signs box36647_2_gram203_run0 0 0 4 5 (14746568900760) false = box36647_2_gram203_left := by decide +kernel

private def box36647_2_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram203_run0 0 0 4 5 (14746568900760) true).map Grid.toRows)
private def box36647_2_gram203_right : Option (Grid 11) := box36647_2_gram203_rightRows.map Grid.ofRows
private theorem box36647_2_gram203_right_eq : splitChild? row36647Orientation.signs box36647_2_gram203_run0 0 0 4 5 (14746568900760) true = box36647_2_gram203_right := by decide +kernel

private def box36647_2_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram203_left.bind (run row36647Orientation.signs 4 0x426542a6a4654251))).map Grid.toRows)
private def box36647_2_gram204_run0 : Option (Grid 11) := box36647_2_gram204_run0Rows.map Grid.ofRows
private theorem box36647_2_gram204_run0_eq : (box36647_2_gram203_left.bind (run row36647Orientation.signs 4 0x426542a6a4654251)) = box36647_2_gram204_run0 := by decide +kernel

private theorem box36647_2_gram204_run : box36647_2_gram203_left.bind (run row36647Orientation.signs 4 0x426542a6a4654251) = box36647_2_gram204_run0 :=
  box36647_2_gram204_run0_eq

private def box36647_2_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram204_run0 0 0 4 6 (-121922627383144) false).map Grid.toRows)
private def box36647_2_gram204_left : Option (Grid 11) := box36647_2_gram204_leftRows.map Grid.ofRows
private theorem box36647_2_gram204_left_eq : splitChild? row36647Orientation.signs box36647_2_gram204_run0 0 0 4 6 (-121922627383144) false = box36647_2_gram204_left := by decide +kernel

private def box36647_2_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram204_run0 0 0 4 6 (-121922627383144) true).map Grid.toRows)
private def box36647_2_gram204_right : Option (Grid 11) := box36647_2_gram204_rightRows.map Grid.ofRows
private theorem box36647_2_gram204_right_eq : splitChild? row36647Orientation.signs box36647_2_gram204_run0 0 0 4 6 (-121922627383144) true = box36647_2_gram204_right := by decide +kernel

private theorem box36647_2_gram205_run : box36647_2_gram204_left.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram204_left :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram204_left

private def box36647_2_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram204_left 0 0 5 6 (182595846254938) false).map Grid.toRows)
private def box36647_2_gram205_left : Option (Grid 11) := box36647_2_gram205_leftRows.map Grid.ofRows
private theorem box36647_2_gram205_left_eq : splitChild? row36647Orientation.signs box36647_2_gram204_left 0 0 5 6 (182595846254938) false = box36647_2_gram205_left := by decide +kernel

private def box36647_2_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram204_left 0 0 5 6 (182595846254938) true).map Grid.toRows)
private def box36647_2_gram205_right : Option (Grid 11) := box36647_2_gram205_rightRows.map Grid.ofRows
private theorem box36647_2_gram205_right_eq : splitChild? row36647Orientation.signs box36647_2_gram204_left 0 0 5 6 (182595846254938) true = box36647_2_gram205_right := by decide +kernel

private def box36647_2_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram205_left.bind (run row36647Orientation.signs 8 0x2154546221504210504240512150504240514265))).map Grid.toRows)
private def box36647_2_gram206_run0 : Option (Grid 11) := box36647_2_gram206_run0Rows.map Grid.ofRows
private theorem box36647_2_gram206_run0_eq : (box36647_2_gram205_left.bind (run row36647Orientation.signs 8 0x2154546221504210504240512150504240514265)) = box36647_2_gram206_run0 := by decide +kernel

private def box36647_2_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram206_run0.bind (run row36647Orientation.signs 2 0x21545462))).map Grid.toRows)
private def box36647_2_gram206_run8 : Option (Grid 11) := box36647_2_gram206_run8Rows.map Grid.ofRows
private theorem box36647_2_gram206_run8_eq : (box36647_2_gram206_run0.bind (run row36647Orientation.signs 2 0x21545462)) = box36647_2_gram206_run8 := by decide +kernel

private theorem box36647_2_gram206_run : box36647_2_gram205_left.bind (run row36647Orientation.signs 10 0x2154546221504210504240512150504240514265) = box36647_2_gram206_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x2154546221504210504240512150504240514265 box36647_2_gram206_run0_eq (box36647_2_gram206_run8_eq)

def box36647_2_gram206 : Tree 11 := .close 10 0x2154546221504210504240512150504240514265
private theorem box36647_2_gram206_checked : box36647_2_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram205_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram206_run (by decide +kernel)

private def box36647_2_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram205_right.bind (run row36647Orientation.signs 8 0x526442106452402121504210504240512150504240514265))).map Grid.toRows)
private def box36647_2_gram207_run0 : Option (Grid 11) := box36647_2_gram207_run0Rows.map Grid.ofRows
private theorem box36647_2_gram207_run0_eq : (box36647_2_gram205_right.bind (run row36647Orientation.signs 8 0x526442106452402121504210504240512150504240514265)) = box36647_2_gram207_run0 := by decide +kernel

private def box36647_2_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram207_run0.bind (run row36647Orientation.signs 4 0x5264421064524021))).map Grid.toRows)
private def box36647_2_gram207_run8 : Option (Grid 11) := box36647_2_gram207_run8Rows.map Grid.ofRows
private theorem box36647_2_gram207_run8_eq : (box36647_2_gram207_run0.bind (run row36647Orientation.signs 4 0x5264421064524021)) = box36647_2_gram207_run8 := by decide +kernel

private theorem box36647_2_gram207_run : box36647_2_gram205_right.bind (run row36647Orientation.signs 12 0x526442106452402121504210504240512150504240514265) = box36647_2_gram207_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x526442106452402121504210504240512150504240514265 box36647_2_gram207_run0_eq (box36647_2_gram207_run8_eq)

def box36647_2_gram207 : Tree 11 := .close 12 0x526442106452402121504210504240512150504240514265
private theorem box36647_2_gram207_checked : box36647_2_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram205_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram207_run (by decide +kernel)

def box36647_2_gram205 : Tree 11 := .split 0 0x0 5 6 (182595846254938) box36647_2_gram206 box36647_2_gram207
private theorem box36647_2_gram205_checked : box36647_2_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram204_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram205_run box36647_2_gram205_left_eq box36647_2_gram205_right_eq box36647_2_gram206_checked box36647_2_gram207_checked

private def box36647_2_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram204_right.bind (run row36647Orientation.signs 3 0x654242515462))).map Grid.toRows)
private def box36647_2_gram208_run0 : Option (Grid 11) := box36647_2_gram208_run0Rows.map Grid.ofRows
private theorem box36647_2_gram208_run0_eq : (box36647_2_gram204_right.bind (run row36647Orientation.signs 3 0x654242515462)) = box36647_2_gram208_run0 := by decide +kernel

private theorem box36647_2_gram208_run : box36647_2_gram204_right.bind (run row36647Orientation.signs 3 0x654242515462) = box36647_2_gram208_run0 :=
  box36647_2_gram208_run0_eq

def box36647_2_gram208 : Tree 11 := .close 3 0x654242515462
private theorem box36647_2_gram208_checked : box36647_2_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram204_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram208_run (by decide +kernel)

def box36647_2_gram204 : Tree 11 := .split 4 0x426542a6a4654251 4 6 (-121922627383144) box36647_2_gram205 box36647_2_gram208
private theorem box36647_2_gram204_checked : box36647_2_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram203_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram204_run box36647_2_gram204_left_eq box36647_2_gram204_right_eq box36647_2_gram205_checked box36647_2_gram208_checked

private def box36647_2_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram203_right.bind (run row36647Orientation.signs 5 0x6542426542a6a4654251))).map Grid.toRows)
private def box36647_2_gram209_run0 : Option (Grid 11) := box36647_2_gram209_run0Rows.map Grid.ofRows
private theorem box36647_2_gram209_run0_eq : (box36647_2_gram203_right.bind (run row36647Orientation.signs 5 0x6542426542a6a4654251)) = box36647_2_gram209_run0 := by decide +kernel

private theorem box36647_2_gram209_run : box36647_2_gram203_right.bind (run row36647Orientation.signs 5 0x6542426542a6a4654251) = box36647_2_gram209_run0 :=
  box36647_2_gram209_run0_eq

def box36647_2_gram209 : Tree 11 := .close 5 0x6542426542a6a4654251
private theorem box36647_2_gram209_checked : box36647_2_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram203_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram209_run (by decide +kernel)

def box36647_2_gram203 : Tree 11 := .split 2 0x21a5a265 4 5 (14746568900760) box36647_2_gram204 box36647_2_gram209
private theorem box36647_2_gram203_checked : box36647_2_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram199_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram203_run box36647_2_gram203_left_eq box36647_2_gram203_right_eq box36647_2_gram204_checked box36647_2_gram209_checked

def box36647_2_gram199 : Tree 11 := .split 0 0x0 5 6 (169684363381540) box36647_2_gram200 box36647_2_gram203
theorem box36647_2_gram199_checked : box36647_2_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram139_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram199_run box36647_2_gram199_left_eq box36647_2_gram199_right_eq box36647_2_gram200_checked box36647_2_gram203_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
