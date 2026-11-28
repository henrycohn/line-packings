module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box09.Bounds

/-! # Gram checks for row 26397 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_9_gram58_run : box26397_9_gram22_right.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram22_right :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram22_right

private def box26397_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram22_right 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box26397_9_gram58_left : Option (Grid 12) := box26397_9_gram58_leftRows.map Grid.ofRows
private theorem box26397_9_gram58_left_eq : splitChild? row26397Orientation.signs box26397_9_gram22_right 0 0 4 7 (-69358615698396) false = box26397_9_gram58_left := by decide +kernel

private def box26397_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram22_right 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box26397_9_gram58_right : Option (Grid 12) := box26397_9_gram58_rightRows.map Grid.ofRows
private theorem box26397_9_gram58_right_eq : splitChild? row26397Orientation.signs box26397_9_gram22_right 0 0 4 7 (-69358615698396) true = box26397_9_gram58_right := by decide +kernel

private theorem box26397_9_gram59_run : box26397_9_gram58_left.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram58_left :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram58_left

private def box26397_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram58_left 0 0 2 4 (-65099125208745) false).map Grid.toRows)
private def box26397_9_gram59_left : Option (Grid 12) := box26397_9_gram59_leftRows.map Grid.ofRows
private theorem box26397_9_gram59_left_eq : splitChild? row26397Orientation.signs box26397_9_gram58_left 0 0 2 4 (-65099125208745) false = box26397_9_gram59_left := by decide +kernel

private def box26397_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram58_left 0 0 2 4 (-65099125208745) true).map Grid.toRows)
private def box26397_9_gram59_right : Option (Grid 12) := box26397_9_gram59_rightRows.map Grid.ofRows
private theorem box26397_9_gram59_right_eq : splitChild? row26397Orientation.signs box26397_9_gram58_left 0 0 2 4 (-65099125208745) true = box26397_9_gram59_right := by decide +kernel

private theorem box26397_9_gram60_run : box26397_9_gram59_left.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram59_left :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram59_left

private def box26397_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram59_left 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box26397_9_gram60_left : Option (Grid 12) := box26397_9_gram60_leftRows.map Grid.ofRows
private theorem box26397_9_gram60_left_eq : splitChild? row26397Orientation.signs box26397_9_gram59_left 0 0 4 7 (-92379220116637) false = box26397_9_gram60_left := by decide +kernel

private def box26397_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram59_left 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box26397_9_gram60_right : Option (Grid 12) := box26397_9_gram60_rightRows.map Grid.ofRows
private theorem box26397_9_gram60_right_eq : splitChild? row26397Orientation.signs box26397_9_gram59_left 0 0 4 7 (-92379220116637) true = box26397_9_gram60_right := by decide +kernel

private def box26397_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram60_left.bind (run row26397Orientation.signs 4 0x9164967492747642))).map Grid.toRows)
private def box26397_9_gram61_run0 : Option (Grid 12) := box26397_9_gram61_run0Rows.map Grid.ofRows
private theorem box26397_9_gram61_run0_eq : (box26397_9_gram60_left.bind (run row26397Orientation.signs 4 0x9164967492747642)) = box26397_9_gram61_run0 := by decide +kernel

private theorem box26397_9_gram61_run : box26397_9_gram60_left.bind (run row26397Orientation.signs 4 0x9164967492747642) = box26397_9_gram61_run0 :=
  box26397_9_gram61_run0_eq

private def box26397_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram61_run0 0 0 2 4 (-85989984382161) false).map Grid.toRows)
private def box26397_9_gram61_left : Option (Grid 12) := box26397_9_gram61_leftRows.map Grid.ofRows
private theorem box26397_9_gram61_left_eq : splitChild? row26397Orientation.signs box26397_9_gram61_run0 0 0 2 4 (-85989984382161) false = box26397_9_gram61_left := by decide +kernel

private def box26397_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram61_run0 0 0 2 4 (-85989984382161) true).map Grid.toRows)
private def box26397_9_gram61_right : Option (Grid 12) := box26397_9_gram61_rightRows.map Grid.ofRows
private theorem box26397_9_gram61_right_eq : splitChild? row26397Orientation.signs box26397_9_gram61_run0 0 0 2 4 (-85989984382161) true = box26397_9_gram61_right := by decide +kernel

private def box26397_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram61_left.bind (run row26397Orientation.signs 32 0x724074a9a4b8ba97b497b476b9a595a3ba427642a7329532a4328432827142315321b960b4602130712032107364a293b283a253634021303210b0845293a2838043b96260428432b4718471b261b0618231324071406140214071206310321021949164607290427042709496749274764290427042))).map Grid.toRows)
private def box26397_9_gram62_run0 : Option (Grid 12) := box26397_9_gram62_run0Rows.map Grid.ofRows
private theorem box26397_9_gram62_run0_eq : (box26397_9_gram61_left.bind (run row26397Orientation.signs 32 0x724074a9a4b8ba97b497b476b9a595a3ba427642a7329532a4328432827142315321b960b4602130712032107364a293b283a253634021303210b0845293a2838043b96260428432b4718471b261b0618231324071406140214071206310321021949164607290427042709496749274764290427042)) = box26397_9_gram62_run0 := by decide +kernel

private def box26397_9_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram62_run0.bind (run row26397Orientation.signs 27 0x724074a9a4b8ba97b497b476b9a595a3ba427642a7329532a4328432827142315321b960b4602130712032107364a293b283a2536340))).map Grid.toRows)
private def box26397_9_gram62_run32 : Option (Grid 12) := box26397_9_gram62_run32Rows.map Grid.ofRows
private theorem box26397_9_gram62_run32_eq : (box26397_9_gram62_run0.bind (run row26397Orientation.signs 27 0x724074a9a4b8ba97b497b476b9a595a3ba427642a7329532a4328432827142315321b960b4602130712032107364a293b283a2536340)) = box26397_9_gram62_run32 := by decide +kernel

private theorem box26397_9_gram62_run : box26397_9_gram61_left.bind (run row26397Orientation.signs 59 0x724074a9a4b8ba97b497b476b9a595a3ba427642a7329532a4328432827142315321b960b4602130712032107364a293b283a253634021303210b0845293a2838043b96260428432b4718471b261b0618231324071406140214071206310321021949164607290427042709496749274764290427042) = box26397_9_gram62_run32 :=
  run_from_eq row26397Orientation.signs 32 27 0x724074a9a4b8ba97b497b476b9a595a3ba427642a7329532a4328432827142315321b960b4602130712032107364a293b283a253634021303210b0845293a2838043b96260428432b4718471b261b0618231324071406140214071206310321021949164607290427042709496749274764290427042 box26397_9_gram62_run0_eq (box26397_9_gram62_run32_eq)

def box26397_9_gram62 : Tree 12 := .close 59 0x724074a9a4b8ba97b497b476b9a595a3ba427642a7329532a4328432827142315321b960b4602130712032107364a293b283a253634021303210b0845293a2838043b96260428432b4718471b261b0618231324071406140214071206310321021949164607290427042709496749274764290427042
private theorem box26397_9_gram62_checked : box26397_9_gram62.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram62_run (by decide +kernel)

private def box26397_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram61_right.bind (run row26397Orientation.signs 4 0x3120214021949274))).map Grid.toRows)
private def box26397_9_gram63_run0 : Option (Grid 12) := box26397_9_gram63_run0Rows.map Grid.ofRows
private theorem box26397_9_gram63_run0_eq : (box26397_9_gram61_right.bind (run row26397Orientation.signs 4 0x3120214021949274)) = box26397_9_gram63_run0 := by decide +kernel

private theorem box26397_9_gram63_run : box26397_9_gram61_right.bind (run row26397Orientation.signs 4 0x3120214021949274) = box26397_9_gram63_run0 :=
  box26397_9_gram63_run0_eq

def box26397_9_gram63 : Tree 12 := .close 4 0x3120214021949274
private theorem box26397_9_gram63_checked : box26397_9_gram63.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram63_run (by decide +kernel)

def box26397_9_gram61 : Tree 12 := .split 4 0x9164967492747642 2 4 (-85989984382161) box26397_9_gram62 box26397_9_gram63
private theorem box26397_9_gram61_checked : box26397_9_gram61.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram61_run box26397_9_gram61_left_eq box26397_9_gram61_right_eq box26397_9_gram62_checked box26397_9_gram63_checked

private def box26397_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram60_right.bind (run row26397Orientation.signs 4 0x6094967492747642))).map Grid.toRows)
private def box26397_9_gram64_run0 : Option (Grid 12) := box26397_9_gram64_run0Rows.map Grid.ofRows
private theorem box26397_9_gram64_run0_eq : (box26397_9_gram60_right.bind (run row26397Orientation.signs 4 0x6094967492747642)) = box26397_9_gram64_run0 := by decide +kernel

private theorem box26397_9_gram64_run : box26397_9_gram60_right.bind (run row26397Orientation.signs 4 0x6094967492747642) = box26397_9_gram64_run0 :=
  box26397_9_gram64_run0_eq

private def box26397_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram64_run0 0 0 2 4 (-85989984382161) false).map Grid.toRows)
private def box26397_9_gram64_left : Option (Grid 12) := box26397_9_gram64_leftRows.map Grid.ofRows
private theorem box26397_9_gram64_left_eq : splitChild? row26397Orientation.signs box26397_9_gram64_run0 0 0 2 4 (-85989984382161) false = box26397_9_gram64_left := by decide +kernel

private def box26397_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram64_run0 0 0 2 4 (-85989984382161) true).map Grid.toRows)
private def box26397_9_gram64_right : Option (Grid 12) := box26397_9_gram64_rightRows.map Grid.ofRows
private theorem box26397_9_gram64_right_eq : splitChild? row26397Orientation.signs box26397_9_gram64_run0 0 0 2 4 (-85989984382161) true = box26397_9_gram64_right := by decide +kernel

private def box26397_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram64_left.bind (run row26397Orientation.signs 8 0x72407042706460929042967492747642))).map Grid.toRows)
private def box26397_9_gram65_run0 : Option (Grid 12) := box26397_9_gram65_run0Rows.map Grid.ofRows
private theorem box26397_9_gram65_run0_eq : (box26397_9_gram64_left.bind (run row26397Orientation.signs 8 0x72407042706460929042967492747642)) = box26397_9_gram65_run0 := by decide +kernel

private theorem box26397_9_gram65_run : box26397_9_gram64_left.bind (run row26397Orientation.signs 8 0x72407042706460929042967492747642) = box26397_9_gram65_run0 :=
  box26397_9_gram65_run0_eq

def box26397_9_gram65 : Tree 12 := .close 8 0x72407042706460929042967492747642
private theorem box26397_9_gram65_checked : box26397_9_gram65.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram64_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram65_run (by decide +kernel)

private def box26397_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram64_right.bind (run row26397Orientation.signs 5 0x90727062764290427042))).map Grid.toRows)
private def box26397_9_gram66_run0 : Option (Grid 12) := box26397_9_gram66_run0Rows.map Grid.ofRows
private theorem box26397_9_gram66_run0_eq : (box26397_9_gram64_right.bind (run row26397Orientation.signs 5 0x90727062764290427042)) = box26397_9_gram66_run0 := by decide +kernel

private theorem box26397_9_gram66_run : box26397_9_gram64_right.bind (run row26397Orientation.signs 5 0x90727062764290427042) = box26397_9_gram66_run0 :=
  box26397_9_gram66_run0_eq

def box26397_9_gram66 : Tree 12 := .close 5 0x90727062764290427042
private theorem box26397_9_gram66_checked : box26397_9_gram66.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram64_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram66_run (by decide +kernel)

def box26397_9_gram64 : Tree 12 := .split 4 0x6094967492747642 2 4 (-85989984382161) box26397_9_gram65 box26397_9_gram66
private theorem box26397_9_gram64_checked : box26397_9_gram64.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram64_run box26397_9_gram64_left_eq box26397_9_gram64_right_eq box26397_9_gram65_checked box26397_9_gram66_checked

def box26397_9_gram60 : Tree 12 := .split 0 0x0 4 7 (-92379220116637) box26397_9_gram61 box26397_9_gram64
private theorem box26397_9_gram60_checked : box26397_9_gram60.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram60_run box26397_9_gram60_left_eq box26397_9_gram60_right_eq box26397_9_gram61_checked box26397_9_gram64_checked

private theorem box26397_9_gram67_run : box26397_9_gram59_right.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram59_right :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram59_right

private def box26397_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram59_right 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box26397_9_gram67_left : Option (Grid 12) := box26397_9_gram67_leftRows.map Grid.ofRows
private theorem box26397_9_gram67_left_eq : splitChild? row26397Orientation.signs box26397_9_gram59_right 0 0 4 7 (-92379220116637) false = box26397_9_gram67_left := by decide +kernel

private def box26397_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram59_right 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box26397_9_gram67_right : Option (Grid 12) := box26397_9_gram67_rightRows.map Grid.ofRows
private theorem box26397_9_gram67_right_eq : splitChild? row26397Orientation.signs box26397_9_gram59_right 0 0 4 7 (-92379220116637) true = box26397_9_gram67_right := by decide +kernel

private def box26397_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram67_left.bind (run row26397Orientation.signs 10 0x7420709490626094906290429674927470627642))).map Grid.toRows)
private def box26397_9_gram68_run0 : Option (Grid 12) := box26397_9_gram68_run0Rows.map Grid.ofRows
private theorem box26397_9_gram68_run0_eq : (box26397_9_gram67_left.bind (run row26397Orientation.signs 10 0x7420709490626094906290429674927470627642)) = box26397_9_gram68_run0 := by decide +kernel

private theorem box26397_9_gram68_run : box26397_9_gram67_left.bind (run row26397Orientation.signs 10 0x7420709490626094906290429674927470627642) = box26397_9_gram68_run0 :=
  box26397_9_gram68_run0_eq

def box26397_9_gram68 : Tree 12 := .close 10 0x7420709490626094906290429674927470627642
private theorem box26397_9_gram68_checked : box26397_9_gram68.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram67_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram68_run (by decide +kernel)

private def box26397_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram67_right.bind (run row26397Orientation.signs 10 0x4072704270323240329090629042967492747642))).map Grid.toRows)
private def box26397_9_gram69_run0 : Option (Grid 12) := box26397_9_gram69_run0Rows.map Grid.ofRows
private theorem box26397_9_gram69_run0_eq : (box26397_9_gram67_right.bind (run row26397Orientation.signs 10 0x4072704270323240329090629042967492747642)) = box26397_9_gram69_run0 := by decide +kernel

private theorem box26397_9_gram69_run : box26397_9_gram67_right.bind (run row26397Orientation.signs 10 0x4072704270323240329090629042967492747642) = box26397_9_gram69_run0 :=
  box26397_9_gram69_run0_eq

def box26397_9_gram69 : Tree 12 := .close 10 0x4072704270323240329090629042967492747642
private theorem box26397_9_gram69_checked : box26397_9_gram69.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram67_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram69_run (by decide +kernel)

def box26397_9_gram67 : Tree 12 := .split 0 0x0 4 7 (-92379220116637) box26397_9_gram68 box26397_9_gram69
private theorem box26397_9_gram67_checked : box26397_9_gram67.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram67_run box26397_9_gram67_left_eq box26397_9_gram67_right_eq box26397_9_gram68_checked box26397_9_gram69_checked

def box26397_9_gram59 : Tree 12 := .split 0 0x0 2 4 (-65099125208745) box26397_9_gram60 box26397_9_gram67
private theorem box26397_9_gram59_checked : box26397_9_gram59.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram59_run box26397_9_gram59_left_eq box26397_9_gram59_right_eq box26397_9_gram60_checked box26397_9_gram67_checked

private theorem box26397_9_gram70_run : box26397_9_gram58_right.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram58_right :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram58_right

private def box26397_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram58_right 0 0 2 4 (-65099125208745) false).map Grid.toRows)
private def box26397_9_gram70_left : Option (Grid 12) := box26397_9_gram70_leftRows.map Grid.ofRows
private theorem box26397_9_gram70_left_eq : splitChild? row26397Orientation.signs box26397_9_gram58_right 0 0 2 4 (-65099125208745) false = box26397_9_gram70_left := by decide +kernel

private def box26397_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram58_right 0 0 2 4 (-65099125208745) true).map Grid.toRows)
private def box26397_9_gram70_right : Option (Grid 12) := box26397_9_gram70_rightRows.map Grid.ofRows
private theorem box26397_9_gram70_right_eq : splitChild? row26397Orientation.signs box26397_9_gram58_right 0 0 2 4 (-65099125208745) true = box26397_9_gram70_right := by decide +kernel

private theorem box26397_9_gram71_run : box26397_9_gram70_left.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram70_left :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram70_left

private def box26397_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram70_left 0 0 4 7 (-46338011280155) false).map Grid.toRows)
private def box26397_9_gram71_left : Option (Grid 12) := box26397_9_gram71_leftRows.map Grid.ofRows
private theorem box26397_9_gram71_left_eq : splitChild? row26397Orientation.signs box26397_9_gram70_left 0 0 4 7 (-46338011280155) false = box26397_9_gram71_left := by decide +kernel

private def box26397_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram70_left 0 0 4 7 (-46338011280155) true).map Grid.toRows)
private def box26397_9_gram71_right : Option (Grid 12) := box26397_9_gram71_rightRows.map Grid.ofRows
private theorem box26397_9_gram71_right_eq : splitChild? row26397Orientation.signs box26397_9_gram70_left 0 0 4 7 (-46338011280155) true = box26397_9_gram71_right := by decide +kernel

private def box26397_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram71_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_9_gram72_run0 : Option (Grid 12) := box26397_9_gram72_run0Rows.map Grid.ofRows
private theorem box26397_9_gram72_run0_eq : (box26397_9_gram71_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_9_gram72_run0 := by decide +kernel

private theorem box26397_9_gram72_run : box26397_9_gram71_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_9_gram72_run0 :=
  box26397_9_gram72_run0_eq

private def box26397_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram72_run0 0 0 2 4 (-85989984382161) false).map Grid.toRows)
private def box26397_9_gram72_left : Option (Grid 12) := box26397_9_gram72_leftRows.map Grid.ofRows
private theorem box26397_9_gram72_left_eq : splitChild? row26397Orientation.signs box26397_9_gram72_run0 0 0 2 4 (-85989984382161) false = box26397_9_gram72_left := by decide +kernel

private def box26397_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram72_run0 0 0 2 4 (-85989984382161) true).map Grid.toRows)
private def box26397_9_gram72_right : Option (Grid 12) := box26397_9_gram72_rightRows.map Grid.ofRows
private theorem box26397_9_gram72_right_eq : splitChild? row26397Orientation.signs box26397_9_gram72_run0 0 0 2 4 (-85989984382161) true = box26397_9_gram72_right := by decide +kernel

private def box26397_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram72_left.bind (run row26397Orientation.signs 4 0x4097709490727042))).map Grid.toRows)
private def box26397_9_gram73_run0 : Option (Grid 12) := box26397_9_gram73_run0Rows.map Grid.ofRows
private theorem box26397_9_gram73_run0_eq : (box26397_9_gram72_left.bind (run row26397Orientation.signs 4 0x4097709490727042)) = box26397_9_gram73_run0 := by decide +kernel

private theorem box26397_9_gram73_run : box26397_9_gram72_left.bind (run row26397Orientation.signs 4 0x4097709490727042) = box26397_9_gram73_run0 :=
  box26397_9_gram73_run0_eq

def box26397_9_gram73 : Tree 12 := .close 4 0x4097709490727042
private theorem box26397_9_gram73_checked : box26397_9_gram73.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram72_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram73_run (by decide +kernel)

private def box26397_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram72_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_9_gram74_run0 : Option (Grid 12) := box26397_9_gram74_run0Rows.map Grid.ofRows
private theorem box26397_9_gram74_run0_eq : (box26397_9_gram72_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_9_gram74_run0 := by decide +kernel

private theorem box26397_9_gram74_run : box26397_9_gram72_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_9_gram74_run0 :=
  box26397_9_gram74_run0_eq

def box26397_9_gram74 : Tree 12 := .close 3 0x907490727042
private theorem box26397_9_gram74_checked : box26397_9_gram74.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram72_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram74_run (by decide +kernel)

def box26397_9_gram72 : Tree 12 := .split 1 0x9274 2 4 (-85989984382161) box26397_9_gram73 box26397_9_gram74
private theorem box26397_9_gram72_checked : box26397_9_gram72.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram71_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram72_run box26397_9_gram72_left_eq box26397_9_gram72_right_eq box26397_9_gram73_checked box26397_9_gram74_checked

private def box26397_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram71_right.bind (run row26397Orientation.signs 9 0x217460747140713075a9a793734076427042))).map Grid.toRows)
private def box26397_9_gram75_run0 : Option (Grid 12) := box26397_9_gram75_run0Rows.map Grid.ofRows
private theorem box26397_9_gram75_run0_eq : (box26397_9_gram71_right.bind (run row26397Orientation.signs 9 0x217460747140713075a9a793734076427042)) = box26397_9_gram75_run0 := by decide +kernel

private theorem box26397_9_gram75_run : box26397_9_gram71_right.bind (run row26397Orientation.signs 9 0x217460747140713075a9a793734076427042) = box26397_9_gram75_run0 :=
  box26397_9_gram75_run0_eq

private def box26397_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram75_run0 0 0 2 4 (-85989984382161) false).map Grid.toRows)
private def box26397_9_gram75_left : Option (Grid 12) := box26397_9_gram75_leftRows.map Grid.ofRows
private theorem box26397_9_gram75_left_eq : splitChild? row26397Orientation.signs box26397_9_gram75_run0 0 0 2 4 (-85989984382161) false = box26397_9_gram75_left := by decide +kernel

private def box26397_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram75_run0 0 0 2 4 (-85989984382161) true).map Grid.toRows)
private def box26397_9_gram75_right : Option (Grid 12) := box26397_9_gram75_rightRows.map Grid.ofRows
private theorem box26397_9_gram75_right_eq : splitChild? row26397Orientation.signs box26397_9_gram75_run0 0 0 2 4 (-85989984382161) true = box26397_9_gram75_right := by decide +kernel

private def box26397_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram75_left.bind (run row26397Orientation.signs 21 0xb75475b3756365b1b78154717531b34073406340714071b8b187b476b176b076b0747642714270426042))).map Grid.toRows)
private def box26397_9_gram76_run0 : Option (Grid 12) := box26397_9_gram76_run0Rows.map Grid.ofRows
private theorem box26397_9_gram76_run0_eq : (box26397_9_gram75_left.bind (run row26397Orientation.signs 21 0xb75475b3756365b1b78154717531b34073406340714071b8b187b476b176b076b0747642714270426042)) = box26397_9_gram76_run0 := by decide +kernel

private theorem box26397_9_gram76_run : box26397_9_gram75_left.bind (run row26397Orientation.signs 21 0xb75475b3756365b1b78154717531b34073406340714071b8b187b476b176b076b0747642714270426042) = box26397_9_gram76_run0 :=
  box26397_9_gram76_run0_eq

def box26397_9_gram76 : Tree 12 := .close 21 0xb75475b3756365b1b78154717531b34073406340714071b8b187b476b176b076b0747642714270426042
private theorem box26397_9_gram76_checked : box26397_9_gram76.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram75_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram76_run (by decide +kernel)

private def box26397_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram75_right.bind (run row26397Orientation.signs 3 0x312032412140))).map Grid.toRows)
private def box26397_9_gram77_run0 : Option (Grid 12) := box26397_9_gram77_run0Rows.map Grid.ofRows
private theorem box26397_9_gram77_run0_eq : (box26397_9_gram75_right.bind (run row26397Orientation.signs 3 0x312032412140)) = box26397_9_gram77_run0 := by decide +kernel

private theorem box26397_9_gram77_run : box26397_9_gram75_right.bind (run row26397Orientation.signs 3 0x312032412140) = box26397_9_gram77_run0 :=
  box26397_9_gram77_run0_eq

def box26397_9_gram77 : Tree 12 := .close 3 0x312032412140
private theorem box26397_9_gram77_checked : box26397_9_gram77.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram77_run (by decide +kernel)

def box26397_9_gram75 : Tree 12 := .split 9 0x217460747140713075a9a793734076427042 2 4 (-85989984382161) box26397_9_gram76 box26397_9_gram77
private theorem box26397_9_gram75_checked : box26397_9_gram75.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram71_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram75_run box26397_9_gram75_left_eq box26397_9_gram75_right_eq box26397_9_gram76_checked box26397_9_gram77_checked

def box26397_9_gram71 : Tree 12 := .split 0 0x0 4 7 (-46338011280155) box26397_9_gram72 box26397_9_gram75
private theorem box26397_9_gram71_checked : box26397_9_gram71.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram71_run box26397_9_gram71_left_eq box26397_9_gram71_right_eq box26397_9_gram72_checked box26397_9_gram75_checked

private def box26397_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram70_right.bind (run row26397Orientation.signs 32 0xa097a7b5a0b5ba73a04390727042703292414231b3217321a4707540324021404230321075a9a0b591742174b0745074b781a7815471753132707340714071307320b08792747042))).map Grid.toRows)
private def box26397_9_gram78_run0 : Option (Grid 12) := box26397_9_gram78_run0Rows.map Grid.ofRows
private theorem box26397_9_gram78_run0_eq : (box26397_9_gram70_right.bind (run row26397Orientation.signs 32 0xa097a7b5a0b5ba73a04390727042703292414231b3217321a4707540324021404230321075a9a0b591742174b0745074b781a7815471753132707340714071307320b08792747042)) = box26397_9_gram78_run0 := by decide +kernel

private def box26397_9_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram78_run0.bind (run row26397Orientation.signs 4 0xa097a7b5a0b5ba73))).map Grid.toRows)
private def box26397_9_gram78_run32 : Option (Grid 12) := box26397_9_gram78_run32Rows.map Grid.ofRows
private theorem box26397_9_gram78_run32_eq : (box26397_9_gram78_run0.bind (run row26397Orientation.signs 4 0xa097a7b5a0b5ba73)) = box26397_9_gram78_run32 := by decide +kernel

private theorem box26397_9_gram78_run : box26397_9_gram70_right.bind (run row26397Orientation.signs 36 0xa097a7b5a0b5ba73a04390727042703292414231b3217321a4707540324021404230321075a9a0b591742174b0745074b781a7815471753132707340714071307320b08792747042) = box26397_9_gram78_run32 :=
  run_from_eq row26397Orientation.signs 32 4 0xa097a7b5a0b5ba73a04390727042703292414231b3217321a4707540324021404230321075a9a0b591742174b0745074b781a7815471753132707340714071307320b08792747042 box26397_9_gram78_run0_eq (box26397_9_gram78_run32_eq)

def box26397_9_gram78 : Tree 12 := .close 36 0xa097a7b5a0b5ba73a04390727042703292414231b3217321a4707540324021404230321075a9a0b591742174b0745074b781a7815471753132707340714071307320b08792747042
private theorem box26397_9_gram78_checked : box26397_9_gram78.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram70_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram78_run (by decide +kernel)

def box26397_9_gram70 : Tree 12 := .split 0 0x0 2 4 (-65099125208745) box26397_9_gram71 box26397_9_gram78
private theorem box26397_9_gram70_checked : box26397_9_gram70.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram58_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram70_run box26397_9_gram70_left_eq box26397_9_gram70_right_eq box26397_9_gram71_checked box26397_9_gram78_checked

def box26397_9_gram58 : Tree 12 := .split 0 0x0 4 7 (-69358615698396) box26397_9_gram59 box26397_9_gram70
theorem box26397_9_gram58_checked : box26397_9_gram58.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram58_run box26397_9_gram58_left_eq box26397_9_gram58_right_eq box26397_9_gram59_checked box26397_9_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
