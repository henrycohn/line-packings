module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30243 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30243_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30243Pattern row30243Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30243_8_start : Option (Grid 12) := box30243_8_startRows.map Grid.ofRows
private theorem box30243_8_start_eq : (some (angleStart row30243Pattern row30243Cuts (206743370393976, 207112806300908))) = box30243_8_start := by decide +kernel

private def box30243_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_start.bind (run row30243Orientation.signs 6 0x765361532153605343813180))).map Grid.toRows)
private def box30243_8_gram0_run0 : Option (Grid 12) := box30243_8_gram0_run0Rows.map Grid.ofRows
private theorem box30243_8_gram0_run0_eq : (box30243_8_start.bind (run row30243Orientation.signs 6 0x765361532153605343813180)) = box30243_8_gram0_run0 := by decide +kernel

private theorem box30243_8_gram0_run : box30243_8_start.bind (run row30243Orientation.signs 6 0x765361532153605343813180) = box30243_8_gram0_run0 :=
  box30243_8_gram0_run0_eq

private def box30243_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram0_run0 0 0 3 4 (61134146884544) false).map Grid.toRows)
private def box30243_8_gram0_left : Option (Grid 12) := box30243_8_gram0_leftRows.map Grid.ofRows
private theorem box30243_8_gram0_left_eq : splitChild? row30243Orientation.signs box30243_8_gram0_run0 0 0 3 4 (61134146884544) false = box30243_8_gram0_left := by decide +kernel

private def box30243_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram0_run0 0 0 3 4 (61134146884544) true).map Grid.toRows)
private def box30243_8_gram0_right : Option (Grid 12) := box30243_8_gram0_rightRows.map Grid.ofRows
private theorem box30243_8_gram0_right_eq : splitChild? row30243Orientation.signs box30243_8_gram0_run0 0 0 3 4 (61134146884544) true = box30243_8_gram0_right := by decide +kernel

private theorem box30243_8_gram1_run : box30243_8_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_8_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_8_gram0_left

private def box30243_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram0_left 0 0 3 4 (-11855182823638) false).map Grid.toRows)
private def box30243_8_gram1_left : Option (Grid 12) := box30243_8_gram1_leftRows.map Grid.ofRows
private theorem box30243_8_gram1_left_eq : splitChild? row30243Orientation.signs box30243_8_gram0_left 0 0 3 4 (-11855182823638) false = box30243_8_gram1_left := by decide +kernel

private def box30243_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram0_left 0 0 3 4 (-11855182823638) true).map Grid.toRows)
private def box30243_8_gram1_right : Option (Grid 12) := box30243_8_gram1_rightRows.map Grid.ofRows
private theorem box30243_8_gram1_right_eq : splitChild? row30243Orientation.signs box30243_8_gram0_left 0 0 3 4 (-11855182823638) true = box30243_8_gram1_right := by decide +kernel

private def box30243_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram1_left.bind (run row30243Orientation.signs 5 0x64303184548384534031))).map Grid.toRows)
private def box30243_8_gram2_run0 : Option (Grid 12) := box30243_8_gram2_run0Rows.map Grid.ofRows
private theorem box30243_8_gram2_run0_eq : (box30243_8_gram1_left.bind (run row30243Orientation.signs 5 0x64303184548384534031)) = box30243_8_gram2_run0 := by decide +kernel

private theorem box30243_8_gram2_run : box30243_8_gram1_left.bind (run row30243Orientation.signs 5 0x64303184548384534031) = box30243_8_gram2_run0 :=
  box30243_8_gram2_run0_eq

private def box30243_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram2_run0 0 0 1 3 (60174738905351) false).map Grid.toRows)
private def box30243_8_gram2_left : Option (Grid 12) := box30243_8_gram2_leftRows.map Grid.ofRows
private theorem box30243_8_gram2_left_eq : splitChild? row30243Orientation.signs box30243_8_gram2_run0 0 0 1 3 (60174738905351) false = box30243_8_gram2_left := by decide +kernel

private def box30243_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram2_run0 0 0 1 3 (60174738905351) true).map Grid.toRows)
private def box30243_8_gram2_right : Option (Grid 12) := box30243_8_gram2_rightRows.map Grid.ofRows
private theorem box30243_8_gram2_right_eq : splitChild? row30243Orientation.signs box30243_8_gram2_run0 0 0 1 3 (60174738905351) true = box30243_8_gram2_right := by decide +kernel

private def box30243_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram2_left.bind (run row30243Orientation.signs 32 0x3164615265316431215064a861a850626152a6818631653161206084654364a8a18454838453a68143818031217064bab49781757153a681648161a8a1847483718384538153543140316130))).map Grid.toRows)
private def box30243_8_gram3_run0 : Option (Grid 12) := box30243_8_gram3_run0Rows.map Grid.ofRows
private theorem box30243_8_gram3_run0_eq : (box30243_8_gram2_left.bind (run row30243Orientation.signs 32 0x3164615265316431215064a861a850626152a6818631653161206084654364a8a18454838453a68143818031217064bab49781757153a681648161a8a1847483718384538153543140316130)) = box30243_8_gram3_run0 := by decide +kernel

private def box30243_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram3_run0.bind (run row30243Orientation.signs 6 0x3164615265316431215064a8))).map Grid.toRows)
private def box30243_8_gram3_run32 : Option (Grid 12) := box30243_8_gram3_run32Rows.map Grid.ofRows
private theorem box30243_8_gram3_run32_eq : (box30243_8_gram3_run0.bind (run row30243Orientation.signs 6 0x3164615265316431215064a8)) = box30243_8_gram3_run32 := by decide +kernel

private theorem box30243_8_gram3_run : box30243_8_gram2_left.bind (run row30243Orientation.signs 38 0x3164615265316431215064a861a850626152a6818631653161206084654364a8a18454838453a68143818031217064bab49781757153a681648161a8a1847483718384538153543140316130) = box30243_8_gram3_run32 :=
  run_from_eq row30243Orientation.signs 32 6 0x3164615265316431215064a861a850626152a6818631653161206084654364a8a18454838453a68143818031217064bab49781757153a681648161a8a1847483718384538153543140316130 box30243_8_gram3_run0_eq (box30243_8_gram3_run32_eq)

def box30243_8_gram3 : Tree 12 := .close 38 0x3164615265316431215064a861a850626152a6818631653161206084654364a8a18454838453a68143818031217064bab49781757153a681648161a8a1847483718384538153543140316130
private theorem box30243_8_gram3_checked : box30243_8_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_8_gram3_run (by decide +kernel)

private def box30243_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram2_right.bind (run row30243Orientation.signs 9 0x86a4a68484536453a6814381653154316130))).map Grid.toRows)
private def box30243_8_gram4_run0 : Option (Grid 12) := box30243_8_gram4_run0Rows.map Grid.ofRows
private theorem box30243_8_gram4_run0_eq : (box30243_8_gram2_right.bind (run row30243Orientation.signs 9 0x86a4a68484536453a6814381653154316130)) = box30243_8_gram4_run0 := by decide +kernel

private theorem box30243_8_gram4_run : box30243_8_gram2_right.bind (run row30243Orientation.signs 9 0x86a4a68484536453a6814381653154316130) = box30243_8_gram4_run0 :=
  box30243_8_gram4_run0_eq

def box30243_8_gram4 : Tree 12 := .close 9 0x86a4a68484536453a6814381653154316130
private theorem box30243_8_gram4_checked : box30243_8_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram4_run (by decide +kernel)

def box30243_8_gram2 : Tree 12 := .split 5 0x64303184548384534031 1 3 (60174738905351) box30243_8_gram3 box30243_8_gram4
private theorem box30243_8_gram2_checked : box30243_8_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram2_run box30243_8_gram2_left_eq box30243_8_gram2_right_eq box30243_8_gram3_checked box30243_8_gram4_checked

private theorem box30243_8_gram5_run : box30243_8_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_8_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_8_gram1_right

private def box30243_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram1_right 0 0 1 3 (81456935212622) false).map Grid.toRows)
private def box30243_8_gram5_left : Option (Grid 12) := box30243_8_gram5_leftRows.map Grid.ofRows
private theorem box30243_8_gram5_left_eq : splitChild? row30243Orientation.signs box30243_8_gram1_right 0 0 1 3 (81456935212622) false = box30243_8_gram5_left := by decide +kernel

private def box30243_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram1_right 0 0 1 3 (81456935212622) true).map Grid.toRows)
private def box30243_8_gram5_right : Option (Grid 12) := box30243_8_gram5_rightRows.map Grid.ofRows
private theorem box30243_8_gram5_right_eq : splitChild? row30243Orientation.signs box30243_8_gram1_right 0 0 1 3 (81456935212622) true = box30243_8_gram5_right := by decide +kernel

private def box30243_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram5_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_8_gram6_run0 : Option (Grid 12) := box30243_8_gram6_run0Rows.map Grid.ofRows
private theorem box30243_8_gram6_run0_eq : (box30243_8_gram5_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_8_gram6_run0 := by decide +kernel

private theorem box30243_8_gram6_run : box30243_8_gram5_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_8_gram6_run0 :=
  box30243_8_gram6_run0_eq

private def box30243_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram6_run0 0 0 3 4 (24639482030453) false).map Grid.toRows)
private def box30243_8_gram6_left : Option (Grid 12) := box30243_8_gram6_leftRows.map Grid.ofRows
private theorem box30243_8_gram6_left_eq : splitChild? row30243Orientation.signs box30243_8_gram6_run0 0 0 3 4 (24639482030453) false = box30243_8_gram6_left := by decide +kernel

private def box30243_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram6_run0 0 0 3 4 (24639482030453) true).map Grid.toRows)
private def box30243_8_gram6_right : Option (Grid 12) := box30243_8_gram6_rightRows.map Grid.ofRows
private theorem box30243_8_gram6_right_eq : splitChild? row30243Orientation.signs box30243_8_gram6_run0 0 0 3 4 (24639482030453) true = box30243_8_gram6_right := by decide +kernel

private theorem box30243_8_gram7_run : box30243_8_gram6_left.bind (run row30243Orientation.signs 0 0x0) = box30243_8_gram6_left :=
  run_from_zero row30243Orientation.signs 0 box30243_8_gram6_left

private def box30243_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram6_left 0 0 1 3 (51843984805357) false).map Grid.toRows)
private def box30243_8_gram7_left : Option (Grid 12) := box30243_8_gram7_leftRows.map Grid.ofRows
private theorem box30243_8_gram7_left_eq : splitChild? row30243Orientation.signs box30243_8_gram6_left 0 0 1 3 (51843984805357) false = box30243_8_gram7_left := by decide +kernel

private def box30243_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram6_left 0 0 1 3 (51843984805357) true).map Grid.toRows)
private def box30243_8_gram7_right : Option (Grid 12) := box30243_8_gram7_rightRows.map Grid.ofRows
private theorem box30243_8_gram7_right_eq : splitChild? row30243Orientation.signs box30243_8_gram6_left 0 0 1 3 (51843984805357) true = box30243_8_gram7_right := by decide +kernel

private def box30243_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram7_left.bind (run row30243Orientation.signs 31 0x91439381914393819143938191439381914393819143938164baa681a184914393812170643061a8b497a18681759184a174845374537153543140316130))).map Grid.toRows)
private def box30243_8_gram8_run0 : Option (Grid 12) := box30243_8_gram8_run0Rows.map Grid.ofRows
private theorem box30243_8_gram8_run0_eq : (box30243_8_gram7_left.bind (run row30243Orientation.signs 31 0x91439381914393819143938191439381914393819143938164baa681a184914393812170643061a8b497a18681759184a174845374537153543140316130)) = box30243_8_gram8_run0 := by decide +kernel

private theorem box30243_8_gram8_run : box30243_8_gram7_left.bind (run row30243Orientation.signs 31 0x91439381914393819143938191439381914393819143938164baa681a184914393812170643061a8b497a18681759184a174845374537153543140316130) = box30243_8_gram8_run0 :=
  box30243_8_gram8_run0_eq

private def box30243_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram8_run0 0 0 3 4 (6392149603407) false).map Grid.toRows)
private def box30243_8_gram8_left : Option (Grid 12) := box30243_8_gram8_leftRows.map Grid.ofRows
private theorem box30243_8_gram8_left_eq : splitChild? row30243Orientation.signs box30243_8_gram8_run0 0 0 3 4 (6392149603407) false = box30243_8_gram8_left := by decide +kernel

private def box30243_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram8_run0 0 0 3 4 (6392149603407) true).map Grid.toRows)
private def box30243_8_gram8_right : Option (Grid 12) := box30243_8_gram8_rightRows.map Grid.ofRows
private theorem box30243_8_gram8_right_eq : splitChild? row30243Orientation.signs box30243_8_gram8_run0 0 0 3 4 (6392149603407) true = box30243_8_gram8_right := by decide +kernel

private def box30243_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram8_left.bind (run row30243Orientation.signs 22 0x6542421064a8428682654063864365436043605264314270612064a8a6848453605365435041643154314031))).map Grid.toRows)
private def box30243_8_gram9_run0 : Option (Grid 12) := box30243_8_gram9_run0Rows.map Grid.ofRows
private theorem box30243_8_gram9_run0_eq : (box30243_8_gram8_left.bind (run row30243Orientation.signs 22 0x6542421064a8428682654063864365436043605264314270612064a8a6848453605365435041643154314031)) = box30243_8_gram9_run0 := by decide +kernel

private theorem box30243_8_gram9_run : box30243_8_gram8_left.bind (run row30243Orientation.signs 22 0x6542421064a8428682654063864365436043605264314270612064a8a6848453605365435041643154314031) = box30243_8_gram9_run0 :=
  box30243_8_gram9_run0_eq

def box30243_8_gram9 : Tree 12 := .close 22 0x6542421064a8428682654063864365436043605264314270612064a8a6848453605365435041643154314031
private theorem box30243_8_gram9_checked : box30243_8_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box30243_8_gram9_run (by decide +kernel)

private def box30243_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram8_right.bind (run row30243Orientation.signs 32 0xa198a197a9b6a981a68196318631612096baa6b9a9b6a1869143604361526052a981a681968193819631863161a8a1866053654391436152938164ba65439143a6819381863164ba61a8b497a684a17484537453914350439381643154314031))).map Grid.toRows)
private def box30243_8_gram10_run0 : Option (Grid 12) := box30243_8_gram10_run0Rows.map Grid.ofRows
private theorem box30243_8_gram10_run0_eq : (box30243_8_gram8_right.bind (run row30243Orientation.signs 32 0xa198a197a9b6a981a68196318631612096baa6b9a9b6a1869143604361526052a981a681968193819631863161a8a1866053654391436152938164ba65439143a6819381863164ba61a8b497a684a17484537453914350439381643154314031)) = box30243_8_gram10_run0 := by decide +kernel

private def box30243_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram10_run0.bind (run row30243Orientation.signs 16 0xa198a197a9b6a981a68196318631612096baa6b9a9b6a1869143604361526052))).map Grid.toRows)
private def box30243_8_gram10_run32 : Option (Grid 12) := box30243_8_gram10_run32Rows.map Grid.ofRows
private theorem box30243_8_gram10_run32_eq : (box30243_8_gram10_run0.bind (run row30243Orientation.signs 16 0xa198a197a9b6a981a68196318631612096baa6b9a9b6a1869143604361526052)) = box30243_8_gram10_run32 := by decide +kernel

private theorem box30243_8_gram10_run : box30243_8_gram8_right.bind (run row30243Orientation.signs 48 0xa198a197a9b6a981a68196318631612096baa6b9a9b6a1869143604361526052a981a681968193819631863161a8a1866053654391436152938164ba65439143a6819381863164ba61a8b497a684a17484537453914350439381643154314031) = box30243_8_gram10_run32 :=
  run_from_eq row30243Orientation.signs 32 16 0xa198a197a9b6a981a68196318631612096baa6b9a9b6a1869143604361526052a981a681968193819631863161a8a1866053654391436152938164ba65439143a6819381863164ba61a8b497a684a17484537453914350439381643154314031 box30243_8_gram10_run0_eq (box30243_8_gram10_run32_eq)

def box30243_8_gram10 : Tree 12 := .close 48 0xa198a197a9b6a981a68196318631612096baa6b9a9b6a1869143604361526052a981a681968193819631863161a8a1866053654391436152938164ba65439143a6819381863164ba61a8b497a684a17484537453914350439381643154314031
private theorem box30243_8_gram10_checked : box30243_8_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram10_run (by decide +kernel)

def box30243_8_gram8 : Tree 12 := .split 31 0x91439381914393819143938191439381914393819143938164baa681a184914393812170643061a8b497a18681759184a174845374537153543140316130 3 4 (6392149603407) box30243_8_gram9 box30243_8_gram10
private theorem box30243_8_gram8_checked : box30243_8_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram8_run box30243_8_gram8_left_eq box30243_8_gram8_right_eq box30243_8_gram9_checked box30243_8_gram10_checked

private def box30243_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram7_right.bind (run row30243Orientation.signs 24 0x76a4765374a1a6817681653164316430613064ba61a8b497a186a184845374538153715360535043a681543140316130))).map Grid.toRows)
private def box30243_8_gram11_run0 : Option (Grid 12) := box30243_8_gram11_run0Rows.map Grid.ofRows
private theorem box30243_8_gram11_run0_eq : (box30243_8_gram7_right.bind (run row30243Orientation.signs 24 0x76a4765374a1a6817681653164316430613064ba61a8b497a186a184845374538153715360535043a681543140316130)) = box30243_8_gram11_run0 := by decide +kernel

private theorem box30243_8_gram11_run : box30243_8_gram7_right.bind (run row30243Orientation.signs 24 0x76a4765374a1a6817681653164316430613064ba61a8b497a186a184845374538153715360535043a681543140316130) = box30243_8_gram11_run0 :=
  box30243_8_gram11_run0_eq

def box30243_8_gram11 : Tree 12 := .close 24 0x76a4765374a1a6817681653164316430613064ba61a8b497a186a184845374538153715360535043a681543140316130
private theorem box30243_8_gram11_checked : box30243_8_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram11_run (by decide +kernel)

def box30243_8_gram7 : Tree 12 := .split 0 0x0 1 3 (51843984805357) box30243_8_gram8 box30243_8_gram11
private theorem box30243_8_gram7_checked : box30243_8_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram7_run box30243_8_gram7_left_eq box30243_8_gram7_right_eq box30243_8_gram8_checked box30243_8_gram11_checked

private theorem box30243_8_gram12_run : box30243_8_gram6_right.bind (run row30243Orientation.signs 0 0x0) = box30243_8_gram6_right :=
  run_from_zero row30243Orientation.signs 0 box30243_8_gram6_right

private def box30243_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram6_right 0 0 1 3 (51843984805357) false).map Grid.toRows)
private def box30243_8_gram12_left : Option (Grid 12) := box30243_8_gram12_leftRows.map Grid.ofRows
private theorem box30243_8_gram12_left_eq : splitChild? row30243Orientation.signs box30243_8_gram6_right 0 0 1 3 (51843984805357) false = box30243_8_gram12_left := by decide +kernel

private def box30243_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram6_right 0 0 1 3 (51843984805357) true).map Grid.toRows)
private def box30243_8_gram12_right : Option (Grid 12) := box30243_8_gram12_rightRows.map Grid.ofRows
private theorem box30243_8_gram12_right_eq : splitChild? row30243Orientation.signs box30243_8_gram6_right 0 0 1 3 (51843984805357) true = box30243_8_gram12_right := by decide +kernel

private def box30243_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram12_left.bind (run row30243Orientation.signs 5 0x64308175918471534031))).map Grid.toRows)
private def box30243_8_gram13_run0 : Option (Grid 12) := box30243_8_gram13_run0Rows.map Grid.ofRows
private theorem box30243_8_gram13_run0_eq : (box30243_8_gram12_left.bind (run row30243Orientation.signs 5 0x64308175918471534031)) = box30243_8_gram13_run0 := by decide +kernel

private theorem box30243_8_gram13_run : box30243_8_gram12_left.bind (run row30243Orientation.signs 5 0x64308175918471534031) = box30243_8_gram13_run0 :=
  box30243_8_gram13_run0_eq

private def box30243_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram13_run0 0 0 3 4 (42886814457498) false).map Grid.toRows)
private def box30243_8_gram13_left : Option (Grid 12) := box30243_8_gram13_leftRows.map Grid.ofRows
private theorem box30243_8_gram13_left_eq : splitChild? row30243Orientation.signs box30243_8_gram13_run0 0 0 3 4 (42886814457498) false = box30243_8_gram13_left := by decide +kernel

private def box30243_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram13_run0 0 0 3 4 (42886814457498) true).map Grid.toRows)
private def box30243_8_gram13_right : Option (Grid 12) := box30243_8_gram13_rightRows.map Grid.ofRows
private theorem box30243_8_gram13_right_eq : splitChild? row30243Orientation.signs box30243_8_gram13_run0 0 0 3 4 (42886814457498) true = box30243_8_gram13_right := by decide +kernel

private def box30243_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram13_left.bind (run row30243Orientation.signs 31 0x91439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a3549143938161a8a574a174a154745360539143504393815431))).map Grid.toRows)
private def box30243_8_gram14_run0 : Option (Grid 12) := box30243_8_gram14_run0Rows.map Grid.ofRows
private theorem box30243_8_gram14_run0_eq : (box30243_8_gram13_left.bind (run row30243Orientation.signs 31 0x91439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a3549143938161a8a574a174a154745360539143504393815431)) = box30243_8_gram14_run0 := by decide +kernel

private theorem box30243_8_gram14_run : box30243_8_gram13_left.bind (run row30243Orientation.signs 31 0x91439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a3549143938161a8a574a174a154745360539143504393815431) = box30243_8_gram14_run0 :=
  box30243_8_gram14_run0_eq

private def box30243_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram14_run0 0 0 1 3 (37037509601724) false).map Grid.toRows)
private def box30243_8_gram14_left : Option (Grid 12) := box30243_8_gram14_leftRows.map Grid.ofRows
private theorem box30243_8_gram14_left_eq : splitChild? row30243Orientation.signs box30243_8_gram14_run0 0 0 1 3 (37037509601724) false = box30243_8_gram14_left := by decide +kernel

private def box30243_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram14_run0 0 0 1 3 (37037509601724) true).map Grid.toRows)
private def box30243_8_gram14_right : Option (Grid 12) := box30243_8_gram14_rightRows.map Grid.ofRows
private theorem box30243_8_gram14_right_eq : splitChild? row30243Orientation.signs box30243_8_gram14_run0 0 0 1 3 (37037509601724) true = box30243_8_gram14_right := by decide +kernel

private def box30243_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram14_left.bind (run row30243Orientation.signs 28 0xa9b6a9739781a6819381a3419631863196baa6b961a8a9b68175a174a354a154a973a573745371539143a6819381a3419631863154316130))).map Grid.toRows)
private def box30243_8_gram15_run0 : Option (Grid 12) := box30243_8_gram15_run0Rows.map Grid.ofRows
private theorem box30243_8_gram15_run0_eq : (box30243_8_gram14_left.bind (run row30243Orientation.signs 28 0xa9b6a9739781a6819381a3419631863196baa6b961a8a9b68175a174a354a154a973a573745371539143a6819381a3419631863154316130)) = box30243_8_gram15_run0 := by decide +kernel

private theorem box30243_8_gram15_run : box30243_8_gram14_left.bind (run row30243Orientation.signs 28 0xa9b6a9739781a6819381a3419631863196baa6b961a8a9b68175a174a354a154a973a573745371539143a6819381a3419631863154316130) = box30243_8_gram15_run0 :=
  box30243_8_gram15_run0_eq

def box30243_8_gram15 : Tree 12 := .close 28 0xa9b6a9739781a6819381a3419631863196baa6b961a8a9b68175a174a354a154a973a573745371539143a6819381a3419631863154316130
private theorem box30243_8_gram15_checked : box30243_8_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box30243_8_gram15_run (by decide +kernel)

private def box30243_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram14_right.bind (run row30243Orientation.signs 24 0xa097a9b6a0869785a074a054a6739673a063706376537453764395439381908160816531643154319031803140316130))).map Grid.toRows)
private def box30243_8_gram16_run0 : Option (Grid 12) := box30243_8_gram16_run0Rows.map Grid.ofRows
private theorem box30243_8_gram16_run0_eq : (box30243_8_gram14_right.bind (run row30243Orientation.signs 24 0xa097a9b6a0869785a074a054a6739673a063706376537453764395439381908160816531643154319031803140316130)) = box30243_8_gram16_run0 := by decide +kernel

private theorem box30243_8_gram16_run : box30243_8_gram14_right.bind (run row30243Orientation.signs 24 0xa097a9b6a0869785a074a054a6739673a063706376537453764395439381908160816531643154319031803140316130) = box30243_8_gram16_run0 :=
  box30243_8_gram16_run0_eq

def box30243_8_gram16 : Tree 12 := .close 24 0xa097a9b6a0869785a074a054a6739673a063706376537453764395439381908160816531643154319031803140316130
private theorem box30243_8_gram16_checked : box30243_8_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram16_run (by decide +kernel)

def box30243_8_gram14 : Tree 12 := .split 31 0x91439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a3549143938161a8a574a174a154745360539143504393815431 1 3 (37037509601724) box30243_8_gram15 box30243_8_gram16
private theorem box30243_8_gram14_checked : box30243_8_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram14_run box30243_8_gram14_left_eq box30243_8_gram14_right_eq box30243_8_gram15_checked box30243_8_gram16_checked

private def box30243_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram13_right.bind (run row30243Orientation.signs 17 0x9381914393819143938191439381a354a574a1747453605391435043938154314031))).map Grid.toRows)
private def box30243_8_gram17_run0 : Option (Grid 12) := box30243_8_gram17_run0Rows.map Grid.ofRows
private theorem box30243_8_gram17_run0_eq : (box30243_8_gram13_right.bind (run row30243Orientation.signs 17 0x9381914393819143938191439381a354a574a1747453605391435043938154314031)) = box30243_8_gram17_run0 := by decide +kernel

private theorem box30243_8_gram17_run : box30243_8_gram13_right.bind (run row30243Orientation.signs 17 0x9381914393819143938191439381a354a574a1747453605391435043938154314031) = box30243_8_gram17_run0 :=
  box30243_8_gram17_run0_eq

private def box30243_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram17_run0 0 0 1 3 (37037509601724) false).map Grid.toRows)
private def box30243_8_gram17_left : Option (Grid 12) := box30243_8_gram17_leftRows.map Grid.ofRows
private theorem box30243_8_gram17_left_eq : splitChild? row30243Orientation.signs box30243_8_gram17_run0 0 0 1 3 (37037509601724) false = box30243_8_gram17_left := by decide +kernel

private def box30243_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram17_run0 0 0 1 3 (37037509601724) true).map Grid.toRows)
private def box30243_8_gram17_right : Option (Grid 12) := box30243_8_gram17_rightRows.map Grid.ofRows
private theorem box30243_8_gram17_right_eq : splitChild? row30243Orientation.signs box30243_8_gram17_run0 0 0 1 3 (37037509601724) true = box30243_8_gram17_right := by decide +kernel

private def box30243_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram17_left.bind (run row30243Orientation.signs 24 0x96baa6b9a9b6a974a9739781a68196318631a6b961a8a9b68175a174a973745371539143a6819381a341963154316130))).map Grid.toRows)
private def box30243_8_gram18_run0 : Option (Grid 12) := box30243_8_gram18_run0Rows.map Grid.ofRows
private theorem box30243_8_gram18_run0_eq : (box30243_8_gram17_left.bind (run row30243Orientation.signs 24 0x96baa6b9a9b6a974a9739781a68196318631a6b961a8a9b68175a174a973745371539143a6819381a341963154316130)) = box30243_8_gram18_run0 := by decide +kernel

private theorem box30243_8_gram18_run : box30243_8_gram17_left.bind (run row30243Orientation.signs 24 0x96baa6b9a9b6a974a9739781a68196318631a6b961a8a9b68175a174a973745371539143a6819381a341963154316130) = box30243_8_gram18_run0 :=
  box30243_8_gram18_run0_eq

def box30243_8_gram18 : Tree 12 := .close 24 0x96baa6b9a9b6a974a9739781a68196318631a6b961a8a9b68175a174a973745371539143a6819381a341963154316130
private theorem box30243_8_gram18_checked : box30243_8_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box30243_8_gram18_run (by decide +kernel)

private def box30243_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram17_right.bind (run row30243Orientation.signs 21 0x91a7a197a9b6a18697858175a174a6739673867376537153764395439143938195316531643154316130))).map Grid.toRows)
private def box30243_8_gram19_run0 : Option (Grid 12) := box30243_8_gram19_run0Rows.map Grid.ofRows
private theorem box30243_8_gram19_run0_eq : (box30243_8_gram17_right.bind (run row30243Orientation.signs 21 0x91a7a197a9b6a18697858175a174a6739673867376537153764395439143938195316531643154316130)) = box30243_8_gram19_run0 := by decide +kernel

private theorem box30243_8_gram19_run : box30243_8_gram17_right.bind (run row30243Orientation.signs 21 0x91a7a197a9b6a18697858175a174a6739673867376537153764395439143938195316531643154316130) = box30243_8_gram19_run0 :=
  box30243_8_gram19_run0_eq

def box30243_8_gram19 : Tree 12 := .close 21 0x91a7a197a9b6a18697858175a174a6739673867376537153764395439143938195316531643154316130
private theorem box30243_8_gram19_checked : box30243_8_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram19_run (by decide +kernel)

def box30243_8_gram17 : Tree 12 := .split 17 0x9381914393819143938191439381a354a574a1747453605391435043938154314031 1 3 (37037509601724) box30243_8_gram18 box30243_8_gram19
private theorem box30243_8_gram17_checked : box30243_8_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box30243_8_gram17_run box30243_8_gram17_left_eq box30243_8_gram17_right_eq box30243_8_gram18_checked box30243_8_gram19_checked

def box30243_8_gram13 : Tree 12 := .split 5 0x64308175918471534031 3 4 (42886814457498) box30243_8_gram14 box30243_8_gram17
private theorem box30243_8_gram13_checked : box30243_8_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram13_run box30243_8_gram13_left_eq box30243_8_gram13_right_eq box30243_8_gram14_checked box30243_8_gram17_checked

private def box30243_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram12_right.bind (run row30243Orientation.signs 32 0x3064406360434361643164baa6b9b4a9a9b6a673a9819681a341a18691a4a17486737653653174a0a970613040a7a186a086a673867370637653904360529381a08190816081a341a0416531803150316130a1867685817591848453745371536153605350436531543140316130))).map Grid.toRows)
private def box30243_8_gram20_run0 : Option (Grid 12) := box30243_8_gram20_run0Rows.map Grid.ofRows
private theorem box30243_8_gram20_run0_eq : (box30243_8_gram12_right.bind (run row30243Orientation.signs 32 0x3064406360434361643164baa6b9b4a9a9b6a673a9819681a341a18691a4a17486737653653174a0a970613040a7a186a086a673867370637653904360529381a08190816081a341a0416531803150316130a1867685817591848453745371536153605350436531543140316130)) = box30243_8_gram20_run0 := by decide +kernel

private def box30243_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram20_run0.bind (run row30243Orientation.signs 23 0x3064406360434361643164baa6b9b4a9a9b6a673a9819681a341a18691a4a17486737653653174a0a970613040a7))).map Grid.toRows)
private def box30243_8_gram20_run32 : Option (Grid 12) := box30243_8_gram20_run32Rows.map Grid.ofRows
private theorem box30243_8_gram20_run32_eq : (box30243_8_gram20_run0.bind (run row30243Orientation.signs 23 0x3064406360434361643164baa6b9b4a9a9b6a673a9819681a341a18691a4a17486737653653174a0a970613040a7)) = box30243_8_gram20_run32 := by decide +kernel

private theorem box30243_8_gram20_run : box30243_8_gram12_right.bind (run row30243Orientation.signs 55 0x3064406360434361643164baa6b9b4a9a9b6a673a9819681a341a18691a4a17486737653653174a0a970613040a7a186a086a673867370637653904360529381a08190816081a341a0416531803150316130a1867685817591848453745371536153605350436531543140316130) = box30243_8_gram20_run32 :=
  run_from_eq row30243Orientation.signs 32 23 0x3064406360434361643164baa6b9b4a9a9b6a673a9819681a341a18691a4a17486737653653174a0a970613040a7a186a086a673867370637653904360529381a08190816081a341a0416531803150316130a1867685817591848453745371536153605350436531543140316130 box30243_8_gram20_run0_eq (box30243_8_gram20_run32_eq)

def box30243_8_gram20 : Tree 12 := .close 55 0x3064406360434361643164baa6b9b4a9a9b6a673a9819681a341a18691a4a17486737653653174a0a970613040a7a186a086a673867370637653904360529381a08190816081a341a0416531803150316130a1867685817591848453745371536153605350436531543140316130
private theorem box30243_8_gram20_checked : box30243_8_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram20_run (by decide +kernel)

def box30243_8_gram12 : Tree 12 := .split 0 0x0 1 3 (51843984805357) box30243_8_gram13 box30243_8_gram20
private theorem box30243_8_gram12_checked : box30243_8_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box30243_8_gram12_run box30243_8_gram12_left_eq box30243_8_gram12_right_eq box30243_8_gram13_checked box30243_8_gram20_checked

def box30243_8_gram6 : Tree 12 := .split 1 0x7183 3 4 (24639482030453) box30243_8_gram7 box30243_8_gram12
private theorem box30243_8_gram6_checked : box30243_8_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram6_run box30243_8_gram6_left_eq box30243_8_gram6_right_eq box30243_8_gram7_checked box30243_8_gram12_checked

private def box30243_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram5_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210))).map Grid.toRows)
private def box30243_8_gram21_run0 : Option (Grid 12) := box30243_8_gram21_run0Rows.map Grid.ofRows
private theorem box30243_8_gram21_run0_eq : (box30243_8_gram5_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210)) = box30243_8_gram21_run0 := by decide +kernel

private theorem box30243_8_gram21_run : box30243_8_gram5_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210) = box30243_8_gram21_run0 :=
  box30243_8_gram21_run0_eq

def box30243_8_gram21 : Tree 12 := .close 10 0x5362653161303210316521536032653161303210
private theorem box30243_8_gram21_checked : box30243_8_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram21_run (by decide +kernel)

def box30243_8_gram5 : Tree 12 := .split 0 0x0 1 3 (81456935212622) box30243_8_gram6 box30243_8_gram21
private theorem box30243_8_gram5_checked : box30243_8_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_8_gram5_run box30243_8_gram5_left_eq box30243_8_gram5_right_eq box30243_8_gram6_checked box30243_8_gram21_checked

def box30243_8_gram1 : Tree 12 := .split 0 0x0 3 4 (-11855182823638) box30243_8_gram2 box30243_8_gram5
private theorem box30243_8_gram1_checked : box30243_8_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram1_run box30243_8_gram1_left_eq box30243_8_gram1_right_eq box30243_8_gram2_checked box30243_8_gram5_checked

private theorem box30243_8_gram22_run : box30243_8_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_8_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_8_gram0_right

private def box30243_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram0_right 0 0 3 4 (134123476592726) false).map Grid.toRows)
private def box30243_8_gram22_left : Option (Grid 12) := box30243_8_gram22_leftRows.map Grid.ofRows
private theorem box30243_8_gram22_left_eq : splitChild? row30243Orientation.signs box30243_8_gram0_right 0 0 3 4 (134123476592726) false = box30243_8_gram22_left := by decide +kernel

private def box30243_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram0_right 0 0 3 4 (134123476592726) true).map Grid.toRows)
private def box30243_8_gram22_right : Option (Grid 12) := box30243_8_gram22_rightRows.map Grid.ofRows
private theorem box30243_8_gram22_right_eq : splitChild? row30243Orientation.signs box30243_8_gram0_right 0 0 3 4 (134123476592726) true = box30243_8_gram22_right := by decide +kernel

private theorem box30243_8_gram23_run : box30243_8_gram22_left.bind (run row30243Orientation.signs 0 0x0) = box30243_8_gram22_left :=
  run_from_zero row30243Orientation.signs 0 box30243_8_gram22_left

private def box30243_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram22_left 0 0 1 3 (81456935212622) false).map Grid.toRows)
private def box30243_8_gram23_left : Option (Grid 12) := box30243_8_gram23_leftRows.map Grid.ofRows
private theorem box30243_8_gram23_left_eq : splitChild? row30243Orientation.signs box30243_8_gram22_left 0 0 1 3 (81456935212622) false = box30243_8_gram23_left := by decide +kernel

private def box30243_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram22_left 0 0 1 3 (81456935212622) true).map Grid.toRows)
private def box30243_8_gram23_right : Option (Grid 12) := box30243_8_gram23_rightRows.map Grid.ofRows
private theorem box30243_8_gram23_right_eq : splitChild? row30243Orientation.signs box30243_8_gram22_left 0 0 1 3 (81456935212622) true = box30243_8_gram23_right := by decide +kernel

private def box30243_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram23_left.bind (run row30243Orientation.signs 5 0x54717483817571537183))).map Grid.toRows)
private def box30243_8_gram24_run0 : Option (Grid 12) := box30243_8_gram24_run0Rows.map Grid.ofRows
private theorem box30243_8_gram24_run0_eq : (box30243_8_gram23_left.bind (run row30243Orientation.signs 5 0x54717483817571537183)) = box30243_8_gram24_run0 := by decide +kernel

private theorem box30243_8_gram24_run : box30243_8_gram23_left.bind (run row30243Orientation.signs 5 0x54717483817571537183) = box30243_8_gram24_run0 :=
  box30243_8_gram24_run0_eq

private def box30243_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram24_run0 0 0 3 4 (97628811738635) false).map Grid.toRows)
private def box30243_8_gram24_left : Option (Grid 12) := box30243_8_gram24_leftRows.map Grid.ofRows
private theorem box30243_8_gram24_left_eq : splitChild? row30243Orientation.signs box30243_8_gram24_run0 0 0 3 4 (97628811738635) false = box30243_8_gram24_left := by decide +kernel

private def box30243_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram24_run0 0 0 3 4 (97628811738635) true).map Grid.toRows)
private def box30243_8_gram24_right : Option (Grid 12) := box30243_8_gram24_rightRows.map Grid.ofRows
private theorem box30243_8_gram24_right_eq : splitChild? row30243Orientation.signs box30243_8_gram24_run0 0 0 3 4 (97628811738635) true = box30243_8_gram24_right := by decide +kernel

private theorem box30243_8_gram25_run : box30243_8_gram24_left.bind (run row30243Orientation.signs 0 0x0) = box30243_8_gram24_left :=
  run_from_zero row30243Orientation.signs 0 box30243_8_gram24_left

private def box30243_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram24_left 0 0 1 3 (51843984805357) false).map Grid.toRows)
private def box30243_8_gram25_left : Option (Grid 12) := box30243_8_gram25_leftRows.map Grid.ofRows
private theorem box30243_8_gram25_left_eq : splitChild? row30243Orientation.signs box30243_8_gram24_left 0 0 1 3 (51843984805357) false = box30243_8_gram25_left := by decide +kernel

private def box30243_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram24_left 0 0 1 3 (51843984805357) true).map Grid.toRows)
private def box30243_8_gram25_right : Option (Grid 12) := box30243_8_gram25_rightRows.map Grid.ofRows
private theorem box30243_8_gram25_right_eq : splitChild? row30243Orientation.signs box30243_8_gram24_left 0 0 1 3 (51843984805357) true = box30243_8_gram25_right := by decide +kernel

private def box30243_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram25_left.bind (run row30243Orientation.signs 15 0x914393819143938191439381914393819143817593848453715384314031))).map Grid.toRows)
private def box30243_8_gram26_run0 : Option (Grid 12) := box30243_8_gram26_run0Rows.map Grid.ofRows
private theorem box30243_8_gram26_run0_eq : (box30243_8_gram25_left.bind (run row30243Orientation.signs 15 0x914393819143938191439381914393819143817593848453715384314031)) = box30243_8_gram26_run0 := by decide +kernel

private theorem box30243_8_gram26_run : box30243_8_gram25_left.bind (run row30243Orientation.signs 15 0x914393819143938191439381914393819143817593848453715384314031) = box30243_8_gram26_run0 :=
  box30243_8_gram26_run0_eq

private def box30243_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram26_run0 0 0 3 4 (79381479311589) false).map Grid.toRows)
private def box30243_8_gram26_left : Option (Grid 12) := box30243_8_gram26_leftRows.map Grid.ofRows
private theorem box30243_8_gram26_left_eq : splitChild? row30243Orientation.signs box30243_8_gram26_run0 0 0 3 4 (79381479311589) false = box30243_8_gram26_left := by decide +kernel

private def box30243_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram26_run0 0 0 3 4 (79381479311589) true).map Grid.toRows)
private def box30243_8_gram26_right : Option (Grid 12) := box30243_8_gram26_rightRows.map Grid.ofRows
private theorem box30243_8_gram26_right_eq : splitChild? row30243Orientation.signs box30243_8_gram26_run0 0 0 3 4 (79381479311589) true = box30243_8_gram26_right := by decide +kernel

private def box30243_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram26_left.bind (run row30243Orientation.signs 9 0xa981a1747453605391435043543140316430))).map Grid.toRows)
private def box30243_8_gram27_run0 : Option (Grid 12) := box30243_8_gram27_run0Rows.map Grid.ofRows
private theorem box30243_8_gram27_run0_eq : (box30243_8_gram26_left.bind (run row30243Orientation.signs 9 0xa981a1747453605391435043543140316430)) = box30243_8_gram27_run0 := by decide +kernel

private theorem box30243_8_gram27_run : box30243_8_gram26_left.bind (run row30243Orientation.signs 9 0xa981a1747453605391435043543140316430) = box30243_8_gram27_run0 :=
  box30243_8_gram27_run0_eq

private def box30243_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram27_run0 0 0 1 3 (37037509601724) false).map Grid.toRows)
private def box30243_8_gram27_left : Option (Grid 12) := box30243_8_gram27_leftRows.map Grid.ofRows
private theorem box30243_8_gram27_left_eq : splitChild? row30243Orientation.signs box30243_8_gram27_run0 0 0 1 3 (37037509601724) false = box30243_8_gram27_left := by decide +kernel

private def box30243_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram27_run0 0 0 1 3 (37037509601724) true).map Grid.toRows)
private def box30243_8_gram27_right : Option (Grid 12) := box30243_8_gram27_rightRows.map Grid.ofRows
private theorem box30243_8_gram27_right_eq : splitChild? row30243Orientation.signs box30243_8_gram27_run0 0 0 1 3 (37037509601724) true = box30243_8_gram27_right := by decide +kernel

private def box30243_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram27_left.bind (run row30243Orientation.signs 27 0x9631613096baa6b961a8a9b6a1943194a9749783748391438491a981a6819381934196318175a1747453715391439381934154316130))).map Grid.toRows)
private def box30243_8_gram28_run0 : Option (Grid 12) := box30243_8_gram28_run0Rows.map Grid.ofRows
private theorem box30243_8_gram28_run0_eq : (box30243_8_gram27_left.bind (run row30243Orientation.signs 27 0x9631613096baa6b961a8a9b6a1943194a9749783748391438491a981a6819381934196318175a1747453715391439381934154316130)) = box30243_8_gram28_run0 := by decide +kernel

private theorem box30243_8_gram28_run : box30243_8_gram27_left.bind (run row30243Orientation.signs 27 0x9631613096baa6b961a8a9b6a1943194a9749783748391438491a981a6819381934196318175a1747453715391439381934154316130) = box30243_8_gram28_run0 :=
  box30243_8_gram28_run0_eq

def box30243_8_gram28 : Tree 12 := .close 27 0x9631613096baa6b961a8a9b6a1943194a9749783748391438491a981a6819381934196318175a1747453715391439381934154316130
private theorem box30243_8_gram28_checked : box30243_8_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box30243_8_gram28_run (by decide +kernel)

private def box30243_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram27_right.bind (run row30243Orientation.signs 28 0x76a47483765365438491a68165316431613064baa6b9b4a9a9b681756083967376537153615376439143a681938165316431543180316130))).map Grid.toRows)
private def box30243_8_gram29_run0 : Option (Grid 12) := box30243_8_gram29_run0Rows.map Grid.ofRows
private theorem box30243_8_gram29_run0_eq : (box30243_8_gram27_right.bind (run row30243Orientation.signs 28 0x76a47483765365438491a68165316431613064baa6b9b4a9a9b681756083967376537153615376439143a681938165316431543180316130)) = box30243_8_gram29_run0 := by decide +kernel

private theorem box30243_8_gram29_run : box30243_8_gram27_right.bind (run row30243Orientation.signs 28 0x76a47483765365438491a68165316431613064baa6b9b4a9a9b681756083967376537153615376439143a681938165316431543180316130) = box30243_8_gram29_run0 :=
  box30243_8_gram29_run0_eq

def box30243_8_gram29 : Tree 12 := .close 28 0x76a47483765365438491a68165316431613064baa6b9b4a9a9b681756083967376537153615376439143a681938165316431543180316130
private theorem box30243_8_gram29_checked : box30243_8_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram29_run (by decide +kernel)

def box30243_8_gram27 : Tree 12 := .split 9 0xa981a1747453605391435043543140316430 1 3 (37037509601724) box30243_8_gram28 box30243_8_gram29
private theorem box30243_8_gram27_checked : box30243_8_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram27_run box30243_8_gram27_left_eq box30243_8_gram27_right_eq box30243_8_gram28_checked box30243_8_gram29_checked

private def box30243_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram26_right.bind (run row30243Orientation.signs 32 0x81a6a8758175a894a594a194a97454939783958374838673a95376538453745371538491a681938193418631653154316130a6b9a9b68175a3943194a5749583748396737153615360537643914350438491a981a6819381934196316431543140316130978593853194a17495837483845374536053954391435043849193819341543140316430))).map Grid.toRows)
private def box30243_8_gram30_run0 : Option (Grid 12) := box30243_8_gram30_run0Rows.map Grid.ofRows
private theorem box30243_8_gram30_run0_eq : (box30243_8_gram26_right.bind (run row30243Orientation.signs 32 0x81a6a8758175a894a594a194a97454939783958374838673a95376538453745371538491a681938193418631653154316130a6b9a9b68175a3943194a5749583748396737153615360537643914350438491a981a6819381934196316431543140316130978593853194a17495837483845374536053954391435043849193819341543140316430)) = box30243_8_gram30_run0 := by decide +kernel

private def box30243_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram30_run0.bind (run row30243Orientation.signs 32 0x81a6a8758175a894a594a194a97454939783958374838673a95376538453745371538491a681938193418631653154316130a6b9a9b68175a3943194a57495837483967371536153))).map Grid.toRows)
private def box30243_8_gram30_run32 : Option (Grid 12) := box30243_8_gram30_run32Rows.map Grid.ofRows
private theorem box30243_8_gram30_run32_eq : (box30243_8_gram30_run0.bind (run row30243Orientation.signs 32 0x81a6a8758175a894a594a194a97454939783958374838673a95376538453745371538491a681938193418631653154316130a6b9a9b68175a3943194a57495837483967371536153)) = box30243_8_gram30_run32 := by decide +kernel

private def box30243_8_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram30_run32.bind (run row30243Orientation.signs 4 0x81a6a8758175a894))).map Grid.toRows)
private def box30243_8_gram30_run64 : Option (Grid 12) := box30243_8_gram30_run64Rows.map Grid.ofRows
private theorem box30243_8_gram30_run64_eq : (box30243_8_gram30_run32.bind (run row30243Orientation.signs 4 0x81a6a8758175a894)) = box30243_8_gram30_run64 := by decide +kernel

private theorem box30243_8_gram30_run : box30243_8_gram26_right.bind (run row30243Orientation.signs 68 0x81a6a8758175a894a594a194a97454939783958374838673a95376538453745371538491a681938193418631653154316130a6b9a9b68175a3943194a5749583748396737153615360537643914350438491a981a6819381934196316431543140316130978593853194a17495837483845374536053954391435043849193819341543140316430) = box30243_8_gram30_run64 :=
  run_from_eq row30243Orientation.signs 32 36 0x81a6a8758175a894a594a194a97454939783958374838673a95376538453745371538491a681938193418631653154316130a6b9a9b68175a3943194a5749583748396737153615360537643914350438491a981a6819381934196316431543140316130978593853194a17495837483845374536053954391435043849193819341543140316430 box30243_8_gram30_run0_eq (run_from_eq row30243Orientation.signs 32 4 0x81a6a8758175a894a594a194a97454939783958374838673a95376538453745371538491a681938193418631653154316130a6b9a9b68175a3943194a57495837483967371536153 box30243_8_gram30_run32_eq (box30243_8_gram30_run64_eq))

def box30243_8_gram30 : Tree 12 := .close 68 0x81a6a8758175a894a594a194a97454939783958374838673a95376538453745371538491a681938193418631653154316130a6b9a9b68175a3943194a5749583748396737153615360537643914350438491a981a6819381934196316431543140316130978593853194a17495837483845374536053954391435043849193819341543140316430
private theorem box30243_8_gram30_checked : box30243_8_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram30_run (by decide +kernel)

def box30243_8_gram26 : Tree 12 := .split 15 0x914393819143938191439381914393819143817593848453715384314031 3 4 (79381479311589) box30243_8_gram27 box30243_8_gram30
private theorem box30243_8_gram26_checked : box30243_8_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram26_run box30243_8_gram26_left_eq box30243_8_gram26_right_eq box30243_8_gram27_checked box30243_8_gram30_checked

private def box30243_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram25_right.bind (run row30243Orientation.signs 27 0x86b99681b861b1a8a186b194867376539143938165316130914360527681938150318175918484538153715360535043543140316130))).map Grid.toRows)
private def box30243_8_gram31_run0 : Option (Grid 12) := box30243_8_gram31_run0Rows.map Grid.ofRows
private theorem box30243_8_gram31_run0_eq : (box30243_8_gram25_right.bind (run row30243Orientation.signs 27 0x86b99681b861b1a8a186b194867376539143938165316130914360527681938150318175918484538153715360535043543140316130)) = box30243_8_gram31_run0 := by decide +kernel

private theorem box30243_8_gram31_run : box30243_8_gram25_right.bind (run row30243Orientation.signs 27 0x86b99681b861b1a8a186b194867376539143938165316130914360527681938150318175918484538153715360535043543140316130) = box30243_8_gram31_run0 :=
  box30243_8_gram31_run0_eq

def box30243_8_gram31 : Tree 12 := .close 27 0x86b99681b861b1a8a186b194867376539143938165316130914360527681938150318175918484538153715360535043543140316130
private theorem box30243_8_gram31_checked : box30243_8_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram31_run (by decide +kernel)

def box30243_8_gram25 : Tree 12 := .split 0 0x0 1 3 (51843984805357) box30243_8_gram26 box30243_8_gram31
private theorem box30243_8_gram25_checked : box30243_8_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram25_run box30243_8_gram25_left_eq box30243_8_gram25_right_eq box30243_8_gram26_checked box30243_8_gram31_checked

private def box30243_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram24_right.bind (run row30243Orientation.signs 3 0x918484538431))).map Grid.toRows)
private def box30243_8_gram32_run0 : Option (Grid 12) := box30243_8_gram32_run0Rows.map Grid.ofRows
private theorem box30243_8_gram32_run0_eq : (box30243_8_gram24_right.bind (run row30243Orientation.signs 3 0x918484538431)) = box30243_8_gram32_run0 := by decide +kernel

private theorem box30243_8_gram32_run : box30243_8_gram24_right.bind (run row30243Orientation.signs 3 0x918484538431) = box30243_8_gram32_run0 :=
  box30243_8_gram32_run0_eq

private def box30243_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram32_run0 0 0 1 3 (51843984805357) false).map Grid.toRows)
private def box30243_8_gram32_left : Option (Grid 12) := box30243_8_gram32_leftRows.map Grid.ofRows
private theorem box30243_8_gram32_left_eq : splitChild? row30243Orientation.signs box30243_8_gram32_run0 0 0 1 3 (51843984805357) false = box30243_8_gram32_left := by decide +kernel

private def box30243_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram32_run0 0 0 1 3 (51843984805357) true).map Grid.toRows)
private def box30243_8_gram32_right : Option (Grid 12) := box30243_8_gram32_rightRows.map Grid.ofRows
private theorem box30243_8_gram32_right_eq : splitChild? row30243Orientation.signs box30243_8_gram32_run0 0 0 1 3 (51843984805357) true = box30243_8_gram32_right := by decide +kernel

private def box30243_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram32_left.bind (run row30243Orientation.signs 15 0x319491839381934191439381934181759174745371539143938193415431))).map Grid.toRows)
private def box30243_8_gram33_run0 : Option (Grid 12) := box30243_8_gram33_run0Rows.map Grid.ofRows
private theorem box30243_8_gram33_run0_eq : (box30243_8_gram32_left.bind (run row30243Orientation.signs 15 0x319491839381934191439381934181759174745371539143938193415431)) = box30243_8_gram33_run0 := by decide +kernel

private theorem box30243_8_gram33_run : box30243_8_gram32_left.bind (run row30243Orientation.signs 15 0x319491839381934191439381934181759174745371539143938193415431) = box30243_8_gram33_run0 :=
  box30243_8_gram33_run0_eq

def box30243_8_gram33 : Tree 12 := .close 15 0x319491839381934191439381934181759174745371539143938193415431
private theorem box30243_8_gram33_checked : box30243_8_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box30243_8_gram33_run (by decide +kernel)

private def box30243_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram32_right.bind (run row30243Orientation.signs 26 0x86b99681b8616130b1a8b194867376539143605293819341653150317680613050878175a1749174608374537153615354318031))).map Grid.toRows)
private def box30243_8_gram34_run0 : Option (Grid 12) := box30243_8_gram34_run0Rows.map Grid.ofRows
private theorem box30243_8_gram34_run0_eq : (box30243_8_gram32_right.bind (run row30243Orientation.signs 26 0x86b99681b8616130b1a8b194867376539143605293819341653150317680613050878175a1749174608374537153615354318031)) = box30243_8_gram34_run0 := by decide +kernel

private theorem box30243_8_gram34_run : box30243_8_gram32_right.bind (run row30243Orientation.signs 26 0x86b99681b8616130b1a8b194867376539143605293819341653150317680613050878175a1749174608374537153615354318031) = box30243_8_gram34_run0 :=
  box30243_8_gram34_run0_eq

def box30243_8_gram34 : Tree 12 := .close 26 0x86b99681b8616130b1a8b194867376539143605293819341653150317680613050878175a1749174608374537153615354318031
private theorem box30243_8_gram34_checked : box30243_8_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram34_run (by decide +kernel)

def box30243_8_gram32 : Tree 12 := .split 3 0x918484538431 1 3 (51843984805357) box30243_8_gram33 box30243_8_gram34
private theorem box30243_8_gram32_checked : box30243_8_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box30243_8_gram32_run box30243_8_gram32_left_eq box30243_8_gram32_right_eq box30243_8_gram33_checked box30243_8_gram34_checked

def box30243_8_gram24 : Tree 12 := .split 5 0x54717483817571537183 3 4 (97628811738635) box30243_8_gram25 box30243_8_gram32
private theorem box30243_8_gram24_checked : box30243_8_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram24_run box30243_8_gram24_left_eq box30243_8_gram24_right_eq box30243_8_gram25_checked box30243_8_gram32_checked

private def box30243_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram23_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210))).map Grid.toRows)
private def box30243_8_gram35_run0 : Option (Grid 12) := box30243_8_gram35_run0Rows.map Grid.ofRows
private theorem box30243_8_gram35_run0_eq : (box30243_8_gram23_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210)) = box30243_8_gram35_run0 := by decide +kernel

private theorem box30243_8_gram35_run : box30243_8_gram23_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210) = box30243_8_gram35_run0 :=
  box30243_8_gram35_run0_eq

def box30243_8_gram35 : Tree 12 := .close 10 0x5362653161303210316521536032653161303210
private theorem box30243_8_gram35_checked : box30243_8_gram35.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram35_run (by decide +kernel)

def box30243_8_gram23 : Tree 12 := .split 0 0x0 1 3 (81456935212622) box30243_8_gram24 box30243_8_gram35
private theorem box30243_8_gram23_checked : box30243_8_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram23_run box30243_8_gram23_left_eq box30243_8_gram23_right_eq box30243_8_gram24_checked box30243_8_gram35_checked

private theorem box30243_8_gram36_run : box30243_8_gram22_right.bind (run row30243Orientation.signs 0 0x0) = box30243_8_gram22_right :=
  run_from_zero row30243Orientation.signs 0 box30243_8_gram22_right

private def box30243_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram22_right 0 0 1 3 (81456935212622) false).map Grid.toRows)
private def box30243_8_gram36_left : Option (Grid 12) := box30243_8_gram36_leftRows.map Grid.ofRows
private theorem box30243_8_gram36_left_eq : splitChild? row30243Orientation.signs box30243_8_gram22_right 0 0 1 3 (81456935212622) false = box30243_8_gram36_left := by decide +kernel

private def box30243_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram22_right 0 0 1 3 (81456935212622) true).map Grid.toRows)
private def box30243_8_gram36_right : Option (Grid 12) := box30243_8_gram36_rightRows.map Grid.ofRows
private theorem box30243_8_gram36_right_eq : splitChild? row30243Orientation.signs box30243_8_gram22_right 0 0 1 3 (81456935212622) true = box30243_8_gram36_right := by decide +kernel

private def box30243_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram36_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_8_gram37_run0 : Option (Grid 12) := box30243_8_gram37_run0Rows.map Grid.ofRows
private theorem box30243_8_gram37_run0_eq : (box30243_8_gram36_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_8_gram37_run0 := by decide +kernel

private theorem box30243_8_gram37_run : box30243_8_gram36_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_8_gram37_run0 :=
  box30243_8_gram37_run0_eq

private def box30243_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram37_run0 0 0 3 4 (170618141446817) false).map Grid.toRows)
private def box30243_8_gram37_left : Option (Grid 12) := box30243_8_gram37_leftRows.map Grid.ofRows
private theorem box30243_8_gram37_left_eq : splitChild? row30243Orientation.signs box30243_8_gram37_run0 0 0 3 4 (170618141446817) false = box30243_8_gram37_left := by decide +kernel

private def box30243_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram37_run0 0 0 3 4 (170618141446817) true).map Grid.toRows)
private def box30243_8_gram37_right : Option (Grid 12) := box30243_8_gram37_rightRows.map Grid.ofRows
private theorem box30243_8_gram37_right_eq : splitChild? row30243Orientation.signs box30243_8_gram37_run0 0 0 3 4 (170618141446817) true = box30243_8_gram37_right := by decide +kernel

private def box30243_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram37_left.bind (run row30243Orientation.signs 3 0x918474838431))).map Grid.toRows)
private def box30243_8_gram38_run0 : Option (Grid 12) := box30243_8_gram38_run0Rows.map Grid.ofRows
private theorem box30243_8_gram38_run0_eq : (box30243_8_gram37_left.bind (run row30243Orientation.signs 3 0x918474838431)) = box30243_8_gram38_run0 := by decide +kernel

private theorem box30243_8_gram38_run : box30243_8_gram37_left.bind (run row30243Orientation.signs 3 0x918474838431) = box30243_8_gram38_run0 :=
  box30243_8_gram38_run0_eq

private def box30243_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram38_run0 0 0 1 3 (51843984805357) false).map Grid.toRows)
private def box30243_8_gram38_left : Option (Grid 12) := box30243_8_gram38_leftRows.map Grid.ofRows
private theorem box30243_8_gram38_left_eq : splitChild? row30243Orientation.signs box30243_8_gram38_run0 0 0 1 3 (51843984805357) false = box30243_8_gram38_left := by decide +kernel

private def box30243_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_8_gram38_run0 0 0 1 3 (51843984805357) true).map Grid.toRows)
private def box30243_8_gram38_right : Option (Grid 12) := box30243_8_gram38_rightRows.map Grid.ofRows
private theorem box30243_8_gram38_right_eq : splitChild? row30243Orientation.signs box30243_8_gram38_run0 0 0 1 3 (51843984805357) true = box30243_8_gram38_right := by decide +kernel

private def box30243_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram38_left.bind (run row30243Orientation.signs 4 0x3194918393819341))).map Grid.toRows)
private def box30243_8_gram39_run0 : Option (Grid 12) := box30243_8_gram39_run0Rows.map Grid.ofRows
private theorem box30243_8_gram39_run0_eq : (box30243_8_gram38_left.bind (run row30243Orientation.signs 4 0x3194918393819341)) = box30243_8_gram39_run0 := by decide +kernel

private theorem box30243_8_gram39_run : box30243_8_gram38_left.bind (run row30243Orientation.signs 4 0x3194918393819341) = box30243_8_gram39_run0 :=
  box30243_8_gram39_run0_eq

def box30243_8_gram39 : Tree 12 := .close 4 0x3194918393819341
private theorem box30243_8_gram39_checked : box30243_8_gram39.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box30243_8_gram39_run (by decide +kernel)

private def box30243_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram38_right.bind (run row30243Orientation.signs 7 0x3194918393819341817591747153))).map Grid.toRows)
private def box30243_8_gram40_run0 : Option (Grid 12) := box30243_8_gram40_run0Rows.map Grid.ofRows
private theorem box30243_8_gram40_run0_eq : (box30243_8_gram38_right.bind (run row30243Orientation.signs 7 0x3194918393819341817591747153)) = box30243_8_gram40_run0 := by decide +kernel

private theorem box30243_8_gram40_run : box30243_8_gram38_right.bind (run row30243Orientation.signs 7 0x3194918393819341817591747153) = box30243_8_gram40_run0 :=
  box30243_8_gram40_run0_eq

def box30243_8_gram40 : Tree 12 := .close 7 0x3194918393819341817591747153
private theorem box30243_8_gram40_checked : box30243_8_gram40.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram40_run (by decide +kernel)

def box30243_8_gram38 : Tree 12 := .split 3 0x918474838431 1 3 (51843984805357) box30243_8_gram39 box30243_8_gram40
private theorem box30243_8_gram38_checked : box30243_8_gram38.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram38_run box30243_8_gram38_left_eq box30243_8_gram38_right_eq box30243_8_gram39_checked box30243_8_gram40_checked

private def box30243_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram37_right.bind (run row30243Orientation.signs 5 0x71547483547354717430))).map Grid.toRows)
private def box30243_8_gram41_run0 : Option (Grid 12) := box30243_8_gram41_run0Rows.map Grid.ofRows
private theorem box30243_8_gram41_run0_eq : (box30243_8_gram37_right.bind (run row30243Orientation.signs 5 0x71547483547354717430)) = box30243_8_gram41_run0 := by decide +kernel

private theorem box30243_8_gram41_run : box30243_8_gram37_right.bind (run row30243Orientation.signs 5 0x71547483547354717430) = box30243_8_gram41_run0 :=
  box30243_8_gram41_run0_eq

def box30243_8_gram41 : Tree 12 := .close 5 0x71547483547354717430
private theorem box30243_8_gram41_checked : box30243_8_gram41.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram41_run (by decide +kernel)

def box30243_8_gram37 : Tree 12 := .split 3 0x817571537183 3 4 (170618141446817) box30243_8_gram38 box30243_8_gram41
private theorem box30243_8_gram37_checked : box30243_8_gram37.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box30243_8_gram37_run box30243_8_gram37_left_eq box30243_8_gram37_right_eq box30243_8_gram38_checked box30243_8_gram41_checked

private def box30243_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_8_gram36_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210))).map Grid.toRows)
private def box30243_8_gram42_run0 : Option (Grid 12) := box30243_8_gram42_run0Rows.map Grid.ofRows
private theorem box30243_8_gram42_run0_eq : (box30243_8_gram36_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210)) = box30243_8_gram42_run0 := by decide +kernel

private theorem box30243_8_gram42_run : box30243_8_gram36_right.bind (run row30243Orientation.signs 10 0x5362653161303210316521536032653161303210) = box30243_8_gram42_run0 :=
  box30243_8_gram42_run0_eq

def box30243_8_gram42 : Tree 12 := .close 10 0x5362653161303210316521536032653161303210
private theorem box30243_8_gram42_checked : box30243_8_gram42.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box30243_8_gram42_run (by decide +kernel)

def box30243_8_gram36 : Tree 12 := .split 0 0x0 1 3 (81456935212622) box30243_8_gram37 box30243_8_gram42
private theorem box30243_8_gram36_checked : box30243_8_gram36.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box30243_8_gram36_run box30243_8_gram36_left_eq box30243_8_gram36_right_eq box30243_8_gram37_checked box30243_8_gram42_checked

def box30243_8_gram22 : Tree 12 := .split 0 0x0 3 4 (134123476592726) box30243_8_gram23 box30243_8_gram36
private theorem box30243_8_gram22_checked : box30243_8_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_8_gram22_run box30243_8_gram22_left_eq box30243_8_gram22_right_eq box30243_8_gram23_checked box30243_8_gram36_checked

def box30243_8_gram0 : Tree 12 := .split 6 0x765361532153605343813180 3 4 (61134146884544) box30243_8_gram1 box30243_8_gram22
private theorem box30243_8_gram0_checked : box30243_8_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_8_start = true :=
  Tree.checkToFrom_split_eq box30243_8_gram0_run box30243_8_gram0_left_eq box30243_8_gram0_right_eq box30243_8_gram1_checked box30243_8_gram22_checked

def box30243_8 : CoherenceTree 12 := .box box30243_8_gram0

theorem box30243_8_checked : box30243_8.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30243_8_gram0)
    box30243_8_start_eq box30243_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
