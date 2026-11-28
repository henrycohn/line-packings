module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.Bounds

/-! # Gram checks for row 22006 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22006_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram4_left.bind (run row22006Orientation.signs 1 0xb096))).map Grid.toRows)
private def box22006_11_gram5_run0 : Option (Grid 12) := box22006_11_gram5_run0Rows.map Grid.ofRows
private theorem box22006_11_gram5_run0_eq : (box22006_11_gram4_left.bind (run row22006Orientation.signs 1 0xb096)) = box22006_11_gram5_run0 := by decide +kernel

private theorem box22006_11_gram5_run : box22006_11_gram4_left.bind (run row22006Orientation.signs 1 0xb096) = box22006_11_gram5_run0 :=
  box22006_11_gram5_run0_eq

private def box22006_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram5_run0 0 0 7 11 (-93337617770343) false).map Grid.toRows)
private def box22006_11_gram5_left : Option (Grid 12) := box22006_11_gram5_leftRows.map Grid.ofRows
private theorem box22006_11_gram5_left_eq : splitChild? row22006Orientation.signs box22006_11_gram5_run0 0 0 7 11 (-93337617770343) false = box22006_11_gram5_left := by decide +kernel

private def box22006_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram5_run0 0 0 7 11 (-93337617770343) true).map Grid.toRows)
private def box22006_11_gram5_right : Option (Grid 12) := box22006_11_gram5_rightRows.map Grid.ofRows
private theorem box22006_11_gram5_right_eq : splitChild? row22006Orientation.signs box22006_11_gram5_run0 0 0 7 11 (-93337617770343) true = box22006_11_gram5_right := by decide +kernel

private def box22006_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram5_left.bind (run row22006Orientation.signs 7 0xb086b083b38773b8a8b786b7b397))).map Grid.toRows)
private def box22006_11_gram6_run0 : Option (Grid 12) := box22006_11_gram6_run0Rows.map Grid.ofRows
private theorem box22006_11_gram6_run0_eq : (box22006_11_gram5_left.bind (run row22006Orientation.signs 7 0xb086b083b38773b8a8b786b7b397)) = box22006_11_gram6_run0 := by decide +kernel

private theorem box22006_11_gram6_run : box22006_11_gram5_left.bind (run row22006Orientation.signs 7 0xb086b083b38773b8a8b786b7b397) = box22006_11_gram6_run0 :=
  box22006_11_gram6_run0_eq

private def box22006_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram6_run0 0 0 6 11 (44875592475654) false).map Grid.toRows)
private def box22006_11_gram6_left : Option (Grid 12) := box22006_11_gram6_leftRows.map Grid.ofRows
private theorem box22006_11_gram6_left_eq : splitChild? row22006Orientation.signs box22006_11_gram6_run0 0 0 6 11 (44875592475654) false = box22006_11_gram6_left := by decide +kernel

private def box22006_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram6_run0 0 0 6 11 (44875592475654) true).map Grid.toRows)
private def box22006_11_gram6_right : Option (Grid 12) := box22006_11_gram6_rightRows.map Grid.ofRows
private theorem box22006_11_gram6_right_eq : splitChild? row22006Orientation.signs box22006_11_gram6_run0 0 0 6 11 (44875592475654) true = box22006_11_gram6_right := by decide +kernel

private def box22006_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram6_left.bind (run row22006Orientation.signs 32 0xb62121303210b1962196b186618492a38421824021303210a3b886a784a774b691b621b6b196b18642766184a8649183b460846074baa6b784a798b684b674b6b086b46074baa6b886b792b680b6b096b086b276b460))).map Grid.toRows)
private def box22006_11_gram7_run0 : Option (Grid 12) := box22006_11_gram7_run0Rows.map Grid.ofRows
private theorem box22006_11_gram7_run0_eq : (box22006_11_gram6_left.bind (run row22006Orientation.signs 32 0xb62121303210b1962196b186618492a38421824021303210a3b886a784a774b691b621b6b196b18642766184a8649183b460846074baa6b784a798b684b674b6b086b46074baa6b886b792b680b6b096b086b276b460)) = box22006_11_gram7_run0 := by decide +kernel

private def box22006_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram7_run0.bind (run row22006Orientation.signs 11 0xb62121303210b1962196b186618492a3842182402130))).map Grid.toRows)
private def box22006_11_gram7_run32 : Option (Grid 12) := box22006_11_gram7_run32Rows.map Grid.ofRows
private theorem box22006_11_gram7_run32_eq : (box22006_11_gram7_run0.bind (run row22006Orientation.signs 11 0xb62121303210b1962196b186618492a3842182402130)) = box22006_11_gram7_run32 := by decide +kernel

private theorem box22006_11_gram7_run : box22006_11_gram6_left.bind (run row22006Orientation.signs 43 0xb62121303210b1962196b186618492a38421824021303210a3b886a784a774b691b621b6b196b18642766184a8649183b460846074baa6b784a798b684b674b6b086b46074baa6b886b792b680b6b096b086b276b460) = box22006_11_gram7_run32 :=
  run_from_eq row22006Orientation.signs 32 11 0xb62121303210b1962196b186618492a38421824021303210a3b886a784a774b691b621b6b196b18642766184a8649183b460846074baa6b784a798b684b674b6b086b46074baa6b886b792b680b6b096b086b276b460 box22006_11_gram7_run0_eq (box22006_11_gram7_run32_eq)

def box22006_11_gram7 : Tree 12 := .close 43 0xb62121303210b1962196b186618492a38421824021303210a3b886a784a774b691b621b6b196b18642766184a8649183b460846074baa6b784a798b684b674b6b086b46074baa6b886b792b680b6b096b086b276b460
private theorem box22006_11_gram7_checked : box22006_11_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box22006_11_gram7_run (by decide +kernel)

private def box22006_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram6_right.bind (run row22006Orientation.signs 25 0x84a774b62184824074bab460b0864276806484a774b674bab460846082b6b086806486a7a6b7a6b886b784a784b674b6b276))).map Grid.toRows)
private def box22006_11_gram8_run0 : Option (Grid 12) := box22006_11_gram8_run0Rows.map Grid.ofRows
private theorem box22006_11_gram8_run0_eq : (box22006_11_gram6_right.bind (run row22006Orientation.signs 25 0x84a774b62184824074bab460b0864276806484a774b674bab460846082b6b086806486a7a6b7a6b886b784a784b674b6b276)) = box22006_11_gram8_run0 := by decide +kernel

private theorem box22006_11_gram8_run : box22006_11_gram6_right.bind (run row22006Orientation.signs 25 0x84a774b62184824074bab460b0864276806484a774b674bab460846082b6b086806486a7a6b7a6b886b784a784b674b6b276) = box22006_11_gram8_run0 :=
  box22006_11_gram8_run0_eq

private def box22006_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram8_run0 0 0 7 11 (-104280172048346) false).map Grid.toRows)
private def box22006_11_gram8_left : Option (Grid 12) := box22006_11_gram8_leftRows.map Grid.ofRows
private theorem box22006_11_gram8_left_eq : splitChild? row22006Orientation.signs box22006_11_gram8_run0 0 0 7 11 (-104280172048346) false = box22006_11_gram8_left := by decide +kernel

private def box22006_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram8_run0 0 0 7 11 (-104280172048346) true).map Grid.toRows)
private def box22006_11_gram8_right : Option (Grid 12) := box22006_11_gram8_rightRows.map Grid.ofRows
private theorem box22006_11_gram8_right_eq : splitChild? row22006Orientation.signs box22006_11_gram8_run0 0 0 7 11 (-104280172048346) true = box22006_11_gram8_right := by decide +kernel

private def box22006_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram8_left.bind (run row22006Orientation.signs 19 0x4321213043103210218640864276618484a243a2824084ba74baa3b8a8b7b4a774b682b6b276))).map Grid.toRows)
private def box22006_11_gram9_run0 : Option (Grid 12) := box22006_11_gram9_run0Rows.map Grid.ofRows
private theorem box22006_11_gram9_run0_eq : (box22006_11_gram8_left.bind (run row22006Orientation.signs 19 0x4321213043103210218640864276618484a243a2824084ba74baa3b8a8b7b4a774b682b6b276)) = box22006_11_gram9_run0 := by decide +kernel

private theorem box22006_11_gram9_run : box22006_11_gram8_left.bind (run row22006Orientation.signs 19 0x4321213043103210218640864276618484a243a2824084ba74baa3b8a8b7b4a774b682b6b276) = box22006_11_gram9_run0 :=
  box22006_11_gram9_run0_eq

def box22006_11_gram9 : Tree 12 := .close 19 0x4321213043103210218640864276618484a243a2824084ba74baa3b8a8b7b4a774b682b6b276
private theorem box22006_11_gram9_checked : box22006_11_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box22006_11_gram9_run (by decide +kernel)

private def box22006_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram8_right.bind (run row22006Orientation.signs 32 0x71ba71b8b1a7a187b18671a461a47462a142a13271324231a1902130321086a774a6a27621a4a164a064908343a2a13221303210a3b8a8b798b7a6b798a7a397b387a08797b621b6b186b27642766184706421303210))).map Grid.toRows)
private def box22006_11_gram10_run0 : Option (Grid 12) := box22006_11_gram10_run0Rows.map Grid.ofRows
private theorem box22006_11_gram10_run0_eq : (box22006_11_gram8_right.bind (run row22006Orientation.signs 32 0x71ba71b8b1a7a187b18671a461a47462a142a13271324231a1902130321086a774a6a27621a4a164a064908343a2a13221303210a3b8a8b798b7a6b798a7a397b387a08797b621b6b186b27642766184706421303210)) = box22006_11_gram10_run0 := by decide +kernel

private def box22006_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram10_run0.bind (run row22006Orientation.signs 11 0x71ba71b8b1a7a187b18671a461a47462a142a1327132))).map Grid.toRows)
private def box22006_11_gram10_run32 : Option (Grid 12) := box22006_11_gram10_run32Rows.map Grid.ofRows
private theorem box22006_11_gram10_run32_eq : (box22006_11_gram10_run0.bind (run row22006Orientation.signs 11 0x71ba71b8b1a7a187b18671a461a47462a142a1327132)) = box22006_11_gram10_run32 := by decide +kernel

private theorem box22006_11_gram10_run : box22006_11_gram8_right.bind (run row22006Orientation.signs 43 0x71ba71b8b1a7a187b18671a461a47462a142a13271324231a1902130321086a774a6a27621a4a164a064908343a2a13221303210a3b8a8b798b7a6b798a7a397b387a08797b621b6b186b27642766184706421303210) = box22006_11_gram10_run32 :=
  run_from_eq row22006Orientation.signs 32 11 0x71ba71b8b1a7a187b18671a461a47462a142a13271324231a1902130321086a774a6a27621a4a164a064908343a2a13221303210a3b8a8b798b7a6b798a7a397b387a08797b621b6b186b27642766184706421303210 box22006_11_gram10_run0_eq (box22006_11_gram10_run32_eq)

def box22006_11_gram10 : Tree 12 := .close 43 0x71ba71b8b1a7a187b18671a461a47462a142a13271324231a1902130321086a774a6a27621a4a164a064908343a2a13221303210a3b8a8b798b7a6b798a7a397b387a08797b621b6b186b27642766184706421303210
private theorem box22006_11_gram10_checked : box22006_11_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box22006_11_gram10_run (by decide +kernel)

def box22006_11_gram8 : Tree 12 := .split 25 0x84a774b62184824074bab460b0864276806484a774b674bab460846082b6b086806486a7a6b7a6b886b784a784b674b6b276 7 11 (-104280172048346) box22006_11_gram9 box22006_11_gram10
private theorem box22006_11_gram8_checked : box22006_11_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box22006_11_gram8_run box22006_11_gram8_left_eq box22006_11_gram8_right_eq box22006_11_gram9_checked box22006_11_gram10_checked

def box22006_11_gram6 : Tree 12 := .split 7 0xb086b083b38773b8a8b786b7b397 6 11 (44875592475654) box22006_11_gram7 box22006_11_gram8
private theorem box22006_11_gram6_checked : box22006_11_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box22006_11_gram6_run box22006_11_gram6_left_eq box22006_11_gram6_right_eq box22006_11_gram7_checked box22006_11_gram8_checked

private def box22006_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram5_right.bind (run row22006Orientation.signs 4 0xb062a6b8a8b7b276))).map Grid.toRows)
private def box22006_11_gram11_run0 : Option (Grid 12) := box22006_11_gram11_run0Rows.map Grid.ofRows
private theorem box22006_11_gram11_run0_eq : (box22006_11_gram5_right.bind (run row22006Orientation.signs 4 0xb062a6b8a8b7b276)) = box22006_11_gram11_run0 := by decide +kernel

private theorem box22006_11_gram11_run : box22006_11_gram5_right.bind (run row22006Orientation.signs 4 0xb062a6b8a8b7b276) = box22006_11_gram11_run0 :=
  box22006_11_gram11_run0_eq

private def box22006_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram11_run0 0 0 6 11 (44875592475654) false).map Grid.toRows)
private def box22006_11_gram11_left : Option (Grid 12) := box22006_11_gram11_leftRows.map Grid.ofRows
private theorem box22006_11_gram11_left_eq : splitChild? row22006Orientation.signs box22006_11_gram11_run0 0 0 6 11 (44875592475654) false = box22006_11_gram11_left := by decide +kernel

private def box22006_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram11_run0 0 0 6 11 (44875592475654) true).map Grid.toRows)
private def box22006_11_gram11_right : Option (Grid 12) := box22006_11_gram11_rightRows.map Grid.ofRows
private theorem box22006_11_gram11_right_eq : splitChild? row22006Orientation.signs box22006_11_gram11_run0 0 0 6 11 (44875592475654) true = box22006_11_gram11_right := by decide +kernel

private def box22006_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram11_left.bind (run row22006Orientation.signs 22 0x74bab46042766072704274204276b38574ba85b6b46086a765b26072b06274207120a6b770b6b096b086b276))).map Grid.toRows)
private def box22006_11_gram12_run0 : Option (Grid 12) := box22006_11_gram12_run0Rows.map Grid.ofRows
private theorem box22006_11_gram12_run0_eq : (box22006_11_gram11_left.bind (run row22006Orientation.signs 22 0x74bab46042766072704274204276b38574ba85b6b46086a765b26072b06274207120a6b770b6b096b086b276)) = box22006_11_gram12_run0 := by decide +kernel

private theorem box22006_11_gram12_run : box22006_11_gram11_left.bind (run row22006Orientation.signs 22 0x74bab46042766072704274204276b38574ba85b6b46086a765b26072b06274207120a6b770b6b096b086b276) = box22006_11_gram12_run0 :=
  box22006_11_gram12_run0_eq

private def box22006_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram12_run0 0 0 7 11 (-82395063492341) false).map Grid.toRows)
private def box22006_11_gram12_left : Option (Grid 12) := box22006_11_gram12_leftRows.map Grid.ofRows
private theorem box22006_11_gram12_left_eq : splitChild? row22006Orientation.signs box22006_11_gram12_run0 0 0 7 11 (-82395063492341) false = box22006_11_gram12_left := by decide +kernel

private def box22006_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram12_run0 0 0 7 11 (-82395063492341) true).map Grid.toRows)
private def box22006_11_gram12_right : Option (Grid 12) := box22006_11_gram12_rightRows.map Grid.ofRows
private theorem box22006_11_gram12_right_eq : splitChild? row22006Orientation.signs box22006_11_gram12_run0 0 0 7 11 (-82395063492341) true = box22006_11_gram12_right := by decide +kernel

private def box22006_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram12_left.bind (run row22006Orientation.signs 32 0xa18771b6b16565846184a164816484a265825482618254818241842121307120321086a784a785b682b62186a2764276618465b28460742084ba74baa8b7a6b786b782b7b4a780b6b27642767420))).map Grid.toRows)
private def box22006_11_gram13_run0 : Option (Grid 12) := box22006_11_gram13_run0Rows.map Grid.ofRows
private theorem box22006_11_gram13_run0_eq : (box22006_11_gram12_left.bind (run row22006Orientation.signs 32 0xa18771b6b16565846184a164816484a265825482618254818241842121307120321086a784a785b682b62186a2764276618465b28460742084ba74baa8b7a6b786b782b7b4a780b6b27642767420)) = box22006_11_gram13_run0 := by decide +kernel

private def box22006_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram13_run0.bind (run row22006Orientation.signs 7 0xa18771b6b16565846184a1648164))).map Grid.toRows)
private def box22006_11_gram13_run32 : Option (Grid 12) := box22006_11_gram13_run32Rows.map Grid.ofRows
private theorem box22006_11_gram13_run32_eq : (box22006_11_gram13_run0.bind (run row22006Orientation.signs 7 0xa18771b6b16565846184a1648164)) = box22006_11_gram13_run32 := by decide +kernel

private theorem box22006_11_gram13_run : box22006_11_gram12_left.bind (run row22006Orientation.signs 39 0xa18771b6b16565846184a164816484a265825482618254818241842121307120321086a784a785b682b62186a2764276618465b28460742084ba74baa8b7a6b786b782b7b4a780b6b27642767420) = box22006_11_gram13_run32 :=
  run_from_eq row22006Orientation.signs 32 7 0xa18771b6b16565846184a164816484a265825482618254818241842121307120321086a784a785b682b62186a2764276618465b28460742084ba74baa8b7a6b786b782b7b4a780b6b27642767420 box22006_11_gram13_run0_eq (box22006_11_gram13_run32_eq)

def box22006_11_gram13 : Tree 12 := .close 39 0xa18771b6b16565846184a164816484a265825482618254818241842121307120321086a784a785b682b62186a2764276618465b28460742084ba74baa8b7a6b786b782b7b4a780b6b27642767420
private theorem box22006_11_gram13_checked : box22006_11_gram13.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box22006_11_gram13_run (by decide +kernel)

private def box22006_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram12_right.bind (run row22006Orientation.signs 32 0x71b871a8b1a781a771b6b16561a4a1646182a132827121307120321071ba86a7a18771b6b1862186a276b16561a4a164a382a1826182213032b9a8b7a6b765b792b682b6b276))).map Grid.toRows)
private def box22006_11_gram14_run0 : Option (Grid 12) := box22006_11_gram14_run0Rows.map Grid.ofRows
private theorem box22006_11_gram14_run0_eq : (box22006_11_gram12_right.bind (run row22006Orientation.signs 32 0x71b871a8b1a781a771b6b16561a4a1646182a132827121307120321071ba86a7a18771b6b1862186a276b16561a4a164a382a1826182213032b9a8b7a6b765b792b682b6b276)) = box22006_11_gram14_run0 := by decide +kernel

private def box22006_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram14_run0.bind (run row22006Orientation.signs 3 0x71b871a8b1a7))).map Grid.toRows)
private def box22006_11_gram14_run32 : Option (Grid 12) := box22006_11_gram14_run32Rows.map Grid.ofRows
private theorem box22006_11_gram14_run32_eq : (box22006_11_gram14_run0.bind (run row22006Orientation.signs 3 0x71b871a8b1a7)) = box22006_11_gram14_run32 := by decide +kernel

private theorem box22006_11_gram14_run : box22006_11_gram12_right.bind (run row22006Orientation.signs 35 0x71b871a8b1a781a771b6b16561a4a1646182a132827121307120321071ba86a7a18771b6b1862186a276b16561a4a164a382a1826182213032b9a8b7a6b765b792b682b6b276) = box22006_11_gram14_run32 :=
  run_from_eq row22006Orientation.signs 32 3 0x71b871a8b1a781a771b6b16561a4a1646182a132827121307120321071ba86a7a18771b6b1862186a276b16561a4a164a382a1826182213032b9a8b7a6b765b792b682b6b276 box22006_11_gram14_run0_eq (box22006_11_gram14_run32_eq)

def box22006_11_gram14 : Tree 12 := .close 35 0x71b871a8b1a781a771b6b16561a4a1646182a132827121307120321071ba86a7a18771b6b1862186a276b16561a4a164a382a1826182213032b9a8b7a6b765b792b682b6b276
private theorem box22006_11_gram14_checked : box22006_11_gram14.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box22006_11_gram14_run (by decide +kernel)

def box22006_11_gram12 : Tree 12 := .split 22 0x74bab46042766072704274204276b38574ba85b6b46086a765b26072b06274207120a6b770b6b096b086b276 7 11 (-82395063492341) box22006_11_gram13 box22006_11_gram14
private theorem box22006_11_gram12_checked : box22006_11_gram12.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box22006_11_gram12_run box22006_11_gram12_left_eq box22006_11_gram12_right_eq box22006_11_gram13_checked box22006_11_gram14_checked

private def box22006_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram11_right.bind (run row22006Orientation.signs 7 0xb460b08686a7a6b7a09784b670b6))).map Grid.toRows)
private def box22006_11_gram15_run0 : Option (Grid 12) := box22006_11_gram15_run0Rows.map Grid.ofRows
private theorem box22006_11_gram15_run0_eq : (box22006_11_gram11_right.bind (run row22006Orientation.signs 7 0xb460b08686a7a6b7a09784b670b6)) = box22006_11_gram15_run0 := by decide +kernel

private theorem box22006_11_gram15_run : box22006_11_gram11_right.bind (run row22006Orientation.signs 7 0xb460b08686a7a6b7a09784b670b6) = box22006_11_gram15_run0 :=
  box22006_11_gram15_run0_eq

private def box22006_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram15_run0 0 0 7 11 (-82395063492341) false).map Grid.toRows)
private def box22006_11_gram15_left : Option (Grid 12) := box22006_11_gram15_leftRows.map Grid.ofRows
private theorem box22006_11_gram15_left_eq : splitChild? row22006Orientation.signs box22006_11_gram15_run0 0 0 7 11 (-82395063492341) false = box22006_11_gram15_left := by decide +kernel

private def box22006_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram15_run0 0 0 7 11 (-82395063492341) true).map Grid.toRows)
private def box22006_11_gram15_right : Option (Grid 12) := box22006_11_gram15_rightRows.map Grid.ofRows
private theorem box22006_11_gram15_right_eq : splitChild? row22006Orientation.signs box22006_11_gram15_run0 0 0 7 11 (-82395063492341) true = box22006_11_gram15_right := by decide +kernel

private def box22006_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram15_left.bind (run row22006Orientation.signs 32 0xa083a043804384a243a2a382a3428042843282714031432121307120321071baa187b1862186a086b175618484a243a2a382a14282718421a32121307120321071bab186a18621864276618484a26182a142a1902130321070a974b6218642766184908384a2b4602130321074b682b62186b086827642766184806484a260a2a062b460846086a784a774a6b086a276a064a9b7a8b798b7a6b786b782b798a797b674b6b276))).map Grid.toRows)
private def box22006_11_gram16_run0 : Option (Grid 12) := box22006_11_gram16_run0Rows.map Grid.ofRows
private theorem box22006_11_gram16_run0_eq : (box22006_11_gram15_left.bind (run row22006Orientation.signs 32 0xa083a043804384a243a2a382a3428042843282714031432121307120321071baa187b1862186a086b175618484a243a2a382a14282718421a32121307120321071bab186a18621864276618484a26182a142a1902130321070a974b6218642766184908384a2b4602130321074b682b62186b086827642766184806484a260a2a062b460846086a784a774a6b086a276a064a9b7a8b798b7a6b786b782b798a797b674b6b276)) = box22006_11_gram16_run0 := by decide +kernel

private def box22006_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram16_run0.bind (run row22006Orientation.signs 32 0xa083a043804384a243a2a382a3428042843282714031432121307120321071baa187b1862186a086b175618484a243a2a382a14282718421a32121307120321071bab186a18621864276618484a26182a142a1902130321070a974b6218642766184908384a2))).map Grid.toRows)
private def box22006_11_gram16_run32 : Option (Grid 12) := box22006_11_gram16_run32Rows.map Grid.ofRows
private theorem box22006_11_gram16_run32_eq : (box22006_11_gram16_run0.bind (run row22006Orientation.signs 32 0xa083a043804384a243a2a382a3428042843282714031432121307120321071baa187b1862186a086b175618484a243a2a382a14282718421a32121307120321071bab186a18621864276618484a26182a142a1902130321070a974b6218642766184908384a2)) = box22006_11_gram16_run32 := by decide +kernel

private def box22006_11_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram16_run32.bind (run row22006Orientation.signs 19 0xa083a043804384a243a2a382a3428042843282714031432121307120321071baa187b1862186))).map Grid.toRows)
private def box22006_11_gram16_run64 : Option (Grid 12) := box22006_11_gram16_run64Rows.map Grid.ofRows
private theorem box22006_11_gram16_run64_eq : (box22006_11_gram16_run32.bind (run row22006Orientation.signs 19 0xa083a043804384a243a2a382a3428042843282714031432121307120321071baa187b1862186)) = box22006_11_gram16_run64 := by decide +kernel

private theorem box22006_11_gram16_run : box22006_11_gram15_left.bind (run row22006Orientation.signs 83 0xa083a043804384a243a2a382a3428042843282714031432121307120321071baa187b1862186a086b175618484a243a2a382a14282718421a32121307120321071bab186a18621864276618484a26182a142a1902130321070a974b6218642766184908384a2b4602130321074b682b62186b086827642766184806484a260a2a062b460846086a784a774a6b086a276a064a9b7a8b798b7a6b786b782b798a797b674b6b276) = box22006_11_gram16_run64 :=
  run_from_eq row22006Orientation.signs 32 51 0xa083a043804384a243a2a382a3428042843282714031432121307120321071baa187b1862186a086b175618484a243a2a382a14282718421a32121307120321071bab186a18621864276618484a26182a142a1902130321070a974b6218642766184908384a2b4602130321074b682b62186b086827642766184806484a260a2a062b460846086a784a774a6b086a276a064a9b7a8b798b7a6b786b782b798a797b674b6b276 box22006_11_gram16_run0_eq (run_from_eq row22006Orientation.signs 32 19 0xa083a043804384a243a2a382a3428042843282714031432121307120321071baa187b1862186a086b175618484a243a2a382a14282718421a32121307120321071bab186a18621864276618484a26182a142a1902130321070a974b6218642766184908384a2 box22006_11_gram16_run32_eq (box22006_11_gram16_run64_eq))

def box22006_11_gram16 : Tree 12 := .close 83 0xa083a043804384a243a2a382a3428042843282714031432121307120321071baa187b1862186a086b175618484a243a2a382a14282718421a32121307120321071bab186a18621864276618484a26182a142a1902130321070a974b6218642766184908384a2b4602130321074b682b62186b086827642766184806484a260a2a062b460846086a784a774a6b086a276a064a9b7a8b798b7a6b786b782b798a797b674b6b276
private theorem box22006_11_gram16_checked : box22006_11_gram16.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box22006_11_gram16_run (by decide +kernel)

private def box22006_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram15_right.bind (run row22006Orientation.signs 32 0xa164a14343a2a382a18261727162a34282714231432121307120321071baa187b18621864276b17561a443a2a3826172a142a132423121307120321071ba7486b18621864276b16561a443a2a382a142a132842121307420321021864276618484a2a382846021307420321082b6218642766184a164806484a260a2618284602130321086a770b674a62186a2766184a064806465b284a28460a3b8a8b7a6b786b782b7b276))).map Grid.toRows)
private def box22006_11_gram17_run0 : Option (Grid 12) := box22006_11_gram17_run0Rows.map Grid.ofRows
private theorem box22006_11_gram17_run0_eq : (box22006_11_gram15_right.bind (run row22006Orientation.signs 32 0xa164a14343a2a382a18261727162a34282714231432121307120321071baa187b18621864276b17561a443a2a3826172a142a132423121307120321071ba7486b18621864276b16561a443a2a382a142a132842121307420321021864276618484a2a382846021307420321082b6218642766184a164806484a260a2618284602130321086a770b674a62186a2766184a064806465b284a28460a3b8a8b7a6b786b782b7b276)) = box22006_11_gram17_run0 := by decide +kernel

private def box22006_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram17_run0.bind (run row22006Orientation.signs 32 0xa164a14343a2a382a18261727162a34282714231432121307120321071baa187b18621864276b17561a443a2a3826172a142a132423121307120321071ba7486b18621864276b16561a443a2a382a142a132842121307420321021864276618484a2a3828460))).map Grid.toRows)
private def box22006_11_gram17_run32 : Option (Grid 12) := box22006_11_gram17_run32Rows.map Grid.ofRows
private theorem box22006_11_gram17_run32_eq : (box22006_11_gram17_run0.bind (run row22006Orientation.signs 32 0xa164a14343a2a382a18261727162a34282714231432121307120321071baa187b18621864276b17561a443a2a3826172a142a132423121307120321071ba7486b18621864276b16561a443a2a382a142a132842121307420321021864276618484a2a3828460)) = box22006_11_gram17_run32 := by decide +kernel

private def box22006_11_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram17_run32.bind (run row22006Orientation.signs 19 0xa164a14343a2a382a18261727162a34282714231432121307120321071baa187b18621864276))).map Grid.toRows)
private def box22006_11_gram17_run64 : Option (Grid 12) := box22006_11_gram17_run64Rows.map Grid.ofRows
private theorem box22006_11_gram17_run64_eq : (box22006_11_gram17_run32.bind (run row22006Orientation.signs 19 0xa164a14343a2a382a18261727162a34282714231432121307120321071baa187b18621864276)) = box22006_11_gram17_run64 := by decide +kernel

private theorem box22006_11_gram17_run : box22006_11_gram15_right.bind (run row22006Orientation.signs 83 0xa164a14343a2a382a18261727162a34282714231432121307120321071baa187b18621864276b17561a443a2a3826172a142a132423121307120321071ba7486b18621864276b16561a443a2a382a142a132842121307420321021864276618484a2a382846021307420321082b6218642766184a164806484a260a2618284602130321086a770b674a62186a2766184a064806465b284a28460a3b8a8b7a6b786b782b7b276) = box22006_11_gram17_run64 :=
  run_from_eq row22006Orientation.signs 32 51 0xa164a14343a2a382a18261727162a34282714231432121307120321071baa187b18621864276b17561a443a2a3826172a142a132423121307120321071ba7486b18621864276b16561a443a2a382a142a132842121307420321021864276618484a2a382846021307420321082b6218642766184a164806484a260a2618284602130321086a770b674a62186a2766184a064806465b284a28460a3b8a8b7a6b786b782b7b276 box22006_11_gram17_run0_eq (run_from_eq row22006Orientation.signs 32 19 0xa164a14343a2a382a18261727162a34282714231432121307120321071baa187b18621864276b17561a443a2a3826172a142a132423121307120321071ba7486b18621864276b16561a443a2a382a142a132842121307420321021864276618484a2a3828460 box22006_11_gram17_run32_eq (box22006_11_gram17_run64_eq))

def box22006_11_gram17 : Tree 12 := .close 83 0xa164a14343a2a382a18261727162a34282714231432121307120321071baa187b18621864276b17561a443a2a3826172a142a132423121307120321071ba7486b18621864276b16561a443a2a382a142a132842121307420321021864276618484a2a382846021307420321082b6218642766184a164806484a260a2618284602130321086a770b674a62186a2766184a064806465b284a28460a3b8a8b7a6b786b782b7b276
private theorem box22006_11_gram17_checked : box22006_11_gram17.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box22006_11_gram17_run (by decide +kernel)

def box22006_11_gram15 : Tree 12 := .split 7 0xb460b08686a7a6b7a09784b670b6 7 11 (-82395063492341) box22006_11_gram16 box22006_11_gram17
private theorem box22006_11_gram15_checked : box22006_11_gram15.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box22006_11_gram15_run box22006_11_gram15_left_eq box22006_11_gram15_right_eq box22006_11_gram16_checked box22006_11_gram17_checked

def box22006_11_gram11 : Tree 12 := .split 4 0xb062a6b8a8b7b276 6 11 (44875592475654) box22006_11_gram12 box22006_11_gram15
private theorem box22006_11_gram11_checked : box22006_11_gram11.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box22006_11_gram11_run box22006_11_gram11_left_eq box22006_11_gram11_right_eq box22006_11_gram12_checked box22006_11_gram15_checked

def box22006_11_gram5 : Tree 12 := .split 1 0xb096 7 11 (-93337617770343) box22006_11_gram6 box22006_11_gram11
theorem box22006_11_gram5_checked : box22006_11_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box22006_11_gram5_run box22006_11_gram5_left_eq box22006_11_gram5_right_eq box22006_11_gram6_checked box22006_11_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
