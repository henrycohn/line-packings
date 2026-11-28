module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box13233_3_start : Option (Grid 12) := box13233_3_startRows.map Grid.ofRows
private theorem box13233_3_start_eq : (some (angleStart row13233Pattern row13233Cuts (204896190859312, 205265626766245))) = box13233_3_start := by decide +kernel

private def box13233_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_start.bind (run row13233Orientation.signs 9 0xb741b04121303210b1a7a971b741b1949174))).map Grid.toRows)
private def box13233_3_gram0_run0 : Option (Grid 12) := box13233_3_gram0_run0Rows.map Grid.ofRows
private theorem box13233_3_gram0_run0_eq : (box13233_3_start.bind (run row13233Orientation.signs 9 0xb741b04121303210b1a7a971b741b1949174)) = box13233_3_gram0_run0 := by decide +kernel

private theorem box13233_3_gram0_run : box13233_3_start.bind (run row13233Orientation.signs 9 0xb741b04121303210b1a7a971b741b1949174) = box13233_3_gram0_run0 :=
  box13233_3_gram0_run0_eq

private def box13233_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_3_gram0_run0 0 0 4 8 (111046945961443) false).map Grid.toRows)
private def box13233_3_gram0_left : Option (Grid 12) := box13233_3_gram0_leftRows.map Grid.ofRows
private theorem box13233_3_gram0_left_eq : splitChild? row13233Orientation.signs box13233_3_gram0_run0 0 0 4 8 (111046945961443) false = box13233_3_gram0_left := by decide +kernel

private def box13233_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_3_gram0_run0 0 0 4 8 (111046945961443) true).map Grid.toRows)
private def box13233_3_gram0_right : Option (Grid 12) := box13233_3_gram0_rightRows.map Grid.ofRows
private theorem box13233_3_gram0_right_eq : splitChild? row13233Orientation.signs box13233_3_gram0_run0 0 0 4 8 (111046945961443) true = box13233_3_gram0_right := by decide +kernel

private def box13233_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram0_left.bind (run row13233Orientation.signs 32 0x972172a02170a260a2307230713060b9b0a7a38792a690a6a0b4b9a4b7a4a9849784918490847084a974a87491748174b074a0747483847380737043a8714031713043104387708474838473814380437043a041904140314310a8974387748384734031431043877483847340314310403143104031431040314387))).map Grid.toRows)
private def box13233_3_gram1_run0 : Option (Grid 12) := box13233_3_gram1_run0Rows.map Grid.ofRows
private theorem box13233_3_gram1_run0_eq : (box13233_3_gram0_left.bind (run row13233Orientation.signs 32 0x972172a02170a260a2307230713060b9b0a7a38792a690a6a0b4b9a4b7a4a9849784918490847084a974a87491748174b074a0747483847380737043a8714031713043104387708474838473814380437043a041904140314310a8974387748384734031431043877483847340314310403143104031431040314387)) = box13233_3_gram1_run0 := by decide +kernel

private def box13233_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram1_run0.bind (run row13233Orientation.signs 30 0x972172a02170a260a2307230713060b9b0a7a38792a690a6a0b4b9a4b7a4a9849784918490847084a974a87491748174b074a0747483847380737043))).map Grid.toRows)
private def box13233_3_gram1_run32 : Option (Grid 12) := box13233_3_gram1_run32Rows.map Grid.ofRows
private theorem box13233_3_gram1_run32_eq : (box13233_3_gram1_run0.bind (run row13233Orientation.signs 30 0x972172a02170a260a2307230713060b9b0a7a38792a690a6a0b4b9a4b7a4a9849784918490847084a974a87491748174b074a0747483847380737043)) = box13233_3_gram1_run32 := by decide +kernel

private theorem box13233_3_gram1_run : box13233_3_gram0_left.bind (run row13233Orientation.signs 62 0x972172a02170a260a2307230713060b9b0a7a38792a690a6a0b4b9a4b7a4a9849784918490847084a974a87491748174b074a0747483847380737043a8714031713043104387708474838473814380437043a041904140314310a8974387748384734031431043877483847340314310403143104031431040314387) = box13233_3_gram1_run32 :=
  run_from_eq row13233Orientation.signs 32 30 0x972172a02170a260a2307230713060b9b0a7a38792a690a6a0b4b9a4b7a4a9849784918490847084a974a87491748174b074a0747483847380737043a8714031713043104387708474838473814380437043a041904140314310a8974387748384734031431043877483847340314310403143104031431040314387 box13233_3_gram1_run0_eq (box13233_3_gram1_run32_eq)

def box13233_3_gram1 : Tree 12 := .close 62 0x972172a02170a260a2307230713060b9b0a7a38792a690a6a0b4b9a4b7a4a9849784918490847084a974a87491748174b074a0747483847380737043a8714031713043104387708474838473814380437043a041904140314310a8974387748384734031431043877483847340314310403143104031431040314387
private theorem box13233_3_gram1_checked : box13233_3_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box13233_3_gram1_run (by decide +kernel)

private def box13233_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram0_right.bind (run row13233Orientation.signs 3 0x64a85487a894))).map Grid.toRows)
private def box13233_3_gram2_run0 : Option (Grid 12) := box13233_3_gram2_run0Rows.map Grid.ofRows
private theorem box13233_3_gram2_run0_eq : (box13233_3_gram0_right.bind (run row13233Orientation.signs 3 0x64a85487a894)) = box13233_3_gram2_run0 := by decide +kernel

private theorem box13233_3_gram2_run : box13233_3_gram0_right.bind (run row13233Orientation.signs 3 0x64a85487a894) = box13233_3_gram2_run0 :=
  box13233_3_gram2_run0_eq

private def box13233_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_3_gram2_run0 0 0 8 10 (-66733146024879) false).map Grid.toRows)
private def box13233_3_gram2_left : Option (Grid 12) := box13233_3_gram2_leftRows.map Grid.ofRows
private theorem box13233_3_gram2_left_eq : splitChild? row13233Orientation.signs box13233_3_gram2_run0 0 0 8 10 (-66733146024879) false = box13233_3_gram2_left := by decide +kernel

private def box13233_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_3_gram2_run0 0 0 8 10 (-66733146024879) true).map Grid.toRows)
private def box13233_3_gram2_right : Option (Grid 12) := box13233_3_gram2_rightRows.map Grid.ofRows
private theorem box13233_3_gram2_right_eq : splitChild? row13233Orientation.signs box13233_3_gram2_run0 0 0 8 10 (-66733146024879) true = box13233_3_gram2_right := by decide +kernel

private def box13233_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4))).map Grid.toRows)
private def box13233_3_gram3_run0 : Option (Grid 12) := box13233_3_gram3_run0Rows.map Grid.ofRows
private theorem box13233_3_gram3_run0_eq : (box13233_3_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4)) = box13233_3_gram3_run0 := by decide +kernel

private theorem box13233_3_gram3_run : box13233_3_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4) = box13233_3_gram3_run0 :=
  box13233_3_gram3_run0_eq

def box13233_3_gram3 : Tree 12 := .close 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4
private theorem box13233_3_gram3_checked : box13233_3_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box13233_3_gram3_run (by decide +kernel)

private def box13233_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram2_right.bind (run row13233Orientation.signs 2 0x84baa387))).map Grid.toRows)
private def box13233_3_gram4_run0 : Option (Grid 12) := box13233_3_gram4_run0Rows.map Grid.ofRows
private theorem box13233_3_gram4_run0_eq : (box13233_3_gram2_right.bind (run row13233Orientation.signs 2 0x84baa387)) = box13233_3_gram4_run0 := by decide +kernel

private theorem box13233_3_gram4_run : box13233_3_gram2_right.bind (run row13233Orientation.signs 2 0x84baa387) = box13233_3_gram4_run0 :=
  box13233_3_gram4_run0_eq

private def box13233_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_3_gram4_run0 0 0 4 8 (144073740809925) false).map Grid.toRows)
private def box13233_3_gram4_left : Option (Grid 12) := box13233_3_gram4_leftRows.map Grid.ofRows
private theorem box13233_3_gram4_left_eq : splitChild? row13233Orientation.signs box13233_3_gram4_run0 0 0 4 8 (144073740809925) false = box13233_3_gram4_left := by decide +kernel

private def box13233_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_3_gram4_run0 0 0 4 8 (144073740809925) true).map Grid.toRows)
private def box13233_3_gram4_right : Option (Grid 12) := box13233_3_gram4_rightRows.map Grid.ofRows
private theorem box13233_3_gram4_right_eq : splitChild? row13233Orientation.signs box13233_3_gram4_run0 0 0 4 8 (144073740809925) true = box13233_3_gram4_right := by decide +kernel

private def box13233_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram4_left.bind (run row13233Orientation.signs 1 0x8694))).map Grid.toRows)
private def box13233_3_gram5_run0 : Option (Grid 12) := box13233_3_gram5_run0Rows.map Grid.ofRows
private theorem box13233_3_gram5_run0_eq : (box13233_3_gram4_left.bind (run row13233Orientation.signs 1 0x8694)) = box13233_3_gram5_run0 := by decide +kernel

private theorem box13233_3_gram5_run : box13233_3_gram4_left.bind (run row13233Orientation.signs 1 0x8694) = box13233_3_gram5_run0 :=
  box13233_3_gram5_run0_eq

private def box13233_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_3_gram5_run0 0 0 8 10 (-41780705590761) false).map Grid.toRows)
private def box13233_3_gram5_left : Option (Grid 12) := box13233_3_gram5_leftRows.map Grid.ofRows
private theorem box13233_3_gram5_left_eq : splitChild? row13233Orientation.signs box13233_3_gram5_run0 0 0 8 10 (-41780705590761) false = box13233_3_gram5_left := by decide +kernel

private def box13233_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_3_gram5_run0 0 0 8 10 (-41780705590761) true).map Grid.toRows)
private def box13233_3_gram5_right : Option (Grid 12) := box13233_3_gram5_rightRows.map Grid.ofRows
private theorem box13233_3_gram5_right_eq : splitChild? row13233Orientation.signs box13233_3_gram5_run0 0 0 8 10 (-41780705590761) true = box13233_3_gram5_right := by decide +kernel

private def box13233_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_3_gram6_run0 : Option (Grid 12) := box13233_3_gram6_run0Rows.map Grid.ofRows
private theorem box13233_3_gram6_run0_eq : (box13233_3_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_3_gram6_run0 := by decide +kernel

private theorem box13233_3_gram6_run : box13233_3_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_3_gram6_run0 :=
  box13233_3_gram6_run0_eq

def box13233_3_gram6 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_3_gram6_checked : box13233_3_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box13233_3_gram6_run (by decide +kernel)

private def box13233_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram5_right.bind (run row13233Orientation.signs 1 0xa387))).map Grid.toRows)
private def box13233_3_gram7_run0 : Option (Grid 12) := box13233_3_gram7_run0Rows.map Grid.ofRows
private theorem box13233_3_gram7_run0_eq : (box13233_3_gram5_right.bind (run row13233Orientation.signs 1 0xa387)) = box13233_3_gram7_run0 := by decide +kernel

private theorem box13233_3_gram7_run : box13233_3_gram5_right.bind (run row13233Orientation.signs 1 0xa387) = box13233_3_gram7_run0 :=
  box13233_3_gram7_run0_eq

private def box13233_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_3_gram7_run0 0 0 4 8 (127560343385684) false).map Grid.toRows)
private def box13233_3_gram7_left : Option (Grid 12) := box13233_3_gram7_leftRows.map Grid.ofRows
private theorem box13233_3_gram7_left_eq : splitChild? row13233Orientation.signs box13233_3_gram7_run0 0 0 4 8 (127560343385684) false = box13233_3_gram7_left := by decide +kernel

private def box13233_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_3_gram7_run0 0 0 4 8 (127560343385684) true).map Grid.toRows)
private def box13233_3_gram7_right : Option (Grid 12) := box13233_3_gram7_rightRows.map Grid.ofRows
private theorem box13233_3_gram7_right_eq : splitChild? row13233Orientation.signs box13233_3_gram7_run0 0 0 4 8 (127560343385684) true = box13233_3_gram7_right := by decide +kernel

private def box13233_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram7_left.bind (run row13233Orientation.signs 21 0x409890a6a086a0b46084a08180414031431064a8b08681a3a041403186b943a84387b9a4b8a48194a984))).map Grid.toRows)
private def box13233_3_gram8_run0 : Option (Grid 12) := box13233_3_gram8_run0Rows.map Grid.ofRows
private theorem box13233_3_gram8_run0_eq : (box13233_3_gram7_left.bind (run row13233Orientation.signs 21 0x409890a6a086a0b46084a08180414031431064a8b08681a3a041403186b943a84387b9a4b8a48194a984)) = box13233_3_gram8_run0 := by decide +kernel

private theorem box13233_3_gram8_run : box13233_3_gram7_left.bind (run row13233Orientation.signs 21 0x409890a6a086a0b46084a08180414031431064a8b08681a3a041403186b943a84387b9a4b8a48194a984) = box13233_3_gram8_run0 :=
  box13233_3_gram8_run0_eq

def box13233_3_gram8 : Tree 12 := .close 21 0x409890a6a086a0b46084a08180414031431064a8b08681a3a041403186b943a84387b9a4b8a48194a984
private theorem box13233_3_gram8_checked : box13233_3_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box13233_3_gram8_run (by decide +kernel)

private def box13233_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram7_right.bind (run row13233Orientation.signs 24 0x30a1a031a310a086a0b4a0846084a06240314310b086608440314310b6a864a84385403186b954874385b9a4b8a4a984))).map Grid.toRows)
private def box13233_3_gram9_run0 : Option (Grid 12) := box13233_3_gram9_run0Rows.map Grid.ofRows
private theorem box13233_3_gram9_run0_eq : (box13233_3_gram7_right.bind (run row13233Orientation.signs 24 0x30a1a031a310a086a0b4a0846084a06240314310b086608440314310b6a864a84385403186b954874385b9a4b8a4a984)) = box13233_3_gram9_run0 := by decide +kernel

private theorem box13233_3_gram9_run : box13233_3_gram7_right.bind (run row13233Orientation.signs 24 0x30a1a031a310a086a0b4a0846084a06240314310b086608440314310b6a864a84385403186b954874385b9a4b8a4a984) = box13233_3_gram9_run0 :=
  box13233_3_gram9_run0_eq

def box13233_3_gram9 : Tree 12 := .close 24 0x30a1a031a310a086a0b4a0846084a06240314310b086608440314310b6a864a84385403186b954874385b9a4b8a4a984
private theorem box13233_3_gram9_checked : box13233_3_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box13233_3_gram9_run (by decide +kernel)

def box13233_3_gram7 : Tree 12 := .split 1 0xa387 4 8 (127560343385684) box13233_3_gram8 box13233_3_gram9
private theorem box13233_3_gram7_checked : box13233_3_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box13233_3_gram7_run box13233_3_gram7_left_eq box13233_3_gram7_right_eq box13233_3_gram8_checked box13233_3_gram9_checked

def box13233_3_gram5 : Tree 12 := .split 1 0x8694 8 10 (-41780705590761) box13233_3_gram6 box13233_3_gram7
private theorem box13233_3_gram5_checked : box13233_3_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box13233_3_gram5_run box13233_3_gram5_left_eq box13233_3_gram5_right_eq box13233_3_gram6_checked box13233_3_gram7_checked

private def box13233_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram4_right.bind (run row13233Orientation.signs 32 0x849090a68043a971a0314031431060a8a3b54385a0b4548371838143b341b041a031403143104385b1a46084a183a0419041403186b9548743874385b8a481a4a5845483))).map Grid.toRows)
private def box13233_3_gram10_run0 : Option (Grid 12) := box13233_3_gram10_run0Rows.map Grid.ofRows
private theorem box13233_3_gram10_run0_eq : (box13233_3_gram4_right.bind (run row13233Orientation.signs 32 0x849090a68043a971a0314031431060a8a3b54385a0b4548371838143b341b041a031403143104385b1a46084a183a0419041403186b9548743874385b8a481a4a5845483)) = box13233_3_gram10_run0 := by decide +kernel

private def box13233_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_3_gram10_run0.bind (run row13233Orientation.signs 2 0x849090a6))).map Grid.toRows)
private def box13233_3_gram10_run32 : Option (Grid 12) := box13233_3_gram10_run32Rows.map Grid.ofRows
private theorem box13233_3_gram10_run32_eq : (box13233_3_gram10_run0.bind (run row13233Orientation.signs 2 0x849090a6)) = box13233_3_gram10_run32 := by decide +kernel

private theorem box13233_3_gram10_run : box13233_3_gram4_right.bind (run row13233Orientation.signs 34 0x849090a68043a971a0314031431060a8a3b54385a0b4548371838143b341b041a031403143104385b1a46084a183a0419041403186b9548743874385b8a481a4a5845483) = box13233_3_gram10_run32 :=
  run_from_eq row13233Orientation.signs 32 2 0x849090a68043a971a0314031431060a8a3b54385a0b4548371838143b341b041a031403143104385b1a46084a183a0419041403186b9548743874385b8a481a4a5845483 box13233_3_gram10_run0_eq (box13233_3_gram10_run32_eq)

def box13233_3_gram10 : Tree 12 := .close 34 0x849090a68043a971a0314031431060a8a3b54385a0b4548371838143b341b041a031403143104385b1a46084a183a0419041403186b9548743874385b8a481a4a5845483
private theorem box13233_3_gram10_checked : box13233_3_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box13233_3_gram10_run (by decide +kernel)

def box13233_3_gram4 : Tree 12 := .split 2 0x84baa387 4 8 (144073740809925) box13233_3_gram5 box13233_3_gram10
private theorem box13233_3_gram4_checked : box13233_3_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box13233_3_gram4_run box13233_3_gram4_left_eq box13233_3_gram4_right_eq box13233_3_gram5_checked box13233_3_gram10_checked

def box13233_3_gram2 : Tree 12 := .split 3 0x64a85487a894 8 10 (-66733146024879) box13233_3_gram3 box13233_3_gram4
private theorem box13233_3_gram2_checked : box13233_3_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_3_gram2_run box13233_3_gram2_left_eq box13233_3_gram2_right_eq box13233_3_gram3_checked box13233_3_gram4_checked

def box13233_3_gram0 : Tree 12 := .split 9 0xb741b04121303210b1a7a971b741b1949174 4 8 (111046945961443) box13233_3_gram1 box13233_3_gram2
private theorem box13233_3_gram0_checked : box13233_3_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_3_start = true :=
  Tree.checkToFrom_split_eq box13233_3_gram0_run box13233_3_gram0_left_eq box13233_3_gram0_right_eq box13233_3_gram1_checked box13233_3_gram2_checked

def box13233_3 : CoherenceTree 12 := .box box13233_3_gram0

theorem box13233_3_checked : box13233_3.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box13233_3_gram0)
    box13233_3_start_eq box13233_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
