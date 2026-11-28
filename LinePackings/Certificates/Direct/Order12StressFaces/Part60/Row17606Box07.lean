module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17606 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17606_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17606Pattern row17606Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box17606_7_start : Option (Grid 12) := box17606_7_startRows.map Grid.ofRows
private theorem box17606_7_start_eq : (some (angleStart row17606Pattern row17606Cuts (206373934487043, 206743370393976))) = box17606_7_start := by decide +kernel

private def box17606_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_start.bind (run row17606Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box17606_7_gram0_run0 : Option (Grid 12) := box17606_7_gram0_run0Rows.map Grid.ofRows
private theorem box17606_7_gram0_run0_eq : (box17606_7_start.bind (run row17606Orientation.signs 2 0x21303210)) = box17606_7_gram0_run0 := by decide +kernel

private theorem box17606_7_gram0_run : box17606_7_start.bind (run row17606Orientation.signs 2 0x21303210) = box17606_7_gram0_run0 :=
  box17606_7_gram0_run0_eq

private def box17606_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram0_run0 0 0 0 5 (116139792878994) false).map Grid.toRows)
private def box17606_7_gram0_left : Option (Grid 12) := box17606_7_gram0_leftRows.map Grid.ofRows
private theorem box17606_7_gram0_left_eq : splitChild? row17606Orientation.signs box17606_7_gram0_run0 0 0 0 5 (116139792878994) false = box17606_7_gram0_left := by decide +kernel

private def box17606_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram0_run0 0 0 0 5 (116139792878994) true).map Grid.toRows)
private def box17606_7_gram0_right : Option (Grid 12) := box17606_7_gram0_rightRows.map Grid.ofRows
private theorem box17606_7_gram0_right_eq : splitChild? row17606Orientation.signs box17606_7_gram0_run0 0 0 0 5 (116139792878994) true = box17606_7_gram0_right := by decide +kernel

private theorem box17606_7_gram1_run : box17606_7_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_7_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_7_gram0_left

private def box17606_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram0_left 0 0 1 5 (116139792878994) false).map Grid.toRows)
private def box17606_7_gram1_left : Option (Grid 12) := box17606_7_gram1_leftRows.map Grid.ofRows
private theorem box17606_7_gram1_left_eq : splitChild? row17606Orientation.signs box17606_7_gram0_left 0 0 1 5 (116139792878994) false = box17606_7_gram1_left := by decide +kernel

private def box17606_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram0_left 0 0 1 5 (116139792878994) true).map Grid.toRows)
private def box17606_7_gram1_right : Option (Grid 12) := box17606_7_gram1_rightRows.map Grid.ofRows
private theorem box17606_7_gram1_right_eq : splitChild? row17606Orientation.signs box17606_7_gram0_left 0 0 1 5 (116139792878994) true = box17606_7_gram1_right := by decide +kernel

private theorem box17606_7_gram2_run : box17606_7_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_7_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_7_gram1_left

private def box17606_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram1_left 0 0 0 5 (70838004121503) false).map Grid.toRows)
private def box17606_7_gram2_left : Option (Grid 12) := box17606_7_gram2_leftRows.map Grid.ofRows
private theorem box17606_7_gram2_left_eq : splitChild? row17606Orientation.signs box17606_7_gram1_left 0 0 0 5 (70838004121503) false = box17606_7_gram2_left := by decide +kernel

private def box17606_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram1_left 0 0 0 5 (70838004121503) true).map Grid.toRows)
private def box17606_7_gram2_right : Option (Grid 12) := box17606_7_gram2_rightRows.map Grid.ofRows
private theorem box17606_7_gram2_right_eq : splitChild? row17606Orientation.signs box17606_7_gram1_left 0 0 0 5 (70838004121503) true = box17606_7_gram2_right := by decide +kernel

private def box17606_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram2_left.bind (run row17606Orientation.signs 13 0x9085985385b1852151202130321082b121303210956021505310))).map Grid.toRows)
private def box17606_7_gram3_run0 : Option (Grid 12) := box17606_7_gram3_run0Rows.map Grid.ofRows
private theorem box17606_7_gram3_run0_eq : (box17606_7_gram2_left.bind (run row17606Orientation.signs 13 0x9085985385b1852151202130321082b121303210956021505310)) = box17606_7_gram3_run0 := by decide +kernel

private theorem box17606_7_gram3_run : box17606_7_gram2_left.bind (run row17606Orientation.signs 13 0x9085985385b1852151202130321082b121303210956021505310) = box17606_7_gram3_run0 :=
  box17606_7_gram3_run0_eq

def box17606_7_gram3 : Tree 12 := .close 13 0x9085985385b1852151202130321082b121303210956021505310
private theorem box17606_7_gram3_checked : box17606_7_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box17606_7_gram3_run (by decide +kernel)

private def box17606_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram2_right.bind (run row17606Orientation.signs 7 0x9564946040319260437560525310))).map Grid.toRows)
private def box17606_7_gram4_run0 : Option (Grid 12) := box17606_7_gram4_run0Rows.map Grid.ofRows
private theorem box17606_7_gram4_run0_eq : (box17606_7_gram2_right.bind (run row17606Orientation.signs 7 0x9564946040319260437560525310)) = box17606_7_gram4_run0 := by decide +kernel

private theorem box17606_7_gram4_run : box17606_7_gram2_right.bind (run row17606Orientation.signs 7 0x9564946040319260437560525310) = box17606_7_gram4_run0 :=
  box17606_7_gram4_run0_eq

private def box17606_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram4_run0 0 0 1 5 (70838004121503) false).map Grid.toRows)
private def box17606_7_gram4_left : Option (Grid 12) := box17606_7_gram4_leftRows.map Grid.ofRows
private theorem box17606_7_gram4_left_eq : splitChild? row17606Orientation.signs box17606_7_gram4_run0 0 0 1 5 (70838004121503) false = box17606_7_gram4_left := by decide +kernel

private def box17606_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram4_run0 0 0 1 5 (70838004121503) true).map Grid.toRows)
private def box17606_7_gram4_right : Option (Grid 12) := box17606_7_gram4_rightRows.map Grid.ofRows
private theorem box17606_7_gram4_right_eq : splitChild? row17606Orientation.signs box17606_7_gram4_run0 0 0 1 5 (70838004121503) true = box17606_7_gram4_right := by decide +kernel

private def box17606_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram4_left.bind (run row17606Orientation.signs 15 0x9851956081a591a498539562a8519460a185a8759265958385b140515310))).map Grid.toRows)
private def box17606_7_gram5_run0 : Option (Grid 12) := box17606_7_gram5_run0Rows.map Grid.ofRows
private theorem box17606_7_gram5_run0_eq : (box17606_7_gram4_left.bind (run row17606Orientation.signs 15 0x9851956081a591a498539562a8519460a185a8759265958385b140515310)) = box17606_7_gram5_run0 := by decide +kernel

private theorem box17606_7_gram5_run : box17606_7_gram4_left.bind (run row17606Orientation.signs 15 0x9851956081a591a498539562a8519460a185a8759265958385b140515310) = box17606_7_gram5_run0 :=
  box17606_7_gram5_run0_eq

def box17606_7_gram5 : Tree 12 := .close 15 0x9851956081a591a498539562a8519460a185a8759265958385b140515310
private theorem box17606_7_gram5_checked : box17606_7_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box17606_7_gram5_run (by decide +kernel)

private def box17606_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram4_right.bind (run row17606Orientation.signs 12 0x9850985385b1956095a4857282b19460b154405121505310))).map Grid.toRows)
private def box17606_7_gram6_run0 : Option (Grid 12) := box17606_7_gram6_run0Rows.map Grid.ofRows
private theorem box17606_7_gram6_run0_eq : (box17606_7_gram4_right.bind (run row17606Orientation.signs 12 0x9850985385b1956095a4857282b19460b154405121505310)) = box17606_7_gram6_run0 := by decide +kernel

private theorem box17606_7_gram6_run : box17606_7_gram4_right.bind (run row17606Orientation.signs 12 0x9850985385b1956095a4857282b19460b154405121505310) = box17606_7_gram6_run0 :=
  box17606_7_gram6_run0_eq

def box17606_7_gram6 : Tree 12 := .close 12 0x9850985385b1956095a4857282b19460b154405121505310
private theorem box17606_7_gram6_checked : box17606_7_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box17606_7_gram6_run (by decide +kernel)

def box17606_7_gram4 : Tree 12 := .split 7 0x9564946040319260437560525310 1 5 (70838004121503) box17606_7_gram5 box17606_7_gram6
private theorem box17606_7_gram4_checked : box17606_7_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box17606_7_gram4_run box17606_7_gram4_left_eq box17606_7_gram4_right_eq box17606_7_gram5_checked box17606_7_gram6_checked

def box17606_7_gram2 : Tree 12 := .split 0 0x0 0 5 (70838004121503) box17606_7_gram3 box17606_7_gram4
private theorem box17606_7_gram2_checked : box17606_7_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_7_gram2_run box17606_7_gram2_left_eq box17606_7_gram2_right_eq box17606_7_gram3_checked box17606_7_gram4_checked

private def box17606_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram1_right.bind (run row17606Orientation.signs 32 0xb154215021305120321050212150213051203210502121502130512032105021215021303210502121502130512032105021215021305120321050212150213051203210502121305120321021303210b05440512150))).map Grid.toRows)
private def box17606_7_gram7_run0 : Option (Grid 12) := box17606_7_gram7_run0Rows.map Grid.ofRows
private theorem box17606_7_gram7_run0_eq : (box17606_7_gram1_right.bind (run row17606Orientation.signs 32 0xb154215021305120321050212150213051203210502121502130512032105021215021303210502121502130512032105021215021305120321050212150213051203210502121305120321021303210b05440512150)) = box17606_7_gram7_run0 := by decide +kernel

private def box17606_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram7_run0.bind (run row17606Orientation.signs 11 0xb1542150213051203210502121502130512032105021))).map Grid.toRows)
private def box17606_7_gram7_run32 : Option (Grid 12) := box17606_7_gram7_run32Rows.map Grid.ofRows
private theorem box17606_7_gram7_run32_eq : (box17606_7_gram7_run0.bind (run row17606Orientation.signs 11 0xb1542150213051203210502121502130512032105021)) = box17606_7_gram7_run32 := by decide +kernel

private theorem box17606_7_gram7_run : box17606_7_gram1_right.bind (run row17606Orientation.signs 43 0xb154215021305120321050212150213051203210502121502130512032105021215021303210502121502130512032105021215021305120321050212150213051203210502121305120321021303210b05440512150) = box17606_7_gram7_run32 :=
  run_from_eq row17606Orientation.signs 32 11 0xb154215021305120321050212150213051203210502121502130512032105021215021303210502121502130512032105021215021305120321050212150213051203210502121305120321021303210b05440512150 box17606_7_gram7_run0_eq (box17606_7_gram7_run32_eq)

private def box17606_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram7_run32 0 0 0 5 (79257142000956) false).map Grid.toRows)
private def box17606_7_gram7_left : Option (Grid 12) := box17606_7_gram7_leftRows.map Grid.ofRows
private theorem box17606_7_gram7_left_eq : splitChild? row17606Orientation.signs box17606_7_gram7_run32 0 0 0 5 (79257142000956) false = box17606_7_gram7_left := by decide +kernel

private def box17606_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram7_run32 0 0 0 5 (79257142000956) true).map Grid.toRows)
private def box17606_7_gram7_right : Option (Grid 12) := box17606_7_gram7_rightRows.map Grid.ofRows
private theorem box17606_7_gram7_right_eq : splitChild? row17606Orientation.signs box17606_7_gram7_run32 0 0 0 5 (79257142000956) true = box17606_7_gram7_right := by decide +kernel

private def box17606_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram7_left.bind (run row17606Orientation.signs 10 0xb083b3424251b05180518521b321502121505120))).map Grid.toRows)
private def box17606_7_gram8_run0 : Option (Grid 12) := box17606_7_gram8_run0Rows.map Grid.ofRows
private theorem box17606_7_gram8_run0_eq : (box17606_7_gram7_left.bind (run row17606Orientation.signs 10 0xb083b3424251b05180518521b321502121505120)) = box17606_7_gram8_run0 := by decide +kernel

private theorem box17606_7_gram8_run : box17606_7_gram7_left.bind (run row17606Orientation.signs 10 0xb083b3424251b05180518521b321502121505120) = box17606_7_gram8_run0 :=
  box17606_7_gram8_run0_eq

def box17606_7_gram8 : Tree 12 := .close 10 0xb083b3424251b05180518521b321502121505120
private theorem box17606_7_gram8_checked : box17606_7_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box17606_7_gram8_run (by decide +kernel)

private def box17606_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram7_right.bind (run row17606Orientation.signs 32 0x21b8829797a5b1549853759285b182719231852182707120512053b87095b3218590975091502130321097a592659853853282b180b195609540213053203210b154b054b0836052803282b140518231b321946021502130512053103210))).map Grid.toRows)
private def box17606_7_gram9_run0 : Option (Grid 12) := box17606_7_gram9_run0Rows.map Grid.ofRows
private theorem box17606_7_gram9_run0_eq : (box17606_7_gram7_right.bind (run row17606Orientation.signs 32 0x21b8829797a5b1549853759285b182719231852182707120512053b87095b3218590975091502130321097a592659853853282b180b195609540213053203210b154b054b0836052803282b140518231b321946021502130512053103210)) = box17606_7_gram9_run0 := by decide +kernel

private def box17606_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram9_run0.bind (run row17606Orientation.signs 15 0x21b8829797a5b1549853759285b182719231852182707120512053b87095))).map Grid.toRows)
private def box17606_7_gram9_run32 : Option (Grid 12) := box17606_7_gram9_run32Rows.map Grid.ofRows
private theorem box17606_7_gram9_run32_eq : (box17606_7_gram9_run0.bind (run row17606Orientation.signs 15 0x21b8829797a5b1549853759285b182719231852182707120512053b87095)) = box17606_7_gram9_run32 := by decide +kernel

private theorem box17606_7_gram9_run : box17606_7_gram7_right.bind (run row17606Orientation.signs 47 0x21b8829797a5b1549853759285b182719231852182707120512053b87095b3218590975091502130321097a592659853853282b180b195609540213053203210b154b054b0836052803282b140518231b321946021502130512053103210) = box17606_7_gram9_run32 :=
  run_from_eq row17606Orientation.signs 32 15 0x21b8829797a5b1549853759285b182719231852182707120512053b87095b3218590975091502130321097a592659853853282b180b195609540213053203210b154b054b0836052803282b140518231b321946021502130512053103210 box17606_7_gram9_run0_eq (box17606_7_gram9_run32_eq)

def box17606_7_gram9 : Tree 12 := .close 47 0x21b8829797a5b1549853759285b182719231852182707120512053b87095b3218590975091502130321097a592659853853282b180b195609540213053203210b154b054b0836052803282b140518231b321946021502130512053103210
private theorem box17606_7_gram9_checked : box17606_7_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box17606_7_gram9_run (by decide +kernel)

def box17606_7_gram7 : Tree 12 := .split 43 0xb154215021305120321050212150213051203210502121502130512032105021215021303210502121502130512032105021215021305120321050212150213051203210502121305120321021303210b05440512150 0 5 (79257142000956) box17606_7_gram8 box17606_7_gram9
private theorem box17606_7_gram7_checked : box17606_7_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_7_gram7_run box17606_7_gram7_left_eq box17606_7_gram7_right_eq box17606_7_gram8_checked box17606_7_gram9_checked

def box17606_7_gram1 : Tree 12 := .split 0 0x0 1 5 (116139792878994) box17606_7_gram2 box17606_7_gram7
private theorem box17606_7_gram1_checked : box17606_7_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_7_gram1_run box17606_7_gram1_left_eq box17606_7_gram1_right_eq box17606_7_gram2_checked box17606_7_gram7_checked

private theorem box17606_7_gram10_run : box17606_7_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_7_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_7_gram0_right

private def box17606_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram0_right 0 0 1 5 (116139792878994) false).map Grid.toRows)
private def box17606_7_gram10_left : Option (Grid 12) := box17606_7_gram10_leftRows.map Grid.ofRows
private theorem box17606_7_gram10_left_eq : splitChild? row17606Orientation.signs box17606_7_gram0_right 0 0 1 5 (116139792878994) false = box17606_7_gram10_left := by decide +kernel

private def box17606_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram0_right 0 0 1 5 (116139792878994) true).map Grid.toRows)
private def box17606_7_gram10_right : Option (Grid 12) := box17606_7_gram10_rightRows.map Grid.ofRows
private theorem box17606_7_gram10_right_eq : splitChild? row17606Orientation.signs box17606_7_gram0_right 0 0 1 5 (116139792878994) true = box17606_7_gram10_right := by decide +kernel

private def box17606_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram10_left.bind (run row17606Orientation.signs 4 0x4031431040314051))).map Grid.toRows)
private def box17606_7_gram11_run0 : Option (Grid 12) := box17606_7_gram11_run0Rows.map Grid.ofRows
private theorem box17606_7_gram11_run0_eq : (box17606_7_gram10_left.bind (run row17606Orientation.signs 4 0x4031431040314051)) = box17606_7_gram11_run0 := by decide +kernel

private theorem box17606_7_gram11_run : box17606_7_gram10_left.bind (run row17606Orientation.signs 4 0x4031431040314051) = box17606_7_gram11_run0 :=
  box17606_7_gram11_run0_eq

private def box17606_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram11_run0 0 0 1 5 (70838004121503) false).map Grid.toRows)
private def box17606_7_gram11_left : Option (Grid 12) := box17606_7_gram11_leftRows.map Grid.ofRows
private theorem box17606_7_gram11_left_eq : splitChild? row17606Orientation.signs box17606_7_gram11_run0 0 0 1 5 (70838004121503) false = box17606_7_gram11_left := by decide +kernel

private def box17606_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram11_run0 0 0 1 5 (70838004121503) true).map Grid.toRows)
private def box17606_7_gram11_right : Option (Grid 12) := box17606_7_gram11_rightRows.map Grid.ofRows
private theorem box17606_7_gram11_right_eq : splitChild? row17606Orientation.signs box17606_7_gram11_run0 0 0 1 5 (70838004121503) true = box17606_7_gram11_right := by decide +kernel

private def box17606_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram11_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310))).map Grid.toRows)
private def box17606_7_gram12_run0 : Option (Grid 12) := box17606_7_gram12_run0Rows.map Grid.ofRows
private theorem box17606_7_gram12_run0_eq : (box17606_7_gram11_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310)) = box17606_7_gram12_run0 := by decide +kernel

private theorem box17606_7_gram12_run : box17606_7_gram11_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310) = box17606_7_gram12_run0 :=
  box17606_7_gram12_run0_eq

def box17606_7_gram12 : Tree 12 := .close 9 0x946064509430431060524051504140314310
private theorem box17606_7_gram12_checked : box17606_7_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box17606_7_gram12_run (by decide +kernel)

private def box17606_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram11_right.bind (run row17606Orientation.signs 32 0xa154a562a690a640a287a265a064a652a05282b12150a287a265a690a652605282b1a04150419031403121504310a287a18591a4a851504140314310a185a87585b182b1852194602150605282b1504140314310b1544051))).map Grid.toRows)
private def box17606_7_gram13_run0 : Option (Grid 12) := box17606_7_gram13_run0Rows.map Grid.ofRows
private theorem box17606_7_gram13_run0_eq : (box17606_7_gram11_right.bind (run row17606Orientation.signs 32 0xa154a562a690a640a287a265a064a652a05282b12150a287a265a690a652605282b1a04150419031403121504310a287a18591a4a851504140314310a185a87585b182b1852194602150605282b1504140314310b1544051)) = box17606_7_gram13_run0 := by decide +kernel

private def box17606_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram13_run0.bind (run row17606Orientation.signs 12 0xa154a562a690a640a287a265a064a652a05282b12150a287))).map Grid.toRows)
private def box17606_7_gram13_run32 : Option (Grid 12) := box17606_7_gram13_run32Rows.map Grid.ofRows
private theorem box17606_7_gram13_run32_eq : (box17606_7_gram13_run0.bind (run row17606Orientation.signs 12 0xa154a562a690a640a287a265a064a652a05282b12150a287)) = box17606_7_gram13_run32 := by decide +kernel

private theorem box17606_7_gram13_run : box17606_7_gram11_right.bind (run row17606Orientation.signs 44 0xa154a562a690a640a287a265a064a652a05282b12150a287a265a690a652605282b1a04150419031403121504310a287a18591a4a851504140314310a185a87585b182b1852194602150605282b1504140314310b1544051) = box17606_7_gram13_run32 :=
  run_from_eq row17606Orientation.signs 32 12 0xa154a562a690a640a287a265a064a652a05282b12150a287a265a690a652605282b1a04150419031403121504310a287a18591a4a851504140314310a185a87585b182b1852194602150605282b1504140314310b1544051 box17606_7_gram13_run0_eq (box17606_7_gram13_run32_eq)

def box17606_7_gram13 : Tree 12 := .close 44 0xa154a562a690a640a287a265a064a652a05282b12150a287a265a690a652605282b1a04150419031403121504310a287a18591a4a851504140314310a185a87585b182b1852194602150605282b1504140314310b1544051
private theorem box17606_7_gram13_checked : box17606_7_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box17606_7_gram13_run (by decide +kernel)

def box17606_7_gram11 : Tree 12 := .split 4 0x4031431040314051 1 5 (70838004121503) box17606_7_gram12 box17606_7_gram13
private theorem box17606_7_gram11_checked : box17606_7_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box17606_7_gram11_run box17606_7_gram11_left_eq box17606_7_gram11_right_eq box17606_7_gram12_checked box17606_7_gram13_checked

private theorem box17606_7_gram14_run : box17606_7_gram10_right.bind (run row17606Orientation.signs 0 0x0) = box17606_7_gram10_right :=
  run_from_zero row17606Orientation.signs 0 box17606_7_gram10_right

private def box17606_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram10_right 0 0 0 5 (161441581636485) false).map Grid.toRows)
private def box17606_7_gram14_left : Option (Grid 12) := box17606_7_gram14_leftRows.map Grid.ofRows
private theorem box17606_7_gram14_left_eq : splitChild? row17606Orientation.signs box17606_7_gram10_right 0 0 0 5 (161441581636485) false = box17606_7_gram14_left := by decide +kernel

private def box17606_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram10_right 0 0 0 5 (161441581636485) true).map Grid.toRows)
private def box17606_7_gram14_right : Option (Grid 12) := box17606_7_gram14_rightRows.map Grid.ofRows
private theorem box17606_7_gram14_right_eq : splitChild? row17606Orientation.signs box17606_7_gram10_right 0 0 0 5 (161441581636485) true = box17606_7_gram14_right := by decide +kernel

private def box17606_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram14_left.bind (run row17606Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17606_7_gram15_run0 : Option (Grid 12) := box17606_7_gram15_run0Rows.map Grid.ofRows
private theorem box17606_7_gram15_run0_eq : (box17606_7_gram14_left.bind (run row17606Orientation.signs 1 0x6052)) = box17606_7_gram15_run0 := by decide +kernel

private theorem box17606_7_gram15_run : box17606_7_gram14_left.bind (run row17606Orientation.signs 1 0x6052) = box17606_7_gram15_run0 :=
  box17606_7_gram15_run0_eq

private def box17606_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram15_run0 0 0 1 5 (161441581636485) false).map Grid.toRows)
private def box17606_7_gram15_left : Option (Grid 12) := box17606_7_gram15_leftRows.map Grid.ofRows
private theorem box17606_7_gram15_left_eq : splitChild? row17606Orientation.signs box17606_7_gram15_run0 0 0 1 5 (161441581636485) false = box17606_7_gram15_left := by decide +kernel

private def box17606_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram15_run0 0 0 1 5 (161441581636485) true).map Grid.toRows)
private def box17606_7_gram15_right : Option (Grid 12) := box17606_7_gram15_rightRows.map Grid.ofRows
private theorem box17606_7_gram15_right_eq : splitChild? row17606Orientation.signs box17606_7_gram15_run0 0 0 1 5 (161441581636485) true = box17606_7_gram15_right := by decide +kernel

private def box17606_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram15_left.bind (run row17606Orientation.signs 5 0x82b19460b15440512150))).map Grid.toRows)
private def box17606_7_gram16_run0 : Option (Grid 12) := box17606_7_gram16_run0Rows.map Grid.ofRows
private theorem box17606_7_gram16_run0_eq : (box17606_7_gram15_left.bind (run row17606Orientation.signs 5 0x82b19460b15440512150)) = box17606_7_gram16_run0 := by decide +kernel

private theorem box17606_7_gram16_run : box17606_7_gram15_left.bind (run row17606Orientation.signs 5 0x82b19460b15440512150) = box17606_7_gram16_run0 :=
  box17606_7_gram16_run0_eq

private def box17606_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram16_run0 0 0 0 5 (138790687257739) false).map Grid.toRows)
private def box17606_7_gram16_left : Option (Grid 12) := box17606_7_gram16_leftRows.map Grid.ofRows
private theorem box17606_7_gram16_left_eq : splitChild? row17606Orientation.signs box17606_7_gram16_run0 0 0 0 5 (138790687257739) false = box17606_7_gram16_left := by decide +kernel

private def box17606_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram16_run0 0 0 0 5 (138790687257739) true).map Grid.toRows)
private def box17606_7_gram16_right : Option (Grid 12) := box17606_7_gram16_rightRows.map Grid.ofRows
private theorem box17606_7_gram16_right_eq : splitChild? row17606Orientation.signs box17606_7_gram16_run0 0 0 0 5 (138790687257739) true = box17606_7_gram16_right := by decide +kernel

private def box17606_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram16_left.bind (run row17606Orientation.signs 18 0xa052a287a087a895a0958095a875985385b1853282b1a041956095403210405121505310))).map Grid.toRows)
private def box17606_7_gram17_run0 : Option (Grid 12) := box17606_7_gram17_run0Rows.map Grid.ofRows
private theorem box17606_7_gram17_run0_eq : (box17606_7_gram16_left.bind (run row17606Orientation.signs 18 0xa052a287a087a895a0958095a875985385b1853282b1a041956095403210405121505310)) = box17606_7_gram17_run0 := by decide +kernel

private theorem box17606_7_gram17_run : box17606_7_gram16_left.bind (run row17606Orientation.signs 18 0xa052a287a087a895a0958095a875985385b1853282b1a041956095403210405121505310) = box17606_7_gram17_run0 :=
  box17606_7_gram17_run0_eq

def box17606_7_gram17 : Tree 12 := .close 18 0xa052a287a087a895a0958095a875985385b1853282b1a041956095403210405121505310
private theorem box17606_7_gram17_checked : box17606_7_gram17.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box17606_7_gram17_run (by decide +kernel)

private def box17606_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram16_right.bind (run row17606Orientation.signs 21 0xa052a287a295a8539250a395a09592659560a0539562a0419260a1856052405285b182b1852121505310))).map Grid.toRows)
private def box17606_7_gram18_run0 : Option (Grid 12) := box17606_7_gram18_run0Rows.map Grid.ofRows
private theorem box17606_7_gram18_run0_eq : (box17606_7_gram16_right.bind (run row17606Orientation.signs 21 0xa052a287a295a8539250a395a09592659560a0539562a0419260a1856052405285b182b1852121505310)) = box17606_7_gram18_run0 := by decide +kernel

private theorem box17606_7_gram18_run : box17606_7_gram16_right.bind (run row17606Orientation.signs 21 0xa052a287a295a8539250a395a09592659560a0539562a0419260a1856052405285b182b1852121505310) = box17606_7_gram18_run0 :=
  box17606_7_gram18_run0_eq

def box17606_7_gram18 : Tree 12 := .close 21 0xa052a287a295a8539250a395a09592659560a0539562a0419260a1856052405285b182b1852121505310
private theorem box17606_7_gram18_checked : box17606_7_gram18.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box17606_7_gram18_run (by decide +kernel)

def box17606_7_gram16 : Tree 12 := .split 5 0x82b19460b15440512150 0 5 (138790687257739) box17606_7_gram17 box17606_7_gram18
private theorem box17606_7_gram16_checked : box17606_7_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box17606_7_gram16_run box17606_7_gram16_left_eq box17606_7_gram16_right_eq box17606_7_gram17_checked box17606_7_gram18_checked

private def box17606_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram15_right.bind (run row17606Orientation.signs 20 0x926521544253432195602130321042539543432194604250213043203210b1542154b05440515310))).map Grid.toRows)
private def box17606_7_gram19_run0 : Option (Grid 12) := box17606_7_gram19_run0Rows.map Grid.ofRows
private theorem box17606_7_gram19_run0_eq : (box17606_7_gram15_right.bind (run row17606Orientation.signs 20 0x926521544253432195602130321042539543432194604250213043203210b1542154b05440515310)) = box17606_7_gram19_run0 := by decide +kernel

private theorem box17606_7_gram19_run : box17606_7_gram15_right.bind (run row17606Orientation.signs 20 0x926521544253432195602130321042539543432194604250213043203210b1542154b05440515310) = box17606_7_gram19_run0 :=
  box17606_7_gram19_run0_eq

private def box17606_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram19_run0 0 0 0 5 (138790687257739) false).map Grid.toRows)
private def box17606_7_gram19_left : Option (Grid 12) := box17606_7_gram19_leftRows.map Grid.ofRows
private theorem box17606_7_gram19_left_eq : splitChild? row17606Orientation.signs box17606_7_gram19_run0 0 0 0 5 (138790687257739) false = box17606_7_gram19_left := by decide +kernel

private def box17606_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram19_run0 0 0 0 5 (138790687257739) true).map Grid.toRows)
private def box17606_7_gram19_right : Option (Grid 12) := box17606_7_gram19_rightRows.map Grid.ofRows
private theorem box17606_7_gram19_right_eq : splitChild? row17606Orientation.signs box17606_7_gram19_run0 0 0 0 5 (138790687257739) true = box17606_7_gram19_right := by decide +kernel

private def box17606_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram19_left.bind (run row17606Orientation.signs 17 0x328773a5a395a54382b14321213053203210a3954253956021502130532053103210))).map Grid.toRows)
private def box17606_7_gram20_run0 : Option (Grid 12) := box17606_7_gram20_run0Rows.map Grid.ofRows
private theorem box17606_7_gram20_run0_eq : (box17606_7_gram19_left.bind (run row17606Orientation.signs 17 0x328773a5a395a54382b14321213053203210a3954253956021502130532053103210)) = box17606_7_gram20_run0 := by decide +kernel

private theorem box17606_7_gram20_run : box17606_7_gram19_left.bind (run row17606Orientation.signs 17 0x328773a5a395a54382b14321213053203210a3954253956021502130532053103210) = box17606_7_gram20_run0 :=
  box17606_7_gram20_run0_eq

def box17606_7_gram20 : Tree 12 := .close 17 0x328773a5a395a54382b14321213053203210a3954253956021502130532053103210
private theorem box17606_7_gram20_checked : box17606_7_gram20.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box17606_7_gram20_run (by decide +kernel)

private def box17606_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram19_right.bind (run row17606Orientation.signs 32 0x3120328773a5a39521b44253753282b195602130321073b85396b7929052b3424321b960925021306310321097a5926521b4b983425361529052b942b642b34261424321956094609250213032109265b06521b4425361529052605243219560213053103210))).map Grid.toRows)
private def box17606_7_gram21_run0 : Option (Grid 12) := box17606_7_gram21_run0Rows.map Grid.ofRows
private theorem box17606_7_gram21_run0_eq : (box17606_7_gram19_right.bind (run row17606Orientation.signs 32 0x3120328773a5a39521b44253753282b195602130321073b85396b7929052b3424321b960925021306310321097a5926521b4b983425361529052b942b642b34261424321956094609250213032109265b06521b4425361529052605243219560213053103210)) = box17606_7_gram21_run0 := by decide +kernel

private def box17606_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram21_run0.bind (run row17606Orientation.signs 19 0x3120328773a5a39521b44253753282b195602130321073b85396b7929052b3424321b9609250))).map Grid.toRows)
private def box17606_7_gram21_run32 : Option (Grid 12) := box17606_7_gram21_run32Rows.map Grid.ofRows
private theorem box17606_7_gram21_run32_eq : (box17606_7_gram21_run0.bind (run row17606Orientation.signs 19 0x3120328773a5a39521b44253753282b195602130321073b85396b7929052b3424321b9609250)) = box17606_7_gram21_run32 := by decide +kernel

private theorem box17606_7_gram21_run : box17606_7_gram19_right.bind (run row17606Orientation.signs 51 0x3120328773a5a39521b44253753282b195602130321073b85396b7929052b3424321b960925021306310321097a5926521b4b983425361529052b942b642b34261424321956094609250213032109265b06521b4425361529052605243219560213053103210) = box17606_7_gram21_run32 :=
  run_from_eq row17606Orientation.signs 32 19 0x3120328773a5a39521b44253753282b195602130321073b85396b7929052b3424321b960925021306310321097a5926521b4b983425361529052b942b642b34261424321956094609250213032109265b06521b4425361529052605243219560213053103210 box17606_7_gram21_run0_eq (box17606_7_gram21_run32_eq)

def box17606_7_gram21 : Tree 12 := .close 51 0x3120328773a5a39521b44253753282b195602130321073b85396b7929052b3424321b960925021306310321097a5926521b4b983425361529052b942b642b34261424321956094609250213032109265b06521b4425361529052605243219560213053103210
private theorem box17606_7_gram21_checked : box17606_7_gram21.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box17606_7_gram21_run (by decide +kernel)

def box17606_7_gram19 : Tree 12 := .split 20 0x926521544253432195602130321042539543432194604250213043203210b1542154b05440515310 0 5 (138790687257739) box17606_7_gram20 box17606_7_gram21
private theorem box17606_7_gram19_checked : box17606_7_gram19.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box17606_7_gram19_run box17606_7_gram19_left_eq box17606_7_gram19_right_eq box17606_7_gram20_checked box17606_7_gram21_checked

def box17606_7_gram15 : Tree 12 := .split 1 0x6052 1 5 (161441581636485) box17606_7_gram16 box17606_7_gram19
private theorem box17606_7_gram15_checked : box17606_7_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box17606_7_gram15_run box17606_7_gram15_left_eq box17606_7_gram15_right_eq box17606_7_gram16_checked box17606_7_gram19_checked

private def box17606_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram14_right.bind (run row17606Orientation.signs 13 0x4052403142504310403143104052403142504310403143104052))).map Grid.toRows)
private def box17606_7_gram22_run0 : Option (Grid 12) := box17606_7_gram22_run0Rows.map Grid.ofRows
private theorem box17606_7_gram22_run0_eq : (box17606_7_gram14_right.bind (run row17606Orientation.signs 13 0x4052403142504310403143104052403142504310403143104052)) = box17606_7_gram22_run0 := by decide +kernel

private theorem box17606_7_gram22_run : box17606_7_gram14_right.bind (run row17606Orientation.signs 13 0x4052403142504310403143104052403142504310403143104052) = box17606_7_gram22_run0 :=
  box17606_7_gram22_run0_eq

private def box17606_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram22_run0 0 0 1 5 (161441581636485) false).map Grid.toRows)
private def box17606_7_gram22_left : Option (Grid 12) := box17606_7_gram22_leftRows.map Grid.ofRows
private theorem box17606_7_gram22_left_eq : splitChild? row17606Orientation.signs box17606_7_gram22_run0 0 0 1 5 (161441581636485) false = box17606_7_gram22_left := by decide +kernel

private def box17606_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram22_run0 0 0 1 5 (161441581636485) true).map Grid.toRows)
private def box17606_7_gram22_right : Option (Grid 12) := box17606_7_gram22_rightRows.map Grid.ofRows
private theorem box17606_7_gram22_right_eq : splitChild? row17606Orientation.signs box17606_7_gram22_run0 0 0 1 5 (161441581636485) true = box17606_7_gram22_right := by decide +kernel

private def box17606_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram22_left.bind (run row17606Orientation.signs 32 0x42534052403132404310425340313240431084b54253405285b1403132404310425340528532403132404310425382b1403132404310b154405242514031215053104310))).map Grid.toRows)
private def box17606_7_gram23_run0 : Option (Grid 12) := box17606_7_gram23_run0Rows.map Grid.ofRows
private theorem box17606_7_gram23_run0_eq : (box17606_7_gram22_left.bind (run row17606Orientation.signs 32 0x42534052403132404310425340313240431084b54253405285b1403132404310425340528532403132404310425382b1403132404310b154405242514031215053104310)) = box17606_7_gram23_run0 := by decide +kernel

private def box17606_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram23_run0.bind (run row17606Orientation.signs 2 0x42534052))).map Grid.toRows)
private def box17606_7_gram23_run32 : Option (Grid 12) := box17606_7_gram23_run32Rows.map Grid.ofRows
private theorem box17606_7_gram23_run32_eq : (box17606_7_gram23_run0.bind (run row17606Orientation.signs 2 0x42534052)) = box17606_7_gram23_run32 := by decide +kernel

private theorem box17606_7_gram23_run : box17606_7_gram22_left.bind (run row17606Orientation.signs 34 0x42534052403132404310425340313240431084b54253405285b1403132404310425340528532403132404310425382b1403132404310b154405242514031215053104310) = box17606_7_gram23_run32 :=
  run_from_eq row17606Orientation.signs 32 2 0x42534052403132404310425340313240431084b54253405285b1403132404310425340528532403132404310425382b1403132404310b154405242514031215053104310 box17606_7_gram23_run0_eq (box17606_7_gram23_run32_eq)

private def box17606_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram23_run32 0 0 0 5 (184092476015230) false).map Grid.toRows)
private def box17606_7_gram23_left : Option (Grid 12) := box17606_7_gram23_leftRows.map Grid.ofRows
private theorem box17606_7_gram23_left_eq : splitChild? row17606Orientation.signs box17606_7_gram23_run32 0 0 0 5 (184092476015230) false = box17606_7_gram23_left := by decide +kernel

private def box17606_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram23_run32 0 0 0 5 (184092476015230) true).map Grid.toRows)
private def box17606_7_gram23_right : Option (Grid 12) := box17606_7_gram23_rightRows.map Grid.ofRows
private theorem box17606_7_gram23_right_eq : splitChild? row17606Orientation.signs box17606_7_gram23_run32 0 0 0 5 (184092476015230) true = box17606_7_gram23_right := by decide +kernel

private def box17606_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram23_left.bind (run row17606Orientation.signs 32 0x40a990a4a0524031432194604253a243a07240523240a2877095a853a243a043a041403143214260324097a5a395425340524031432195604253954343219460425032406052405282b1403143214250215032405310))).map Grid.toRows)
private def box17606_7_gram24_run0 : Option (Grid 12) := box17606_7_gram24_run0Rows.map Grid.ofRows
private theorem box17606_7_gram24_run0_eq : (box17606_7_gram23_left.bind (run row17606Orientation.signs 32 0x40a990a4a0524031432194604253a243a07240523240a2877095a853a243a043a041403143214260324097a5a395425340524031432195604253954343219460425032406052405282b1403143214250215032405310)) = box17606_7_gram24_run0 := by decide +kernel

private def box17606_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram24_run0.bind (run row17606Orientation.signs 11 0x40a990a4a0524031432194604253a243a07240523240))).map Grid.toRows)
private def box17606_7_gram24_run32 : Option (Grid 12) := box17606_7_gram24_run32Rows.map Grid.ofRows
private theorem box17606_7_gram24_run32_eq : (box17606_7_gram24_run0.bind (run row17606Orientation.signs 11 0x40a990a4a0524031432194604253a243a07240523240)) = box17606_7_gram24_run32 := by decide +kernel

private theorem box17606_7_gram24_run : box17606_7_gram23_left.bind (run row17606Orientation.signs 43 0x40a990a4a0524031432194604253a243a07240523240a2877095a853a243a043a041403143214260324097a5a395425340524031432195604253954343219460425032406052405282b1403143214250215032405310) = box17606_7_gram24_run32 :=
  run_from_eq row17606Orientation.signs 32 11 0x40a990a4a0524031432194604253a243a07240523240a2877095a853a243a043a041403143214260324097a5a395425340524031432195604253954343219460425032406052405282b1403143214250215032405310 box17606_7_gram24_run0_eq (box17606_7_gram24_run32_eq)

def box17606_7_gram24 : Tree 12 := .close 43 0x40a990a4a0524031432194604253a243a07240523240a2877095a853a243a043a041403143214260324097a5a395425340524031432195604253954343219460425032406052405282b1403143214250215032405310
private theorem box17606_7_gram24_checked : box17606_7_gram24.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box17606_7_gram24_run (by decide +kernel)

private def box17606_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram23_right.bind (run row17606Orientation.signs 32 0x738585b473a4a394845385439462753274329241432121b094604260b24032409140943064205310431053b873859265b05484539543904350624062b04260424031b321432121b0946042603240642053b8b05440626052b042b0414031b32143214250215032405310))).map Grid.toRows)
private def box17606_7_gram25_run0 : Option (Grid 12) := box17606_7_gram25_run0Rows.map Grid.ofRows
private theorem box17606_7_gram25_run0_eq : (box17606_7_gram23_right.bind (run row17606Orientation.signs 32 0x738585b473a4a394845385439462753274329241432121b094604260b24032409140943064205310431053b873859265b05484539543904350624062b04260424031b321432121b0946042603240642053b8b05440626052b042b0414031b32143214250215032405310)) = box17606_7_gram25_run0 := by decide +kernel

private def box17606_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram25_run0.bind (run row17606Orientation.signs 21 0x738585b473a4a394845385439462753274329241432121b094604260b240324091409430642053104310))).map Grid.toRows)
private def box17606_7_gram25_run32 : Option (Grid 12) := box17606_7_gram25_run32Rows.map Grid.ofRows
private theorem box17606_7_gram25_run32_eq : (box17606_7_gram25_run0.bind (run row17606Orientation.signs 21 0x738585b473a4a394845385439462753274329241432121b094604260b240324091409430642053104310)) = box17606_7_gram25_run32 := by decide +kernel

private theorem box17606_7_gram25_run : box17606_7_gram23_right.bind (run row17606Orientation.signs 53 0x738585b473a4a394845385439462753274329241432121b094604260b24032409140943064205310431053b873859265b05484539543904350624062b04260424031b321432121b0946042603240642053b8b05440626052b042b0414031b32143214250215032405310) = box17606_7_gram25_run32 :=
  run_from_eq row17606Orientation.signs 32 21 0x738585b473a4a394845385439462753274329241432121b094604260b24032409140943064205310431053b873859265b05484539543904350624062b04260424031b321432121b0946042603240642053b8b05440626052b042b0414031b32143214250215032405310 box17606_7_gram25_run0_eq (box17606_7_gram25_run32_eq)

def box17606_7_gram25 : Tree 12 := .close 53 0x738585b473a4a394845385439462753274329241432121b094604260b24032409140943064205310431053b873859265b05484539543904350624062b04260424031b321432121b0946042603240642053b8b05440626052b042b0414031b32143214250215032405310
private theorem box17606_7_gram25_checked : box17606_7_gram25.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box17606_7_gram25_run (by decide +kernel)

def box17606_7_gram23 : Tree 12 := .split 34 0x42534052403132404310425340313240431084b54253405285b1403132404310425340528532403132404310425382b1403132404310b154405242514031215053104310 0 5 (184092476015230) box17606_7_gram24 box17606_7_gram25
private theorem box17606_7_gram23_checked : box17606_7_gram23.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box17606_7_gram23_run box17606_7_gram23_left_eq box17606_7_gram23_right_eq box17606_7_gram24_checked box17606_7_gram25_checked

private def box17606_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram22_right.bind (run row17606Orientation.signs 32 0x539684b585b421b482534253634282b18421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b521b4825342536342432121303210539621b4425395436342853282b14321946021303210539621b442539143634232104321213032102154425343212130321053b8b32121303210b15421544253324053104310))).map Grid.toRows)
private def box17606_7_gram26_run0 : Option (Grid 12) := box17606_7_gram26_run0Rows.map Grid.ofRows
private theorem box17606_7_gram26_run0_eq : (box17606_7_gram22_right.bind (run row17606Orientation.signs 32 0x539684b585b421b482534253634282b18421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b521b4825342536342432121303210539621b4425395436342853282b14321946021303210539621b442539143634232104321213032102154425343212130321053b8b32121303210b15421544253324053104310)) = box17606_7_gram26_run0 := by decide +kernel

private def box17606_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram26_run0.bind (run row17606Orientation.signs 32 0x539684b585b421b482534253634282b18421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b521b4825342536342432121303210539621b44253))).map Grid.toRows)
private def box17606_7_gram26_run32 : Option (Grid 12) := box17606_7_gram26_run32Rows.map Grid.ofRows
private theorem box17606_7_gram26_run32_eq : (box17606_7_gram26_run0.bind (run row17606Orientation.signs 32 0x539684b585b421b482534253634282b18421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b521b4825342536342432121303210539621b44253)) = box17606_7_gram26_run32 := by decide +kernel

private def box17606_7_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram26_run32.bind (run row17606Orientation.signs 25 0x539684b585b421b482534253634282b18421432121303210539684b585b421b48253425363428421432121303210539684b5))).map Grid.toRows)
private def box17606_7_gram26_run64 : Option (Grid 12) := box17606_7_gram26_run64Rows.map Grid.ofRows
private theorem box17606_7_gram26_run64_eq : (box17606_7_gram26_run32.bind (run row17606Orientation.signs 25 0x539684b585b421b482534253634282b18421432121303210539684b585b421b48253425363428421432121303210539684b5)) = box17606_7_gram26_run64 := by decide +kernel

private theorem box17606_7_gram26_run : box17606_7_gram22_right.bind (run row17606Orientation.signs 89 0x539684b585b421b482534253634282b18421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b521b4825342536342432121303210539621b4425395436342853282b14321946021303210539621b442539143634232104321213032102154425343212130321053b8b32121303210b15421544253324053104310) = box17606_7_gram26_run64 :=
  run_from_eq row17606Orientation.signs 32 57 0x539684b585b421b482534253634282b18421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b521b4825342536342432121303210539621b4425395436342853282b14321946021303210539621b442539143634232104321213032102154425343212130321053b8b32121303210b15421544253324053104310 box17606_7_gram26_run0_eq (run_from_eq row17606Orientation.signs 32 25 0x539684b585b421b482534253634282b18421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b521b4825342536342432121303210539621b44253 box17606_7_gram26_run32_eq (box17606_7_gram26_run64_eq))

private def box17606_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram26_run64 0 0 0 5 (184092476015230) false).map Grid.toRows)
private def box17606_7_gram26_left : Option (Grid 12) := box17606_7_gram26_leftRows.map Grid.ofRows
private theorem box17606_7_gram26_left_eq : splitChild? row17606Orientation.signs box17606_7_gram26_run64 0 0 0 5 (184092476015230) false = box17606_7_gram26_left := by decide +kernel

private def box17606_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_7_gram26_run64 0 0 0 5 (184092476015230) true).map Grid.toRows)
private def box17606_7_gram26_right : Option (Grid 12) := box17606_7_gram26_rightRows.map Grid.ofRows
private theorem box17606_7_gram26_right_eq : splitChild? row17606Orientation.signs box17606_7_gram26_run64 0 0 0 5 (184092476015230) true = box17606_7_gram26_right := by decide +kernel

private def box17606_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram26_left.bind (run row17606Orientation.signs 32 0x432143a921b882a7a385a87585b4a853a543a2437532842143219460321082a7539684b5a395738585b421b4a8534253a543a243905240526342753240618421432195602130321082a7539684b5a3957385926585b421b46193a85392534253a2439052634284214321956021303210539684b5a3956395926585b421b492538253425390526342842143219560916021303210539684b5926585b421b4925382534253904340526342614282b1842143219560946021303210539684b585b421b4825342536152605240526342403184214321213053103210))).map Grid.toRows)
private def box17606_7_gram27_run0 : Option (Grid 12) := box17606_7_gram27_run0Rows.map Grid.ofRows
private theorem box17606_7_gram27_run0_eq : (box17606_7_gram26_left.bind (run row17606Orientation.signs 32 0x432143a921b882a7a385a87585b4a853a543a2437532842143219460321082a7539684b5a395738585b421b4a8534253a543a243905240526342753240618421432195602130321082a7539684b5a3957385926585b421b46193a85392534253a2439052634284214321956021303210539684b5a3956395926585b421b492538253425390526342842143219560916021303210539684b5926585b421b4925382534253904340526342614282b1842143219560946021303210539684b585b421b4825342536152605240526342403184214321213053103210)) = box17606_7_gram27_run0 := by decide +kernel

private def box17606_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram27_run0.bind (run row17606Orientation.signs 32 0x432143a921b882a7a385a87585b4a853a543a2437532842143219460321082a7539684b5a395738585b421b4a8534253a543a243905240526342753240618421432195602130321082a7539684b5a3957385926585b421b46193a85392534253a2439052634284214321956021303210539684b5a3956395926585b421b492538253425390526342842143219560916021303210539684b59265))).map Grid.toRows)
private def box17606_7_gram27_run32 : Option (Grid 12) := box17606_7_gram27_run32Rows.map Grid.ofRows
private theorem box17606_7_gram27_run32_eq : (box17606_7_gram27_run0.bind (run row17606Orientation.signs 32 0x432143a921b882a7a385a87585b4a853a543a2437532842143219460321082a7539684b5a395738585b421b4a8534253a543a243905240526342753240618421432195602130321082a7539684b5a3957385926585b421b46193a85392534253a2439052634284214321956021303210539684b5a3956395926585b421b492538253425390526342842143219560916021303210539684b59265)) = box17606_7_gram27_run32 := by decide +kernel

private def box17606_7_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram27_run32.bind (run row17606Orientation.signs 32 0x432143a921b882a7a385a87585b4a853a543a2437532842143219460321082a7539684b5a395738585b421b4a8534253a543a243905240526342753240618421432195602130321082a7539684b5a3957385926585b421b46193))).map Grid.toRows)
private def box17606_7_gram27_run64 : Option (Grid 12) := box17606_7_gram27_run64Rows.map Grid.ofRows
private theorem box17606_7_gram27_run64_eq : (box17606_7_gram27_run32.bind (run row17606Orientation.signs 32 0x432143a921b882a7a385a87585b4a853a543a2437532842143219460321082a7539684b5a395738585b421b4a8534253a543a243905240526342753240618421432195602130321082a7539684b5a3957385926585b421b46193)) = box17606_7_gram27_run64 := by decide +kernel

private def box17606_7_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram27_run64.bind (run row17606Orientation.signs 13 0x432143a921b882a7a385a87585b4a853a543a243753284214321))).map Grid.toRows)
private def box17606_7_gram27_run96 : Option (Grid 12) := box17606_7_gram27_run96Rows.map Grid.ofRows
private theorem box17606_7_gram27_run96_eq : (box17606_7_gram27_run64.bind (run row17606Orientation.signs 13 0x432143a921b882a7a385a87585b4a853a543a243753284214321)) = box17606_7_gram27_run96 := by decide +kernel

private theorem box17606_7_gram27_run : box17606_7_gram26_left.bind (run row17606Orientation.signs 109 0x432143a921b882a7a385a87585b4a853a543a2437532842143219460321082a7539684b5a395738585b421b4a8534253a543a243905240526342753240618421432195602130321082a7539684b5a3957385926585b421b46193a85392534253a2439052634284214321956021303210539684b5a3956395926585b421b492538253425390526342842143219560916021303210539684b5926585b421b4925382534253904340526342614282b1842143219560946021303210539684b585b421b4825342536152605240526342403184214321213053103210) = box17606_7_gram27_run96 :=
  run_from_eq row17606Orientation.signs 32 77 0x432143a921b882a7a385a87585b4a853a543a2437532842143219460321082a7539684b5a395738585b421b4a8534253a543a243905240526342753240618421432195602130321082a7539684b5a3957385926585b421b46193a85392534253a2439052634284214321956021303210539684b5a3956395926585b421b492538253425390526342842143219560916021303210539684b5926585b421b4925382534253904340526342614282b1842143219560946021303210539684b585b421b4825342536152605240526342403184214321213053103210 box17606_7_gram27_run0_eq (run_from_eq row17606Orientation.signs 32 45 0x432143a921b882a7a385a87585b4a853a543a2437532842143219460321082a7539684b5a395738585b421b4a8534253a543a243905240526342753240618421432195602130321082a7539684b5a3957385926585b421b46193a85392534253a2439052634284214321956021303210539684b5a3956395926585b421b492538253425390526342842143219560916021303210539684b59265 box17606_7_gram27_run32_eq (run_from_eq row17606Orientation.signs 32 13 0x432143a921b882a7a385a87585b4a853a543a2437532842143219460321082a7539684b5a395738585b421b4a8534253a543a243905240526342753240618421432195602130321082a7539684b5a3957385926585b421b46193 box17606_7_gram27_run64_eq (box17606_7_gram27_run96_eq)))

def box17606_7_gram27 : Tree 12 := .close 109 0x432143a921b882a7a385a87585b4a853a543a2437532842143219460321082a7539684b5a395738585b421b4a8534253a543a243905240526342753240618421432195602130321082a7539684b5a3957385926585b421b46193a85392534253a2439052634284214321956021303210539684b5a3956395926585b421b492538253425390526342842143219560916021303210539684b5926585b421b4925382534253904340526342614282b1842143219560946021303210539684b585b421b4825342536152605240526342403184214321213053103210
private theorem box17606_7_gram27_checked : box17606_7_gram27.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box17606_7_gram27_run (by decide +kernel)

private def box17606_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_7_gram26_right.bind (run row17606Orientation.signs 10 0x6420421021b4b154425340626052403151205310))).map Grid.toRows)
private def box17606_7_gram28_run0 : Option (Grid 12) := box17606_7_gram28_run0Rows.map Grid.ofRows
private theorem box17606_7_gram28_run0_eq : (box17606_7_gram26_right.bind (run row17606Orientation.signs 10 0x6420421021b4b154425340626052403151205310)) = box17606_7_gram28_run0 := by decide +kernel

private theorem box17606_7_gram28_run : box17606_7_gram26_right.bind (run row17606Orientation.signs 10 0x6420421021b4b154425340626052403151205310) = box17606_7_gram28_run0 :=
  box17606_7_gram28_run0_eq

def box17606_7_gram28 : Tree 12 := .close 10 0x6420421021b4b154425340626052403151205310
private theorem box17606_7_gram28_checked : box17606_7_gram28.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box17606_7_gram28_run (by decide +kernel)

def box17606_7_gram26 : Tree 12 := .split 89 0x539684b585b421b482534253634282b18421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b585b421b48253425363428421432121303210539684b521b4825342536342432121303210539621b4425395436342853282b14321946021303210539621b442539143634232104321213032102154425343212130321053b8b32121303210b15421544253324053104310 0 5 (184092476015230) box17606_7_gram27 box17606_7_gram28
private theorem box17606_7_gram26_checked : box17606_7_gram26.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box17606_7_gram26_run box17606_7_gram26_left_eq box17606_7_gram26_right_eq box17606_7_gram27_checked box17606_7_gram28_checked

def box17606_7_gram22 : Tree 12 := .split 13 0x4052403142504310403143104052403142504310403143104052 1 5 (161441581636485) box17606_7_gram23 box17606_7_gram26
private theorem box17606_7_gram22_checked : box17606_7_gram22.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box17606_7_gram22_run box17606_7_gram22_left_eq box17606_7_gram22_right_eq box17606_7_gram23_checked box17606_7_gram26_checked

def box17606_7_gram14 : Tree 12 := .split 0 0x0 0 5 (161441581636485) box17606_7_gram15 box17606_7_gram22
private theorem box17606_7_gram14_checked : box17606_7_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box17606_7_gram14_run box17606_7_gram14_left_eq box17606_7_gram14_right_eq box17606_7_gram15_checked box17606_7_gram22_checked

def box17606_7_gram10 : Tree 12 := .split 0 0x0 1 5 (116139792878994) box17606_7_gram11 box17606_7_gram14
private theorem box17606_7_gram10_checked : box17606_7_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_7_gram10_run box17606_7_gram10_left_eq box17606_7_gram10_right_eq box17606_7_gram11_checked box17606_7_gram14_checked

def box17606_7_gram0 : Tree 12 := .split 2 0x21303210 0 5 (116139792878994) box17606_7_gram1 box17606_7_gram10
private theorem box17606_7_gram0_checked : box17606_7_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_7_start = true :=
  Tree.checkToFrom_split_eq box17606_7_gram0_run box17606_7_gram0_left_eq box17606_7_gram0_right_eq box17606_7_gram1_checked box17606_7_gram10_checked

def box17606_7 : CoherenceTree 12 := .box box17606_7_gram0

theorem box17606_7_checked : box17606_7.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17606_7_gram0)
    box17606_7_start_eq box17606_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
