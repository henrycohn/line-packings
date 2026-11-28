module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17479 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17479_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17479Pattern row17479Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box17479_1_start : Option (Grid 12) := box17479_1_startRows.map Grid.ofRows
private theorem box17479_1_start_eq : (some (angleStart row17479Pattern row17479Cuts (204157319045446, 204526754952379))) = box17479_1_start := by decide +kernel

private def box17479_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_start.bind (run row17479Orientation.signs 1 0x7382))).map Grid.toRows)
private def box17479_1_gram0_run0 : Option (Grid 12) := box17479_1_gram0_run0Rows.map Grid.ofRows
private theorem box17479_1_gram0_run0_eq : (box17479_1_start.bind (run row17479Orientation.signs 1 0x7382)) = box17479_1_gram0_run0 := by decide +kernel

private theorem box17479_1_gram0_run : box17479_1_start.bind (run row17479Orientation.signs 1 0x7382) = box17479_1_gram0_run0 :=
  box17479_1_gram0_run0_eq

private def box17479_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram0_run0 0 0 0 5 (112005162850217) false).map Grid.toRows)
private def box17479_1_gram0_left : Option (Grid 12) := box17479_1_gram0_leftRows.map Grid.ofRows
private theorem box17479_1_gram0_left_eq : splitChild? row17479Orientation.signs box17479_1_gram0_run0 0 0 0 5 (112005162850217) false = box17479_1_gram0_left := by decide +kernel

private def box17479_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram0_run0 0 0 0 5 (112005162850217) true).map Grid.toRows)
private def box17479_1_gram0_right : Option (Grid 12) := box17479_1_gram0_rightRows.map Grid.ofRows
private theorem box17479_1_gram0_right_eq : splitChild? row17479Orientation.signs box17479_1_gram0_run0 0 0 0 5 (112005162850217) true = box17479_1_gram0_right := by decide +kernel

private theorem box17479_1_gram1_run : box17479_1_gram0_left.bind (run row17479Orientation.signs 0 0x0) = box17479_1_gram0_left :=
  run_from_zero row17479Orientation.signs 0 box17479_1_gram0_left

private def box17479_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram0_left 0 0 1 5 (112005162850217) false).map Grid.toRows)
private def box17479_1_gram1_left : Option (Grid 12) := box17479_1_gram1_leftRows.map Grid.ofRows
private theorem box17479_1_gram1_left_eq : splitChild? row17479Orientation.signs box17479_1_gram0_left 0 0 1 5 (112005162850217) false = box17479_1_gram1_left := by decide +kernel

private def box17479_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram0_left 0 0 1 5 (112005162850217) true).map Grid.toRows)
private def box17479_1_gram1_right : Option (Grid 12) := box17479_1_gram1_rightRows.map Grid.ofRows
private theorem box17479_1_gram1_right_eq : splitChild? row17479Orientation.signs box17479_1_gram0_left 0 0 1 5 (112005162850217) true = box17479_1_gram1_right := by decide +kernel

private def box17479_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram1_left.bind (run row17479Orientation.signs 31 0x95839853987287b19560975092507150531095a7509797a57095759095609750509797a570959265956095b4b9a4ba51b54194604031438184b551b4b581))).map Grid.toRows)
private def box17479_1_gram2_run0 : Option (Grid 12) := box17479_1_gram2_run0Rows.map Grid.ofRows
private theorem box17479_1_gram2_run0_eq : (box17479_1_gram1_left.bind (run row17479Orientation.signs 31 0x95839853987287b19560975092507150531095a7509797a57095759095609750509797a570959265956095b4b9a4ba51b54194604031438184b551b4b581)) = box17479_1_gram2_run0 := by decide +kernel

private theorem box17479_1_gram2_run : box17479_1_gram1_left.bind (run row17479Orientation.signs 31 0x95839853987287b19560975092507150531095a7509797a57095759095609750509797a570959265956095b4b9a4ba51b54194604031438184b551b4b581) = box17479_1_gram2_run0 :=
  box17479_1_gram2_run0_eq

def box17479_1_gram2 : Tree 12 := .close 31 0x95839853987287b19560975092507150531095a7509797a57095759095609750509797a570959265956095b4b9a4ba51b54194604031438184b551b4b581
private theorem box17479_1_gram2_checked : box17479_1_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box17479_1_gram2_run (by decide +kernel)

private def box17479_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram1_right.bind (run row17479Orientation.signs 32 0x875287b1759095607120509797a57095907560527590956097502150509797a57095956095404051502194602130512032104051213051203210213032102150))).map Grid.toRows)
private def box17479_1_gram3_run0 : Option (Grid 12) := box17479_1_gram3_run0Rows.map Grid.ofRows
private theorem box17479_1_gram3_run0_eq : (box17479_1_gram1_right.bind (run row17479Orientation.signs 32 0x875287b1759095607120509797a57095907560527590956097502150509797a57095956095404051502194602130512032104051213051203210213032102150)) = box17479_1_gram3_run0 := by decide +kernel

private theorem box17479_1_gram3_run : box17479_1_gram1_right.bind (run row17479Orientation.signs 32 0x875287b1759095607120509797a57095907560527590956097502150509797a57095956095404051502194602130512032104051213051203210213032102150) = box17479_1_gram3_run0 :=
  box17479_1_gram3_run0_eq

def box17479_1_gram3 : Tree 12 := .close 32 0x875287b1759095607120509797a57095907560527590956097502150509797a57095956095404051502194602130512032104051213051203210213032102150
private theorem box17479_1_gram3_checked : box17479_1_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box17479_1_gram3_run (by decide +kernel)

def box17479_1_gram1 : Tree 12 := .split 0 0x0 1 5 (112005162850217) box17479_1_gram2 box17479_1_gram3
private theorem box17479_1_gram1_checked : box17479_1_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_1_gram1_run box17479_1_gram1_left_eq box17479_1_gram1_right_eq box17479_1_gram2_checked box17479_1_gram3_checked

private theorem box17479_1_gram4_run : box17479_1_gram0_right.bind (run row17479Orientation.signs 0 0x0) = box17479_1_gram0_right :=
  run_from_zero row17479Orientation.signs 0 box17479_1_gram0_right

private def box17479_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram0_right 0 0 1 5 (112005162850217) false).map Grid.toRows)
private def box17479_1_gram4_left : Option (Grid 12) := box17479_1_gram4_leftRows.map Grid.ofRows
private theorem box17479_1_gram4_left_eq : splitChild? row17479Orientation.signs box17479_1_gram0_right 0 0 1 5 (112005162850217) false = box17479_1_gram4_left := by decide +kernel

private def box17479_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram0_right 0 0 1 5 (112005162850217) true).map Grid.toRows)
private def box17479_1_gram4_right : Option (Grid 12) := box17479_1_gram4_rightRows.map Grid.ofRows
private theorem box17479_1_gram4_right_eq : splitChild? row17479Orientation.signs box17479_1_gram0_right 0 0 1 5 (112005162850217) true = box17479_1_gram4_right := by decide +kernel

private def box17479_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram4_left.bind (run row17479Orientation.signs 31 0x605291a4619350414031946063404310b28795b4b9a491a461526052504140319460215043106052ba51405150414031431051b440314310a154b5814051))).map Grid.toRows)
private def box17479_1_gram5_run0 : Option (Grid 12) := box17479_1_gram5_run0Rows.map Grid.ofRows
private theorem box17479_1_gram5_run0_eq : (box17479_1_gram4_left.bind (run row17479Orientation.signs 31 0x605291a4619350414031946063404310b28795b4b9a491a461526052504140319460215043106052ba51405150414031431051b440314310a154b5814051)) = box17479_1_gram5_run0 := by decide +kernel

private theorem box17479_1_gram5_run : box17479_1_gram4_left.bind (run row17479Orientation.signs 31 0x605291a4619350414031946063404310b28795b4b9a491a461526052504140319460215043106052ba51405150414031431051b440314310a154b5814051) = box17479_1_gram5_run0 :=
  box17479_1_gram5_run0_eq

private def box17479_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram5_run0 0 0 0 5 (148062408977023) false).map Grid.toRows)
private def box17479_1_gram5_left : Option (Grid 12) := box17479_1_gram5_leftRows.map Grid.ofRows
private theorem box17479_1_gram5_left_eq : splitChild? row17479Orientation.signs box17479_1_gram5_run0 0 0 0 5 (148062408977023) false = box17479_1_gram5_left := by decide +kernel

private def box17479_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram5_run0 0 0 0 5 (148062408977023) true).map Grid.toRows)
private def box17479_1_gram5_right : Option (Grid 12) := box17479_1_gram5_rightRows.map Grid.ofRows
private theorem box17479_1_gram5_right_eq : splitChild? row17479Orientation.signs box17479_1_gram5_run0 0 0 0 5 (148062408977023) true = box17479_1_gram5_right := by decide +kernel

private def box17479_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram5_left.bind (run row17479Orientation.signs 32 0x50a450a2a562a652a0524061a690a2b7a0b7a295b095a09570959265b064b9546193b972b281ba5195609460516097509250615021506310b28797a59265b154b0546193519387b261526052b281b541a041539095609160615021506340))).map Grid.toRows)
private def box17479_1_gram6_run0 : Option (Grid 12) := box17479_1_gram6_run0Rows.map Grid.ofRows
private theorem box17479_1_gram6_run0_eq : (box17479_1_gram5_left.bind (run row17479Orientation.signs 32 0x50a450a2a562a652a0524061a690a2b7a0b7a295b095a09570959265b064b9546193b972b281ba5195609460516097509250615021506310b28797a59265b154b0546193519387b261526052b281b541a041539095609160615021506340)) = box17479_1_gram6_run0 := by decide +kernel

private def box17479_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram6_run0.bind (run row17479Orientation.signs 15 0x50a450a2a562a652a0524061a690a2b7a0b7a295b095a09570959265b064))).map Grid.toRows)
private def box17479_1_gram6_run32 : Option (Grid 12) := box17479_1_gram6_run32Rows.map Grid.ofRows
private theorem box17479_1_gram6_run32_eq : (box17479_1_gram6_run0.bind (run row17479Orientation.signs 15 0x50a450a2a562a652a0524061a690a2b7a0b7a295b095a09570959265b064)) = box17479_1_gram6_run32 := by decide +kernel

private theorem box17479_1_gram6_run : box17479_1_gram5_left.bind (run row17479Orientation.signs 47 0x50a450a2a562a652a0524061a690a2b7a0b7a295b095a09570959265b064b9546193b972b281ba5195609460516097509250615021506310b28797a59265b154b0546193519387b261526052b281b541a041539095609160615021506340) = box17479_1_gram6_run32 :=
  run_from_eq row17479Orientation.signs 32 15 0x50a450a2a562a652a0524061a690a2b7a0b7a295b095a09570959265b064b9546193b972b281ba5195609460516097509250615021506310b28797a59265b154b0546193519387b261526052b281b541a041539095609160615021506340 box17479_1_gram6_run0_eq (box17479_1_gram6_run32_eq)

def box17479_1_gram6 : Tree 12 := .close 47 0x50a450a2a562a652a0524061a690a2b7a0b7a295b095a09570959265b064b9546193b972b281ba5195609460516097509250615021506310b28797a59265b154b0546193519387b261526052b281b541a041539095609160615021506340
private theorem box17479_1_gram6_checked : box17479_1_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box17479_1_gram6_run (by decide +kernel)

private def box17479_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram5_right.bind (run row17479Orientation.signs 19 0x95209265904350414031928095609460983095304310806595b460524051b541504140314310))).map Grid.toRows)
private def box17479_1_gram7_run0 : Option (Grid 12) := box17479_1_gram7_run0Rows.map Grid.ofRows
private theorem box17479_1_gram7_run0_eq : (box17479_1_gram5_right.bind (run row17479Orientation.signs 19 0x95209265904350414031928095609460983095304310806595b460524051b541504140314310)) = box17479_1_gram7_run0 := by decide +kernel

private theorem box17479_1_gram7_run : box17479_1_gram5_right.bind (run row17479Orientation.signs 19 0x95209265904350414031928095609460983095304310806595b460524051b541504140314310) = box17479_1_gram7_run0 :=
  box17479_1_gram7_run0_eq

def box17479_1_gram7 : Tree 12 := .close 19 0x95209265904350414031928095609460983095304310806595b460524051b541504140314310
private theorem box17479_1_gram7_checked : box17479_1_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box17479_1_gram7_run (by decide +kernel)

def box17479_1_gram5 : Tree 12 := .split 31 0x605291a4619350414031946063404310b28795b4b9a491a461526052504140319460215043106052ba51405150414031431051b440314310a154b5814051 0 5 (148062408977023) box17479_1_gram6 box17479_1_gram7
private theorem box17479_1_gram5_checked : box17479_1_gram5.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box17479_1_gram5_run box17479_1_gram5_left_eq box17479_1_gram5_right_eq box17479_1_gram6_checked box17479_1_gram7_checked

private def box17479_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram4_right.bind (run row17479Orientation.signs 14 0x87b2b28121303210b28787b26152b28121303210b287213032102185))).map Grid.toRows)
private def box17479_1_gram8_run0 : Option (Grid 12) := box17479_1_gram8_run0Rows.map Grid.ofRows
private theorem box17479_1_gram8_run0_eq : (box17479_1_gram4_right.bind (run row17479Orientation.signs 14 0x87b2b28121303210b28787b26152b28121303210b287213032102185)) = box17479_1_gram8_run0 := by decide +kernel

private theorem box17479_1_gram8_run : box17479_1_gram4_right.bind (run row17479Orientation.signs 14 0x87b2b28121303210b28787b26152b28121303210b287213032102185) = box17479_1_gram8_run0 :=
  box17479_1_gram8_run0_eq

private def box17479_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram8_run0 0 0 0 5 (158265958901298) false).map Grid.toRows)
private def box17479_1_gram8_left : Option (Grid 12) := box17479_1_gram8_leftRows.map Grid.ofRows
private theorem box17479_1_gram8_left_eq : splitChild? row17479Orientation.signs box17479_1_gram8_run0 0 0 0 5 (158265958901298) false = box17479_1_gram8_left := by decide +kernel

private def box17479_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram8_run0 0 0 0 5 (158265958901298) true).map Grid.toRows)
private def box17479_1_gram8_right : Option (Grid 12) := box17479_1_gram8_rightRows.map Grid.ofRows
private theorem box17479_1_gram8_right_eq : splitChild? row17479Orientation.signs box17479_1_gram8_run0 0 0 0 5 (158265958901298) true = box17479_1_gram8_right := by decide +kernel

private def box17479_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram8_left.bind (run row17479Orientation.signs 6 0x956095629260612060525310))).map Grid.toRows)
private def box17479_1_gram9_run0 : Option (Grid 12) := box17479_1_gram9_run0Rows.map Grid.ofRows
private theorem box17479_1_gram9_run0_eq : (box17479_1_gram8_left.bind (run row17479Orientation.signs 6 0x956095629260612060525310)) = box17479_1_gram9_run0 := by decide +kernel

private theorem box17479_1_gram9_run : box17479_1_gram8_left.bind (run row17479Orientation.signs 6 0x956095629260612060525310) = box17479_1_gram9_run0 :=
  box17479_1_gram9_run0_eq

private def box17479_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram9_run0 0 0 1 5 (154407626630721) false).map Grid.toRows)
private def box17479_1_gram9_left : Option (Grid 12) := box17479_1_gram9_leftRows.map Grid.ofRows
private theorem box17479_1_gram9_left_eq : splitChild? row17479Orientation.signs box17479_1_gram9_run0 0 0 1 5 (154407626630721) false = box17479_1_gram9_left := by decide +kernel

private def box17479_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram9_run0 0 0 1 5 (154407626630721) true).map Grid.toRows)
private def box17479_1_gram9_right : Option (Grid 12) := box17479_1_gram9_rightRows.map Grid.ofRows
private theorem box17479_1_gram9_right_eq : splitChild? row17479Orientation.signs box17479_1_gram9_run0 0 0 1 5 (154407626630721) true = box17479_1_gram9_right := by decide +kernel

private def box17479_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram9_left.bind (run row17479Orientation.signs 27 0x7395709561939250631097a5619395609052631092656193956090529265956090526310926595609052926595609052926591506150))).map Grid.toRows)
private def box17479_1_gram10_run0 : Option (Grid 12) := box17479_1_gram10_run0Rows.map Grid.ofRows
private theorem box17479_1_gram10_run0_eq : (box17479_1_gram9_left.bind (run row17479Orientation.signs 27 0x7395709561939250631097a5619395609052631092656193956090529265956090526310926595609052926595609052926591506150)) = box17479_1_gram10_run0 := by decide +kernel

private theorem box17479_1_gram10_run : box17479_1_gram9_left.bind (run row17479Orientation.signs 27 0x7395709561939250631097a5619395609052631092656193956090529265956090526310926595609052926595609052926591506150) = box17479_1_gram10_run0 :=
  box17479_1_gram10_run0_eq

private def box17479_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram10_run0 0 0 0 5 (135135560875757) false).map Grid.toRows)
private def box17479_1_gram10_left : Option (Grid 12) := box17479_1_gram10_leftRows.map Grid.ofRows
private theorem box17479_1_gram10_left_eq : splitChild? row17479Orientation.signs box17479_1_gram10_run0 0 0 0 5 (135135560875757) false = box17479_1_gram10_left := by decide +kernel

private def box17479_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_1_gram10_run0 0 0 0 5 (135135560875757) true).map Grid.toRows)
private def box17479_1_gram10_right : Option (Grid 12) := box17479_1_gram10_rightRows.map Grid.ofRows
private theorem box17479_1_gram10_right_eq : splitChild? row17479Orientation.signs box17479_1_gram10_run0 0 0 0 5 (135135560875757) true = box17479_1_gram10_right := by decide +kernel

private def box17479_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram10_left.bind (run row17479Orientation.signs 15 0x6097709697a576857692605287b186517590956097509250715061507130))).map Grid.toRows)
private def box17479_1_gram11_run0 : Option (Grid 12) := box17479_1_gram11_run0Rows.map Grid.ofRows
private theorem box17479_1_gram11_run0_eq : (box17479_1_gram10_left.bind (run row17479Orientation.signs 15 0x6097709697a576857692605287b186517590956097509250715061507130)) = box17479_1_gram11_run0 := by decide +kernel

private theorem box17479_1_gram11_run : box17479_1_gram10_left.bind (run row17479Orientation.signs 15 0x6097709697a576857692605287b186517590956097509250715061507130) = box17479_1_gram11_run0 :=
  box17479_1_gram11_run0_eq

def box17479_1_gram11 : Tree 12 := .close 15 0x6097709697a576857692605287b186517590956097509250715061507130
private theorem box17479_1_gram11_checked : box17479_1_gram11.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box17479_1_gram11_run (by decide +kernel)

private def box17479_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram10_right.bind (run row17479Orientation.signs 32 0x98709860872082b78096709697a576858675876580658693985397537692738270829872956290528052605287b1b28197509250715021507130952063105310))).map Grid.toRows)
private def box17479_1_gram12_run0 : Option (Grid 12) := box17479_1_gram12_run0Rows.map Grid.ofRows
private theorem box17479_1_gram12_run0_eq : (box17479_1_gram10_right.bind (run row17479Orientation.signs 32 0x98709860872082b78096709697a576858675876580658693985397537692738270829872956290528052605287b1b28197509250715021507130952063105310)) = box17479_1_gram12_run0 := by decide +kernel

private theorem box17479_1_gram12_run : box17479_1_gram10_right.bind (run row17479Orientation.signs 32 0x98709860872082b78096709697a576858675876580658693985397537692738270829872956290528052605287b1b28197509250715021507130952063105310) = box17479_1_gram12_run0 :=
  box17479_1_gram12_run0_eq

def box17479_1_gram12 : Tree 12 := .close 32 0x98709860872082b78096709697a576858675876580658693985397537692738270829872956290528052605287b1b28197509250715021507130952063105310
private theorem box17479_1_gram12_checked : box17479_1_gram12.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box17479_1_gram12_run (by decide +kernel)

def box17479_1_gram10 : Tree 12 := .split 27 0x7395709561939250631097a5619395609052631092656193956090529265956090526310926595609052926595609052926591506150 0 5 (135135560875757) box17479_1_gram11 box17479_1_gram12
private theorem box17479_1_gram10_checked : box17479_1_gram10.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box17479_1_gram10_run box17479_1_gram10_left_eq box17479_1_gram10_right_eq box17479_1_gram11_checked box17479_1_gram12_checked

private def box17479_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram9_right.bind (run row17479Orientation.signs 2 0x31202185))).map Grid.toRows)
private def box17479_1_gram13_run0 : Option (Grid 12) := box17479_1_gram13_run0Rows.map Grid.ofRows
private theorem box17479_1_gram13_run0_eq : (box17479_1_gram9_right.bind (run row17479Orientation.signs 2 0x31202185)) = box17479_1_gram13_run0 := by decide +kernel

private theorem box17479_1_gram13_run : box17479_1_gram9_right.bind (run row17479Orientation.signs 2 0x31202185) = box17479_1_gram13_run0 :=
  box17479_1_gram13_run0_eq

def box17479_1_gram13 : Tree 12 := .close 2 0x31202185
private theorem box17479_1_gram13_checked : box17479_1_gram13.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box17479_1_gram13_run (by decide +kernel)

def box17479_1_gram9 : Tree 12 := .split 6 0x956095629260612060525310 1 5 (154407626630721) box17479_1_gram10 box17479_1_gram13
private theorem box17479_1_gram9_checked : box17479_1_gram9.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box17479_1_gram9_run box17479_1_gram9_left_eq box17479_1_gram9_right_eq box17479_1_gram10_checked box17479_1_gram13_checked

private def box17479_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_1_gram8_right.bind (run row17479Orientation.signs 4 0x5296928080529530))).map Grid.toRows)
private def box17479_1_gram14_run0 : Option (Grid 12) := box17479_1_gram14_run0Rows.map Grid.ofRows
private theorem box17479_1_gram14_run0_eq : (box17479_1_gram8_right.bind (run row17479Orientation.signs 4 0x5296928080529530)) = box17479_1_gram14_run0 := by decide +kernel

private theorem box17479_1_gram14_run : box17479_1_gram8_right.bind (run row17479Orientation.signs 4 0x5296928080529530) = box17479_1_gram14_run0 :=
  box17479_1_gram14_run0_eq

def box17479_1_gram14 : Tree 12 := .close 4 0x5296928080529530
private theorem box17479_1_gram14_checked : box17479_1_gram14.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box17479_1_gram14_run (by decide +kernel)

def box17479_1_gram8 : Tree 12 := .split 14 0x87b2b28121303210b28787b26152b28121303210b287213032102185 0 5 (158265958901298) box17479_1_gram9 box17479_1_gram14
private theorem box17479_1_gram8_checked : box17479_1_gram8.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box17479_1_gram8_run box17479_1_gram8_left_eq box17479_1_gram8_right_eq box17479_1_gram9_checked box17479_1_gram14_checked

def box17479_1_gram4 : Tree 12 := .split 0 0x0 1 5 (112005162850217) box17479_1_gram5 box17479_1_gram8
private theorem box17479_1_gram4_checked : box17479_1_gram4.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_1_gram4_run box17479_1_gram4_left_eq box17479_1_gram4_right_eq box17479_1_gram5_checked box17479_1_gram8_checked

def box17479_1_gram0 : Tree 12 := .split 1 0x7382 0 5 (112005162850217) box17479_1_gram1 box17479_1_gram4
private theorem box17479_1_gram0_checked : box17479_1_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_1_start = true :=
  Tree.checkToFrom_split_eq box17479_1_gram0_run box17479_1_gram0_left_eq box17479_1_gram0_right_eq box17479_1_gram1_checked box17479_1_gram4_checked

def box17479_1 : CoherenceTree 12 := .box box17479_1_gram0

theorem box17479_1_checked : box17479_1.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box17479_1_gram0)
    box17479_1_start_eq box17479_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
