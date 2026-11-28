module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17479 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17479_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17479Pattern row17479Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box17479_3_start : Option (Grid 12) := box17479_3_startRows.map Grid.ofRows
private theorem box17479_3_start_eq : (some (angleStart row17479Pattern row17479Cuts (204896190859312, 205265626766245))) = box17479_3_start := by decide +kernel

private theorem box17479_3_gram0_run : box17479_3_start.bind (run row17479Orientation.signs 0 0x0) = box17479_3_start :=
  run_from_zero row17479Orientation.signs 0 box17479_3_start

private def box17479_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_start 0 0 0 5 (113378073571005) false).map Grid.toRows)
private def box17479_3_gram0_left : Option (Grid 12) := box17479_3_gram0_leftRows.map Grid.ofRows
private theorem box17479_3_gram0_left_eq : splitChild? row17479Orientation.signs box17479_3_start 0 0 0 5 (113378073571005) false = box17479_3_gram0_left := by decide +kernel

private def box17479_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_start 0 0 0 5 (113378073571005) true).map Grid.toRows)
private def box17479_3_gram0_right : Option (Grid 12) := box17479_3_gram0_rightRows.map Grid.ofRows
private theorem box17479_3_gram0_right_eq : splitChild? row17479Orientation.signs box17479_3_start 0 0 0 5 (113378073571005) true = box17479_3_gram0_right := by decide +kernel

private theorem box17479_3_gram1_run : box17479_3_gram0_left.bind (run row17479Orientation.signs 0 0x0) = box17479_3_gram0_left :=
  run_from_zero row17479Orientation.signs 0 box17479_3_gram0_left

private def box17479_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram0_left 0 0 1 5 (113378073571005) false).map Grid.toRows)
private def box17479_3_gram1_left : Option (Grid 12) := box17479_3_gram1_leftRows.map Grid.ofRows
private theorem box17479_3_gram1_left_eq : splitChild? row17479Orientation.signs box17479_3_gram0_left 0 0 1 5 (113378073571005) false = box17479_3_gram1_left := by decide +kernel

private def box17479_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram0_left 0 0 1 5 (113378073571005) true).map Grid.toRows)
private def box17479_3_gram1_right : Option (Grid 12) := box17479_3_gram1_rightRows.map Grid.ofRows
private theorem box17479_3_gram1_right_eq : splitChild? row17479Orientation.signs box17479_3_gram0_left 0 0 1 5 (113378073571005) true = box17479_3_gram1_right := by decide +kernel

private theorem box17479_3_gram2_run : box17479_3_gram1_left.bind (run row17479Orientation.signs 0 0x0) = box17479_3_gram1_left :=
  run_from_zero row17479Orientation.signs 0 box17479_3_gram1_left

private def box17479_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram1_left 0 0 0 5 (67434296973385) false).map Grid.toRows)
private def box17479_3_gram2_left : Option (Grid 12) := box17479_3_gram2_leftRows.map Grid.ofRows
private theorem box17479_3_gram2_left_eq : splitChild? row17479Orientation.signs box17479_3_gram1_left 0 0 0 5 (67434296973385) false = box17479_3_gram2_left := by decide +kernel

private def box17479_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram1_left 0 0 0 5 (67434296973385) true).map Grid.toRows)
private def box17479_3_gram2_right : Option (Grid 12) := box17479_3_gram2_rightRows.map Grid.ofRows
private theorem box17479_3_gram2_right_eq : splitChild? row17479Orientation.signs box17479_3_gram1_left 0 0 0 5 (67434296973385) true = box17479_3_gram2_right := by decide +kernel

private def box17479_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram2_left.bind (run row17479Orientation.signs 5 0x9750509797a570529560))).map Grid.toRows)
private def box17479_3_gram3_run0 : Option (Grid 12) := box17479_3_gram3_run0Rows.map Grid.ofRows
private theorem box17479_3_gram3_run0_eq : (box17479_3_gram2_left.bind (run row17479Orientation.signs 5 0x9750509797a570529560)) = box17479_3_gram3_run0 := by decide +kernel

private theorem box17479_3_gram3_run : box17479_3_gram2_left.bind (run row17479Orientation.signs 5 0x9750509797a570529560) = box17479_3_gram3_run0 :=
  box17479_3_gram3_run0_eq

def box17479_3_gram3 : Tree 12 := .close 5 0x9750509797a570529560
private theorem box17479_3_gram3_checked : box17479_3_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box17479_3_gram3_run (by decide +kernel)

private def box17479_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram2_right.bind (run row17479Orientation.signs 8 0x509797a570527590975097a595606052))).map Grid.toRows)
private def box17479_3_gram4_run0 : Option (Grid 12) := box17479_3_gram4_run0Rows.map Grid.ofRows
private theorem box17479_3_gram4_run0_eq : (box17479_3_gram2_right.bind (run row17479Orientation.signs 8 0x509797a570527590975097a595606052)) = box17479_3_gram4_run0 := by decide +kernel

private theorem box17479_3_gram4_run : box17479_3_gram2_right.bind (run row17479Orientation.signs 8 0x509797a570527590975097a595606052) = box17479_3_gram4_run0 :=
  box17479_3_gram4_run0_eq

def box17479_3_gram4 : Tree 12 := .close 8 0x509797a570527590975097a595606052
private theorem box17479_3_gram4_checked : box17479_3_gram4.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box17479_3_gram4_run (by decide +kernel)

def box17479_3_gram2 : Tree 12 := .split 0 0x0 0 5 (67434296973385) box17479_3_gram3 box17479_3_gram4
private theorem box17479_3_gram2_checked : box17479_3_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_3_gram2_run box17479_3_gram2_left_eq box17479_3_gram2_right_eq box17479_3_gram3_checked box17479_3_gram4_checked

private def box17479_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram1_right.bind (run row17479Orientation.signs 24 0xa375213073203210709597a5956021509540425140515021946051204051213051203210502121303210213032102150))).map Grid.toRows)
private def box17479_3_gram5_run0 : Option (Grid 12) := box17479_3_gram5_run0Rows.map Grid.ofRows
private theorem box17479_3_gram5_run0_eq : (box17479_3_gram1_right.bind (run row17479Orientation.signs 24 0xa375213073203210709597a5956021509540425140515021946051204051213051203210502121303210213032102150)) = box17479_3_gram5_run0 := by decide +kernel

private theorem box17479_3_gram5_run : box17479_3_gram1_right.bind (run row17479Orientation.signs 24 0xa375213073203210709597a5956021509540425140515021946051204051213051203210502121303210213032102150) = box17479_3_gram5_run0 :=
  box17479_3_gram5_run0_eq

private def box17479_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram5_run0 0 0 0 5 (75966028664339) false).map Grid.toRows)
private def box17479_3_gram5_left : Option (Grid 12) := box17479_3_gram5_leftRows.map Grid.ofRows
private theorem box17479_3_gram5_left_eq : splitChild? row17479Orientation.signs box17479_3_gram5_run0 0 0 0 5 (75966028664339) false = box17479_3_gram5_left := by decide +kernel

private def box17479_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram5_run0 0 0 0 5 (75966028664339) true).map Grid.toRows)
private def box17479_3_gram5_right : Option (Grid 12) := box17479_3_gram5_rightRows.map Grid.ofRows
private theorem box17479_3_gram5_right_eq : splitChild? row17479Orientation.signs box17479_3_gram5_run0 0 0 0 5 (75966028664339) true = box17479_3_gram5_right := by decide +kernel

private def box17479_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram5_left.bind (run row17479Orientation.signs 7 0xa095a075a0434321759095602150))).map Grid.toRows)
private def box17479_3_gram6_run0 : Option (Grid 12) := box17479_3_gram6_run0Rows.map Grid.ofRows
private theorem box17479_3_gram6_run0_eq : (box17479_3_gram5_left.bind (run row17479Orientation.signs 7 0xa095a075a0434321759095602150)) = box17479_3_gram6_run0 := by decide +kernel

private theorem box17479_3_gram6_run : box17479_3_gram5_left.bind (run row17479Orientation.signs 7 0xa095a075a0434321759095602150) = box17479_3_gram6_run0 :=
  box17479_3_gram6_run0_eq

def box17479_3_gram6 : Tree 12 := .close 7 0xa095a075a0434321759095602150
private theorem box17479_3_gram6_checked : box17479_3_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box17479_3_gram6_run (by decide +kernel)

private def box17479_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram5_right.bind (run row17479Orientation.signs 32 0x319797a573a5a39591755174715474a373827182813287b1432175909560975021307120321074a997a58795a395739560524251956097502150213053103210))).map Grid.toRows)
private def box17479_3_gram7_run0 : Option (Grid 12) := box17479_3_gram7_run0Rows.map Grid.ofRows
private theorem box17479_3_gram7_run0_eq : (box17479_3_gram5_right.bind (run row17479Orientation.signs 32 0x319797a573a5a39591755174715474a373827182813287b1432175909560975021307120321074a997a58795a395739560524251956097502150213053103210)) = box17479_3_gram7_run0 := by decide +kernel

private theorem box17479_3_gram7_run : box17479_3_gram5_right.bind (run row17479Orientation.signs 32 0x319797a573a5a39591755174715474a373827182813287b1432175909560975021307120321074a997a58795a395739560524251956097502150213053103210) = box17479_3_gram7_run0 :=
  box17479_3_gram7_run0_eq

def box17479_3_gram7 : Tree 12 := .close 32 0x319797a573a5a39591755174715474a373827182813287b1432175909560975021307120321074a997a58795a395739560524251956097502150213053103210
private theorem box17479_3_gram7_checked : box17479_3_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box17479_3_gram7_run (by decide +kernel)

def box17479_3_gram5 : Tree 12 := .split 24 0xa375213073203210709597a5956021509540425140515021946051204051213051203210502121303210213032102150 0 5 (75966028664339) box17479_3_gram6 box17479_3_gram7
private theorem box17479_3_gram5_checked : box17479_3_gram5.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box17479_3_gram5_run box17479_3_gram5_left_eq box17479_3_gram5_right_eq box17479_3_gram6_checked box17479_3_gram7_checked

def box17479_3_gram1 : Tree 12 := .split 0 0x0 1 5 (113378073571005) box17479_3_gram2 box17479_3_gram5
private theorem box17479_3_gram1_checked : box17479_3_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_3_gram1_run box17479_3_gram1_left_eq box17479_3_gram1_right_eq box17479_3_gram2_checked box17479_3_gram5_checked

private theorem box17479_3_gram8_run : box17479_3_gram0_right.bind (run row17479Orientation.signs 0 0x0) = box17479_3_gram0_right :=
  run_from_zero row17479Orientation.signs 0 box17479_3_gram0_right

private def box17479_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram0_right 0 0 1 5 (113378073571005) false).map Grid.toRows)
private def box17479_3_gram8_left : Option (Grid 12) := box17479_3_gram8_leftRows.map Grid.ofRows
private theorem box17479_3_gram8_left_eq : splitChild? row17479Orientation.signs box17479_3_gram0_right 0 0 1 5 (113378073571005) false = box17479_3_gram8_left := by decide +kernel

private def box17479_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram0_right 0 0 1 5 (113378073571005) true).map Grid.toRows)
private def box17479_3_gram8_right : Option (Grid 12) := box17479_3_gram8_rightRows.map Grid.ofRows
private theorem box17479_3_gram8_right_eq : splitChild? row17479Orientation.signs box17479_3_gram0_right 0 0 1 5 (113378073571005) true = box17479_3_gram8_right := by decide +kernel

private def box17479_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram8_left.bind (run row17479Orientation.signs 3 0x4031a1544051))).map Grid.toRows)
private def box17479_3_gram9_run0 : Option (Grid 12) := box17479_3_gram9_run0Rows.map Grid.ofRows
private theorem box17479_3_gram9_run0_eq : (box17479_3_gram8_left.bind (run row17479Orientation.signs 3 0x4031a1544051)) = box17479_3_gram9_run0 := by decide +kernel

private theorem box17479_3_gram9_run : box17479_3_gram8_left.bind (run row17479Orientation.signs 3 0x4031a1544051) = box17479_3_gram9_run0 :=
  box17479_3_gram9_run0_eq

private def box17479_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram9_run0 0 0 1 5 (67434296973385) false).map Grid.toRows)
private def box17479_3_gram9_left : Option (Grid 12) := box17479_3_gram9_leftRows.map Grid.ofRows
private theorem box17479_3_gram9_left_eq : splitChild? row17479Orientation.signs box17479_3_gram9_run0 0 0 1 5 (67434296973385) false = box17479_3_gram9_left := by decide +kernel

private def box17479_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram9_run0 0 0 1 5 (67434296973385) true).map Grid.toRows)
private def box17479_3_gram9_right : Option (Grid 12) := box17479_3_gram9_rightRows.map Grid.ofRows
private theorem box17479_3_gram9_right_eq : splitChild? row17479Orientation.signs box17479_3_gram9_run0 0 0 1 5 (67434296973385) true = box17479_3_gram9_right := by decide +kernel

private def box17479_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram9_left.bind (run row17479Orientation.signs 2 0xb154b581))).map Grid.toRows)
private def box17479_3_gram10_run0 : Option (Grid 12) := box17479_3_gram10_run0Rows.map Grid.ofRows
private theorem box17479_3_gram10_run0_eq : (box17479_3_gram9_left.bind (run row17479Orientation.signs 2 0xb154b581)) = box17479_3_gram10_run0 := by decide +kernel

private theorem box17479_3_gram10_run : box17479_3_gram9_left.bind (run row17479Orientation.signs 2 0xb154b581) = box17479_3_gram10_run0 :=
  box17479_3_gram10_run0_eq

def box17479_3_gram10 : Tree 12 := .close 2 0xb154b581
private theorem box17479_3_gram10_checked : box17479_3_gram10.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box17479_3_gram10_run (by decide +kernel)

private def box17479_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram9_right.bind (run row17479Orientation.signs 20 0x95b4b9a4605250414031431091a44031946043106052ba51504140314310b5814051b54140314310))).map Grid.toRows)
private def box17479_3_gram11_run0 : Option (Grid 12) := box17479_3_gram11_run0Rows.map Grid.ofRows
private theorem box17479_3_gram11_run0_eq : (box17479_3_gram9_right.bind (run row17479Orientation.signs 20 0x95b4b9a4605250414031431091a44031946043106052ba51504140314310b5814051b54140314310)) = box17479_3_gram11_run0 := by decide +kernel

private theorem box17479_3_gram11_run : box17479_3_gram9_right.bind (run row17479Orientation.signs 20 0x95b4b9a4605250414031431091a44031946043106052ba51504140314310b5814051b54140314310) = box17479_3_gram11_run0 :=
  box17479_3_gram11_run0_eq

private def box17479_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram11_run0 0 0 0 5 (146410324192098) false).map Grid.toRows)
private def box17479_3_gram11_left : Option (Grid 12) := box17479_3_gram11_leftRows.map Grid.ofRows
private theorem box17479_3_gram11_left_eq : splitChild? row17479Orientation.signs box17479_3_gram11_run0 0 0 0 5 (146410324192098) false = box17479_3_gram11_left := by decide +kernel

private def box17479_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram11_run0 0 0 0 5 (146410324192098) true).map Grid.toRows)
private def box17479_3_gram11_right : Option (Grid 12) := box17479_3_gram11_rightRows.map Grid.ofRows
private theorem box17479_3_gram11_right_eq : splitChild? row17479Orientation.signs box17479_3_gram11_run0 0 0 0 5 (146410324192098) true = box17479_3_gram11_right := by decide +kernel

private def box17479_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram11_left.bind (run row17479Orientation.signs 32 0xa6b4b6a4ba64b681b671ba61a69061508610a0b77095b1a4b0646193a14376927182b672b072a13287b176b1b681b281ba514051b641b54143219560516021609750715061502150324086106310b2a797a5a395a2957095b68592656193519387b27692a182905253909560a3509250425091506150712086106310a2b7b28797a5a09592658065a8b46193425361526052b281a04140318421956042502150634053104310))).map Grid.toRows)
private def box17479_3_gram12_run0 : Option (Grid 12) := box17479_3_gram12_run0Rows.map Grid.ofRows
private theorem box17479_3_gram12_run0_eq : (box17479_3_gram11_left.bind (run row17479Orientation.signs 32 0xa6b4b6a4ba64b681b671ba61a69061508610a0b77095b1a4b0646193a14376927182b672b072a13287b176b1b681b281ba514051b641b54143219560516021609750715061502150324086106310b2a797a5a395a2957095b68592656193519387b27692a182905253909560a3509250425091506150712086106310a2b7b28797a5a09592658065a8b46193425361526052b281a04140318421956042502150634053104310)) = box17479_3_gram12_run0 := by decide +kernel

private def box17479_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram12_run0.bind (run row17479Orientation.signs 32 0xa6b4b6a4ba64b681b671ba61a69061508610a0b77095b1a4b0646193a14376927182b672b072a13287b176b1b681b281ba514051b641b54143219560516021609750715061502150324086106310b2a797a5a395a2957095b68592656193519387b27692a182))).map Grid.toRows)
private def box17479_3_gram12_run32 : Option (Grid 12) := box17479_3_gram12_run32Rows.map Grid.ofRows
private theorem box17479_3_gram12_run32_eq : (box17479_3_gram12_run0.bind (run row17479Orientation.signs 32 0xa6b4b6a4ba64b681b671ba61a69061508610a0b77095b1a4b0646193a14376927182b672b072a13287b176b1b681b281ba514051b641b54143219560516021609750715061502150324086106310b2a797a5a395a2957095b68592656193519387b27692a182)) = box17479_3_gram12_run32 := by decide +kernel

private def box17479_3_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram12_run32.bind (run row17479Orientation.signs 19 0xa6b4b6a4ba64b681b671ba61a69061508610a0b77095b1a4b0646193a14376927182b672b072))).map Grid.toRows)
private def box17479_3_gram12_run64 : Option (Grid 12) := box17479_3_gram12_run64Rows.map Grid.ofRows
private theorem box17479_3_gram12_run64_eq : (box17479_3_gram12_run32.bind (run row17479Orientation.signs 19 0xa6b4b6a4ba64b681b671ba61a69061508610a0b77095b1a4b0646193a14376927182b672b072)) = box17479_3_gram12_run64 := by decide +kernel

private theorem box17479_3_gram12_run : box17479_3_gram11_left.bind (run row17479Orientation.signs 83 0xa6b4b6a4ba64b681b671ba61a69061508610a0b77095b1a4b0646193a14376927182b672b072a13287b176b1b681b281ba514051b641b54143219560516021609750715061502150324086106310b2a797a5a395a2957095b68592656193519387b27692a182905253909560a3509250425091506150712086106310a2b7b28797a5a09592658065a8b46193425361526052b281a04140318421956042502150634053104310) = box17479_3_gram12_run64 :=
  run_from_eq row17479Orientation.signs 32 51 0xa6b4b6a4ba64b681b671ba61a69061508610a0b77095b1a4b0646193a14376927182b672b072a13287b176b1b681b281ba514051b641b54143219560516021609750715061502150324086106310b2a797a5a395a2957095b68592656193519387b27692a182905253909560a3509250425091506150712086106310a2b7b28797a5a09592658065a8b46193425361526052b281a04140318421956042502150634053104310 box17479_3_gram12_run0_eq (run_from_eq row17479Orientation.signs 32 19 0xa6b4b6a4ba64b681b671ba61a69061508610a0b77095b1a4b0646193a14376927182b672b072a13287b176b1b681b281ba514051b641b54143219560516021609750715061502150324086106310b2a797a5a395a2957095b68592656193519387b27692a182 box17479_3_gram12_run32_eq (box17479_3_gram12_run64_eq))

def box17479_3_gram12 : Tree 12 := .close 83 0xa6b4b6a4ba64b681b671ba61a69061508610a0b77095b1a4b0646193a14376927182b672b072a13287b176b1b681b281ba514051b641b54143219560516021609750715061502150324086106310b2a797a5a395a2957095b68592656193519387b27692a182905253909560a3509250425091506150712086106310a2b7b28797a5a09592658065a8b46193425361526052b281a04140318421956042502150634053104310
private theorem box17479_3_gram12_checked : box17479_3_gram12.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box17479_3_gram12_run (by decide +kernel)

private def box17479_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram11_right.bind (run row17479Orientation.signs 13 0x9520926592319560916032409530619361526052425021506340))).map Grid.toRows)
private def box17479_3_gram13_run0 : Option (Grid 12) := box17479_3_gram13_run0Rows.map Grid.ofRows
private theorem box17479_3_gram13_run0_eq : (box17479_3_gram11_right.bind (run row17479Orientation.signs 13 0x9520926592319560916032409530619361526052425021506340)) = box17479_3_gram13_run0 := by decide +kernel

private theorem box17479_3_gram13_run : box17479_3_gram11_right.bind (run row17479Orientation.signs 13 0x9520926592319560916032409530619361526052425021506340) = box17479_3_gram13_run0 :=
  box17479_3_gram13_run0_eq

def box17479_3_gram13 : Tree 12 := .close 13 0x9520926592319560916032409530619361526052425021506340
private theorem box17479_3_gram13_checked : box17479_3_gram13.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box17479_3_gram13_run (by decide +kernel)

def box17479_3_gram11 : Tree 12 := .split 20 0x95b4b9a4605250414031431091a44031946043106052ba51504140314310b5814051b54140314310 0 5 (146410324192098) box17479_3_gram12 box17479_3_gram13
private theorem box17479_3_gram11_checked : box17479_3_gram11.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box17479_3_gram11_run box17479_3_gram11_left_eq box17479_3_gram11_right_eq box17479_3_gram12_checked box17479_3_gram13_checked

def box17479_3_gram9 : Tree 12 := .split 3 0x4031a1544051 1 5 (67434296973385) box17479_3_gram10 box17479_3_gram11
private theorem box17479_3_gram9_checked : box17479_3_gram9.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box17479_3_gram9_run box17479_3_gram9_left_eq box17479_3_gram9_right_eq box17479_3_gram10_checked box17479_3_gram11_checked

private def box17479_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram8_right.bind (run row17479Orientation.signs 4 0x213032102185b581))).map Grid.toRows)
private def box17479_3_gram14_run0 : Option (Grid 12) := box17479_3_gram14_run0Rows.map Grid.ofRows
private theorem box17479_3_gram14_run0_eq : (box17479_3_gram8_right.bind (run row17479Orientation.signs 4 0x213032102185b581)) = box17479_3_gram14_run0 := by decide +kernel

private theorem box17479_3_gram14_run : box17479_3_gram8_right.bind (run row17479Orientation.signs 4 0x213032102185b581) = box17479_3_gram14_run0 :=
  box17479_3_gram14_run0_eq

private def box17479_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram14_run0 0 0 0 5 (159321850168625) false).map Grid.toRows)
private def box17479_3_gram14_left : Option (Grid 12) := box17479_3_gram14_leftRows.map Grid.ofRows
private theorem box17479_3_gram14_left_eq : splitChild? row17479Orientation.signs box17479_3_gram14_run0 0 0 0 5 (159321850168625) false = box17479_3_gram14_left := by decide +kernel

private def box17479_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram14_run0 0 0 0 5 (159321850168625) true).map Grid.toRows)
private def box17479_3_gram14_right : Option (Grid 12) := box17479_3_gram14_rightRows.map Grid.ofRows
private theorem box17479_3_gram14_right_eq : splitChild? row17479Orientation.signs box17479_3_gram14_run0 0 0 0 5 (159321850168625) true = box17479_3_gram14_right := by decide +kernel

private def box17479_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram14_left.bind (run row17479Orientation.signs 2 0x61206052))).map Grid.toRows)
private def box17479_3_gram15_run0 : Option (Grid 12) := box17479_3_gram15_run0Rows.map Grid.ofRows
private theorem box17479_3_gram15_run0_eq : (box17479_3_gram14_left.bind (run row17479Orientation.signs 2 0x61206052)) = box17479_3_gram15_run0 := by decide +kernel

private theorem box17479_3_gram15_run : box17479_3_gram14_left.bind (run row17479Orientation.signs 2 0x61206052) = box17479_3_gram15_run0 :=
  box17479_3_gram15_run0_eq

private def box17479_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram15_run0 0 0 1 5 (153435255462635) false).map Grid.toRows)
private def box17479_3_gram15_left : Option (Grid 12) := box17479_3_gram15_leftRows.map Grid.ofRows
private theorem box17479_3_gram15_left_eq : splitChild? row17479Orientation.signs box17479_3_gram15_run0 0 0 1 5 (153435255462635) false = box17479_3_gram15_left := by decide +kernel

private def box17479_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram15_run0 0 0 1 5 (153435255462635) true).map Grid.toRows)
private def box17479_3_gram15_right : Option (Grid 12) := box17479_3_gram15_rightRows.map Grid.ofRows
private theorem box17479_3_gram15_right_eq : splitChild? row17479Orientation.signs box17479_3_gram15_run0 0 0 1 5 (153435255462635) true = box17479_3_gram15_right := by decide +kernel

private def box17479_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram15_left.bind (run row17479Orientation.signs 3 0x95a494604051))).map Grid.toRows)
private def box17479_3_gram16_run0 : Option (Grid 12) := box17479_3_gram16_run0Rows.map Grid.ofRows
private theorem box17479_3_gram16_run0_eq : (box17479_3_gram15_left.bind (run row17479Orientation.signs 3 0x95a494604051)) = box17479_3_gram16_run0 := by decide +kernel

private theorem box17479_3_gram16_run : box17479_3_gram15_left.bind (run row17479Orientation.signs 3 0x95a494604051) = box17479_3_gram16_run0 :=
  box17479_3_gram16_run0_eq

private def box17479_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram16_run0 0 0 0 5 (136349961869815) false).map Grid.toRows)
private def box17479_3_gram16_left : Option (Grid 12) := box17479_3_gram16_leftRows.map Grid.ofRows
private theorem box17479_3_gram16_left_eq : splitChild? row17479Orientation.signs box17479_3_gram16_run0 0 0 0 5 (136349961869815) false = box17479_3_gram16_left := by decide +kernel

private def box17479_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_3_gram16_run0 0 0 0 5 (136349961869815) true).map Grid.toRows)
private def box17479_3_gram16_right : Option (Grid 12) := box17479_3_gram16_rightRows.map Grid.ofRows
private theorem box17479_3_gram16_right_eq : splitChild? row17479Orientation.signs box17479_3_gram16_run0 0 0 0 5 (136349961869815) true = box17479_3_gram16_right := by decide +kernel

private def box17479_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram16_left.bind (run row17479Orientation.signs 32 0x8765756287b176b1b681b6717690765071507120861097a5b6957095b685619376927592b9729052956097509250915061506310b28797a56395926580656052b28186519560615021505310))).map Grid.toRows)
private def box17479_3_gram17_run0 : Option (Grid 12) := box17479_3_gram17_run0Rows.map Grid.ofRows
private theorem box17479_3_gram17_run0_eq : (box17479_3_gram16_left.bind (run row17479Orientation.signs 32 0x8765756287b176b1b681b6717690765071507120861097a5b6957095b685619376927592b9729052956097509250915061506310b28797a56395926580656052b28186519560615021505310)) = box17479_3_gram17_run0 := by decide +kernel

private def box17479_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram17_run0.bind (run row17479Orientation.signs 6 0x8765756287b176b1b681b671))).map Grid.toRows)
private def box17479_3_gram17_run32 : Option (Grid 12) := box17479_3_gram17_run32Rows.map Grid.ofRows
private theorem box17479_3_gram17_run32_eq : (box17479_3_gram17_run0.bind (run row17479Orientation.signs 6 0x8765756287b176b1b681b671)) = box17479_3_gram17_run32 := by decide +kernel

private theorem box17479_3_gram17_run : box17479_3_gram16_left.bind (run row17479Orientation.signs 38 0x8765756287b176b1b681b6717690765071507120861097a5b6957095b685619376927592b9729052956097509250915061506310b28797a56395926580656052b28186519560615021505310) = box17479_3_gram17_run32 :=
  run_from_eq row17479Orientation.signs 32 6 0x8765756287b176b1b681b6717690765071507120861097a5b6957095b685619376927592b9729052956097509250915061506310b28797a56395926580656052b28186519560615021505310 box17479_3_gram17_run0_eq (box17479_3_gram17_run32_eq)

def box17479_3_gram17 : Tree 12 := .close 38 0x8765756287b176b1b681b6717690765071507120861097a5b6957095b685619376927592b9729052956097509250915061506310b28797a56395926580656052b28186519560615021505310
private theorem box17479_3_gram17_checked : box17479_3_gram17.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box17479_3_gram17_run (by decide +kernel)

private def box17479_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram16_right.bind (run row17479Orientation.signs 32 0xb972b981b2818190b98098609250809697a59265a543b072956298529052b942b081432186909560946092509150983070a5a395a09570959265985342539053a04143219560425086103210b2878065a05360524052b281615021505310))).map Grid.toRows)
private def box17479_3_gram18_run0 : Option (Grid 12) := box17479_3_gram18_run0Rows.map Grid.ofRows
private theorem box17479_3_gram18_run0_eq : (box17479_3_gram16_right.bind (run row17479Orientation.signs 32 0xb972b981b2818190b98098609250809697a59265a543b072956298529052b942b081432186909560946092509150983070a5a395a09570959265985342539053a04143219560425086103210b2878065a05360524052b281615021505310)) = box17479_3_gram18_run0 := by decide +kernel

private def box17479_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram18_run0.bind (run row17479Orientation.signs 15 0xb972b981b2818190b98098609250809697a59265a543b072956298529052))).map Grid.toRows)
private def box17479_3_gram18_run32 : Option (Grid 12) := box17479_3_gram18_run32Rows.map Grid.ofRows
private theorem box17479_3_gram18_run32_eq : (box17479_3_gram18_run0.bind (run row17479Orientation.signs 15 0xb972b981b2818190b98098609250809697a59265a543b072956298529052)) = box17479_3_gram18_run32 := by decide +kernel

private theorem box17479_3_gram18_run : box17479_3_gram16_right.bind (run row17479Orientation.signs 47 0xb972b981b2818190b98098609250809697a59265a543b072956298529052b942b081432186909560946092509150983070a5a395a09570959265985342539053a04143219560425086103210b2878065a05360524052b281615021505310) = box17479_3_gram18_run32 :=
  run_from_eq row17479Orientation.signs 32 15 0xb972b981b2818190b98098609250809697a59265a543b072956298529052b942b081432186909560946092509150983070a5a395a09570959265985342539053a04143219560425086103210b2878065a05360524052b281615021505310 box17479_3_gram18_run0_eq (box17479_3_gram18_run32_eq)

def box17479_3_gram18 : Tree 12 := .close 47 0xb972b981b2818190b98098609250809697a59265a543b072956298529052b942b081432186909560946092509150983070a5a395a09570959265985342539053a04143219560425086103210b2878065a05360524052b281615021505310
private theorem box17479_3_gram18_checked : box17479_3_gram18.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box17479_3_gram18_run (by decide +kernel)

def box17479_3_gram16 : Tree 12 := .split 3 0x95a494604051 0 5 (136349961869815) box17479_3_gram17 box17479_3_gram18
private theorem box17479_3_gram16_checked : box17479_3_gram16.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box17479_3_gram16_run box17479_3_gram16_left_eq box17479_3_gram16_right_eq box17479_3_gram17_checked box17479_3_gram18_checked

private def box17479_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram15_right.bind (run row17479Orientation.signs 2 0x31202185))).map Grid.toRows)
private def box17479_3_gram19_run0 : Option (Grid 12) := box17479_3_gram19_run0Rows.map Grid.ofRows
private theorem box17479_3_gram19_run0_eq : (box17479_3_gram15_right.bind (run row17479Orientation.signs 2 0x31202185)) = box17479_3_gram19_run0 := by decide +kernel

private theorem box17479_3_gram19_run : box17479_3_gram15_right.bind (run row17479Orientation.signs 2 0x31202185) = box17479_3_gram19_run0 :=
  box17479_3_gram19_run0_eq

def box17479_3_gram19 : Tree 12 := .close 2 0x31202185
private theorem box17479_3_gram19_checked : box17479_3_gram19.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box17479_3_gram19_run (by decide +kernel)

def box17479_3_gram15 : Tree 12 := .split 2 0x61206052 1 5 (153435255462635) box17479_3_gram16 box17479_3_gram19
private theorem box17479_3_gram15_checked : box17479_3_gram15.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box17479_3_gram15_run box17479_3_gram15_left_eq box17479_3_gram15_right_eq box17479_3_gram16_checked box17479_3_gram19_checked

private def box17479_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_3_gram14_right.bind (run row17479Orientation.signs 4 0x5296928095308052))).map Grid.toRows)
private def box17479_3_gram20_run0 : Option (Grid 12) := box17479_3_gram20_run0Rows.map Grid.ofRows
private theorem box17479_3_gram20_run0_eq : (box17479_3_gram14_right.bind (run row17479Orientation.signs 4 0x5296928095308052)) = box17479_3_gram20_run0 := by decide +kernel

private theorem box17479_3_gram20_run : box17479_3_gram14_right.bind (run row17479Orientation.signs 4 0x5296928095308052) = box17479_3_gram20_run0 :=
  box17479_3_gram20_run0_eq

def box17479_3_gram20 : Tree 12 := .close 4 0x5296928095308052
private theorem box17479_3_gram20_checked : box17479_3_gram20.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box17479_3_gram20_run (by decide +kernel)

def box17479_3_gram14 : Tree 12 := .split 4 0x213032102185b581 0 5 (159321850168625) box17479_3_gram15 box17479_3_gram20
private theorem box17479_3_gram14_checked : box17479_3_gram14.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box17479_3_gram14_run box17479_3_gram14_left_eq box17479_3_gram14_right_eq box17479_3_gram15_checked box17479_3_gram20_checked

def box17479_3_gram8 : Tree 12 := .split 0 0x0 1 5 (113378073571005) box17479_3_gram9 box17479_3_gram14
private theorem box17479_3_gram8_checked : box17479_3_gram8.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_3_gram8_run box17479_3_gram8_left_eq box17479_3_gram8_right_eq box17479_3_gram9_checked box17479_3_gram14_checked

def box17479_3_gram0 : Tree 12 := .split 0 0x0 0 5 (113378073571005) box17479_3_gram1 box17479_3_gram8
private theorem box17479_3_gram0_checked : box17479_3_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_3_start = true :=
  Tree.checkToFrom_split_eq box17479_3_gram0_run box17479_3_gram0_left_eq box17479_3_gram0_right_eq box17479_3_gram1_checked box17479_3_gram8_checked

def box17479_3 : CoherenceTree 12 := .box box17479_3_gram0

theorem box17479_3_checked : box17479_3.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box17479_3_gram0)
    box17479_3_start_eq box17479_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
