module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box13233_6_start : Option (Grid 12) := box13233_6_startRows.map Grid.ofRows
private theorem box13233_6_start_eq : (some (angleStart row13233Pattern row13233Cuts (206004498580110, 206373934487043))) = box13233_6_start := by decide +kernel

private def box13233_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_start.bind (run row13233Orientation.signs 7 0x21303210a897b197a97121309174))).map Grid.toRows)
private def box13233_6_gram0_run0 : Option (Grid 12) := box13233_6_gram0_run0Rows.map Grid.ofRows
private theorem box13233_6_gram0_run0_eq : (box13233_6_start.bind (run row13233Orientation.signs 7 0x21303210a897b197a97121309174)) = box13233_6_gram0_run0 := by decide +kernel

private theorem box13233_6_gram0_run : box13233_6_start.bind (run row13233Orientation.signs 7 0x21303210a897b197a97121309174) = box13233_6_gram0_run0 :=
  box13233_6_gram0_run0_eq

private def box13233_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram0_run0 0 0 4 8 (112683980274127) false).map Grid.toRows)
private def box13233_6_gram0_left : Option (Grid 12) := box13233_6_gram0_leftRows.map Grid.ofRows
private theorem box13233_6_gram0_left_eq : splitChild? row13233Orientation.signs box13233_6_gram0_run0 0 0 4 8 (112683980274127) false = box13233_6_gram0_left := by decide +kernel

private def box13233_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram0_run0 0 0 4 8 (112683980274127) true).map Grid.toRows)
private def box13233_6_gram0_right : Option (Grid 12) := box13233_6_gram0_rightRows.map Grid.ofRows
private theorem box13233_6_gram0_right_eq : splitChild? row13233Orientation.signs box13233_6_gram0_run0 0 0 4 8 (112683980274127) true = box13233_6_gram0_right := by decide +kernel

private def box13233_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram0_left.bind (run row13233Orientation.signs 2 0x43878194))).map Grid.toRows)
private def box13233_6_gram1_run0 : Option (Grid 12) := box13233_6_gram1_run0Rows.map Grid.ofRows
private theorem box13233_6_gram1_run0_eq : (box13233_6_gram0_left.bind (run row13233Orientation.signs 2 0x43878194)) = box13233_6_gram1_run0 := by decide +kernel

private theorem box13233_6_gram1_run : box13233_6_gram0_left.bind (run row13233Orientation.signs 2 0x43878194) = box13233_6_gram1_run0 :=
  box13233_6_gram1_run0_eq

private def box13233_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram1_run0 0 0 8 10 (-96352273566051) false).map Grid.toRows)
private def box13233_6_gram1_left : Option (Grid 12) := box13233_6_gram1_leftRows.map Grid.ofRows
private theorem box13233_6_gram1_left_eq : splitChild? row13233Orientation.signs box13233_6_gram1_run0 0 0 8 10 (-96352273566051) false = box13233_6_gram1_left := by decide +kernel

private def box13233_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram1_run0 0 0 8 10 (-96352273566051) true).map Grid.toRows)
private def box13233_6_gram1_right : Option (Grid 12) := box13233_6_gram1_rightRows.map Grid.ofRows
private theorem box13233_6_gram1_right_eq : splitChild? row13233Orientation.signs box13233_6_gram1_run0 0 0 8 10 (-96352273566051) true = box13233_6_gram1_right := by decide +kernel

private def box13233_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram1_left.bind (run row13233Orientation.signs 4 0xa873a83181a7a387))).map Grid.toRows)
private def box13233_6_gram2_run0 : Option (Grid 12) := box13233_6_gram2_run0Rows.map Grid.ofRows
private theorem box13233_6_gram2_run0_eq : (box13233_6_gram1_left.bind (run row13233Orientation.signs 4 0xa873a83181a7a387)) = box13233_6_gram2_run0 := by decide +kernel

private theorem box13233_6_gram2_run : box13233_6_gram1_left.bind (run row13233Orientation.signs 4 0xa873a83181a7a387) = box13233_6_gram2_run0 :=
  box13233_6_gram2_run0_eq

def box13233_6_gram2 : Tree 12 := .close 4 0xa873a83181a7a387
private theorem box13233_6_gram2_checked : box13233_6_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_6_gram2_run (by decide +kernel)

private def box13233_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram1_right.bind (run row13233Orientation.signs 6 0x431040314310403143104031))).map Grid.toRows)
private def box13233_6_gram3_run0 : Option (Grid 12) := box13233_6_gram3_run0Rows.map Grid.ofRows
private theorem box13233_6_gram3_run0_eq : (box13233_6_gram1_right.bind (run row13233Orientation.signs 6 0x431040314310403143104031)) = box13233_6_gram3_run0 := by decide +kernel

private theorem box13233_6_gram3_run : box13233_6_gram1_right.bind (run row13233Orientation.signs 6 0x431040314310403143104031) = box13233_6_gram3_run0 :=
  box13233_6_gram3_run0_eq

private def box13233_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram3_run0 0 0 4 8 (66374044180052) false).map Grid.toRows)
private def box13233_6_gram3_left : Option (Grid 12) := box13233_6_gram3_leftRows.map Grid.ofRows
private theorem box13233_6_gram3_left_eq : splitChild? row13233Orientation.signs box13233_6_gram3_run0 0 0 4 8 (66374044180052) false = box13233_6_gram3_left := by decide +kernel

private def box13233_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram3_run0 0 0 4 8 (66374044180052) true).map Grid.toRows)
private def box13233_6_gram3_right : Option (Grid 12) := box13233_6_gram3_rightRows.map Grid.ofRows
private theorem box13233_6_gram3_right_eq : splitChild? row13233Orientation.signs box13233_6_gram3_run0 0 0 4 8 (66374044180052) true = box13233_6_gram3_right := by decide +kernel

private def box13233_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram3_left.bind (run row13233Orientation.signs 4 0x3041438774834387))).map Grid.toRows)
private def box13233_6_gram4_run0 : Option (Grid 12) := box13233_6_gram4_run0Rows.map Grid.ofRows
private theorem box13233_6_gram4_run0_eq : (box13233_6_gram3_left.bind (run row13233Orientation.signs 4 0x3041438774834387)) = box13233_6_gram4_run0 := by decide +kernel

private theorem box13233_6_gram4_run : box13233_6_gram3_left.bind (run row13233Orientation.signs 4 0x3041438774834387) = box13233_6_gram4_run0 :=
  box13233_6_gram4_run0_eq

def box13233_6_gram4 : Tree 12 := .close 4 0x3041438774834387
private theorem box13233_6_gram4_checked : box13233_6_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box13233_6_gram4_run (by decide +kernel)

private def box13233_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram3_right.bind (run row13233Orientation.signs 32 0x43877483847340314310438784734031431043877483847340314310438774834031431043877483a07140314310438770847483a041403143104387748370434031431043877483403143104387748370838043b741403143104387748390414031431040314387))).map Grid.toRows)
private def box13233_6_gram5_run0 : Option (Grid 12) := box13233_6_gram5_run0Rows.map Grid.ofRows
private theorem box13233_6_gram5_run0_eq : (box13233_6_gram3_right.bind (run row13233Orientation.signs 32 0x43877483847340314310438784734031431043877483847340314310438774834031431043877483a07140314310438770847483a041403143104387748370434031431043877483403143104387748370838043b741403143104387748390414031431040314387)) = box13233_6_gram5_run0 := by decide +kernel

private def box13233_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram5_run0.bind (run row13233Orientation.signs 20 0x43877483847340314310438784734031431043877483847340314310438774834031431043877483))).map Grid.toRows)
private def box13233_6_gram5_run32 : Option (Grid 12) := box13233_6_gram5_run32Rows.map Grid.ofRows
private theorem box13233_6_gram5_run32_eq : (box13233_6_gram5_run0.bind (run row13233Orientation.signs 20 0x43877483847340314310438784734031431043877483847340314310438774834031431043877483)) = box13233_6_gram5_run32 := by decide +kernel

private theorem box13233_6_gram5_run : box13233_6_gram3_right.bind (run row13233Orientation.signs 52 0x43877483847340314310438784734031431043877483847340314310438774834031431043877483a07140314310438770847483a041403143104387748370434031431043877483403143104387748370838043b741403143104387748390414031431040314387) = box13233_6_gram5_run32 :=
  run_from_eq row13233Orientation.signs 32 20 0x43877483847340314310438784734031431043877483847340314310438774834031431043877483a07140314310438770847483a041403143104387748370434031431043877483403143104387748370838043b741403143104387748390414031431040314387 box13233_6_gram5_run0_eq (box13233_6_gram5_run32_eq)

private def box13233_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram5_run32 0 0 8 10 (-54360268834271) false).map Grid.toRows)
private def box13233_6_gram5_left : Option (Grid 12) := box13233_6_gram5_leftRows.map Grid.ofRows
private theorem box13233_6_gram5_left_eq : splitChild? row13233Orientation.signs box13233_6_gram5_run32 0 0 8 10 (-54360268834271) false = box13233_6_gram5_left := by decide +kernel

private def box13233_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram5_run32 0 0 8 10 (-54360268834271) true).map Grid.toRows)
private def box13233_6_gram5_right : Option (Grid 12) := box13233_6_gram5_rightRows.map Grid.ofRows
private theorem box13233_6_gram5_right_eq : splitChild? row13233Orientation.signs box13233_6_gram5_run32 0 0 8 10 (-54360268834271) true = box13233_6_gram5_right := by decide +kernel

private def box13233_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram5_left.bind (run row13233Orientation.signs 5 0x30a7a387a087a0747043))).map Grid.toRows)
private def box13233_6_gram6_run0 : Option (Grid 12) := box13233_6_gram6_run0Rows.map Grid.ofRows
private theorem box13233_6_gram6_run0_eq : (box13233_6_gram5_left.bind (run row13233Orientation.signs 5 0x30a7a387a087a0747043)) = box13233_6_gram6_run0 := by decide +kernel

private theorem box13233_6_gram6_run : box13233_6_gram5_left.bind (run row13233Orientation.signs 5 0x30a7a387a087a0747043) = box13233_6_gram6_run0 :=
  box13233_6_gram6_run0_eq

def box13233_6_gram6 : Tree 12 := .close 5 0x30a7a387a087a0747043
private theorem box13233_6_gram6_checked : box13233_6_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box13233_6_gram6_run (by decide +kernel)

private def box13233_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram5_right.bind (run row13233Orientation.signs 32 0x83748490431090a6a0b4807370434031431060b9b0a8438790a6b096a0b4b9a490847084a974b07474838473807370434031b840431060b9b0a84387b9a4b8a4b7a4a984a08490847084a9747483847380737043a97140317130431043877084917474838473807370434031431043877483847340314310438774838473b04140314310b1a74387b7a4748384734031713043104387708474838473807340314310438774838473704340314310))).map Grid.toRows)
private def box13233_6_gram7_run0 : Option (Grid 12) := box13233_6_gram7_run0Rows.map Grid.ofRows
private theorem box13233_6_gram7_run0_eq : (box13233_6_gram5_right.bind (run row13233Orientation.signs 32 0x83748490431090a6a0b4807370434031431060b9b0a8438790a6b096a0b4b9a490847084a974b07474838473807370434031b840431060b9b0a84387b9a4b8a4b7a4a984a08490847084a9747483847380737043a97140317130431043877084917474838473807370434031431043877483847340314310438774838473b04140314310b1a74387b7a4748384734031713043104387708474838473807340314310438774838473704340314310)) = box13233_6_gram7_run0 := by decide +kernel

private def box13233_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram7_run0.bind (run row13233Orientation.signs 32 0x83748490431090a6a0b4807370434031431060b9b0a8438790a6b096a0b4b9a490847084a974b07474838473807370434031b840431060b9b0a84387b9a4b8a4b7a4a984a08490847084a9747483847380737043a971403171304310438770849174748384738073704340314310))).map Grid.toRows)
private def box13233_6_gram7_run32 : Option (Grid 12) := box13233_6_gram7_run32Rows.map Grid.ofRows
private theorem box13233_6_gram7_run32_eq : (box13233_6_gram7_run0.bind (run row13233Orientation.signs 32 0x83748490431090a6a0b4807370434031431060b9b0a8438790a6b096a0b4b9a490847084a974b07474838473807370434031b840431060b9b0a84387b9a4b8a4b7a4a984a08490847084a9747483847380737043a971403171304310438770849174748384738073704340314310)) = box13233_6_gram7_run32 := by decide +kernel

private def box13233_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram7_run32.bind (run row13233Orientation.signs 23 0x83748490431090a6a0b4807370434031431060b9b0a8438790a6b096a0b4b9a490847084a974b074748384738073))).map Grid.toRows)
private def box13233_6_gram7_run64 : Option (Grid 12) := box13233_6_gram7_run64Rows.map Grid.ofRows
private theorem box13233_6_gram7_run64_eq : (box13233_6_gram7_run32.bind (run row13233Orientation.signs 23 0x83748490431090a6a0b4807370434031431060b9b0a8438790a6b096a0b4b9a490847084a974b074748384738073)) = box13233_6_gram7_run64 := by decide +kernel

private theorem box13233_6_gram7_run : box13233_6_gram5_right.bind (run row13233Orientation.signs 87 0x83748490431090a6a0b4807370434031431060b9b0a8438790a6b096a0b4b9a490847084a974b07474838473807370434031b840431060b9b0a84387b9a4b8a4b7a4a984a08490847084a9747483847380737043a97140317130431043877084917474838473807370434031431043877483847340314310438774838473b04140314310b1a74387b7a4748384734031713043104387708474838473807340314310438774838473704340314310) = box13233_6_gram7_run64 :=
  run_from_eq row13233Orientation.signs 32 55 0x83748490431090a6a0b4807370434031431060b9b0a8438790a6b096a0b4b9a490847084a974b07474838473807370434031b840431060b9b0a84387b9a4b8a4b7a4a984a08490847084a9747483847380737043a97140317130431043877084917474838473807370434031431043877483847340314310438774838473b04140314310b1a74387b7a4748384734031713043104387708474838473807340314310438774838473704340314310 box13233_6_gram7_run0_eq (run_from_eq row13233Orientation.signs 32 23 0x83748490431090a6a0b4807370434031431060b9b0a8438790a6b096a0b4b9a490847084a974b07474838473807370434031b840431060b9b0a84387b9a4b8a4b7a4a984a08490847084a9747483847380737043a971403171304310438770849174748384738073704340314310 box13233_6_gram7_run32_eq (box13233_6_gram7_run64_eq))

def box13233_6_gram7 : Tree 12 := .close 87 0x83748490431090a6a0b4807370434031431060b9b0a8438790a6b096a0b4b9a490847084a974b07474838473807370434031b840431060b9b0a84387b9a4b8a4b7a4a984a08490847084a9747483847380737043a97140317130431043877084917474838473807370434031431043877483847340314310438774838473b04140314310b1a74387b7a4748384734031713043104387708474838473807340314310438774838473704340314310
private theorem box13233_6_gram7_checked : box13233_6_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box13233_6_gram7_run (by decide +kernel)

def box13233_6_gram5 : Tree 12 := .split 52 0x43877483847340314310438784734031431043877483847340314310438774834031431043877483a07140314310438770847483a041403143104387748370434031431043877483403143104387748370838043b741403143104387748390414031431040314387 8 10 (-54360268834271) box13233_6_gram6 box13233_6_gram7
private theorem box13233_6_gram5_checked : box13233_6_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box13233_6_gram5_run box13233_6_gram5_left_eq box13233_6_gram5_right_eq box13233_6_gram6_checked box13233_6_gram7_checked

def box13233_6_gram3 : Tree 12 := .split 6 0x431040314310403143104031 4 8 (66374044180052) box13233_6_gram4 box13233_6_gram5
private theorem box13233_6_gram3_checked : box13233_6_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box13233_6_gram3_run box13233_6_gram3_left_eq box13233_6_gram3_right_eq box13233_6_gram4_checked box13233_6_gram5_checked

def box13233_6_gram1 : Tree 12 := .split 2 0x43878194 8 10 (-96352273566051) box13233_6_gram2 box13233_6_gram3
private theorem box13233_6_gram1_checked : box13233_6_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_6_gram1_run box13233_6_gram1_left_eq box13233_6_gram1_right_eq box13233_6_gram2_checked box13233_6_gram3_checked

private def box13233_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram0_right.bind (run row13233Orientation.signs 10 0xb741b04184ba64a8b1a7548751b481a4a894b741))).map Grid.toRows)
private def box13233_6_gram8_run0 : Option (Grid 12) := box13233_6_gram8_run0Rows.map Grid.ofRows
private theorem box13233_6_gram8_run0_eq : (box13233_6_gram0_right.bind (run row13233Orientation.signs 10 0xb741b04184ba64a8b1a7548751b481a4a894b741)) = box13233_6_gram8_run0 := by decide +kernel

private theorem box13233_6_gram8_run : box13233_6_gram0_right.bind (run row13233Orientation.signs 10 0xb741b04184ba64a8b1a7548751b481a4a894b741) = box13233_6_gram8_run0 :=
  box13233_6_gram8_run0_eq

private def box13233_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram8_run0 0 0 8 10 (-73071068048192) false).map Grid.toRows)
private def box13233_6_gram8_left : Option (Grid 12) := box13233_6_gram8_leftRows.map Grid.ofRows
private theorem box13233_6_gram8_left_eq : splitChild? row13233Orientation.signs box13233_6_gram8_run0 0 0 8 10 (-73071068048192) false = box13233_6_gram8_left := by decide +kernel

private def box13233_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram8_run0 0 0 8 10 (-73071068048192) true).map Grid.toRows)
private def box13233_6_gram8_right : Option (Grid 12) := box13233_6_gram8_rightRows.map Grid.ofRows
private theorem box13233_6_gram8_right_eq : splitChild? row13233Orientation.signs box13233_6_gram8_run0 0 0 8 10 (-73071068048192) true = box13233_6_gram8_right := by decide +kernel

private def box13233_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram8_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4))).map Grid.toRows)
private def box13233_6_gram9_run0 : Option (Grid 12) := box13233_6_gram9_run0Rows.map Grid.ofRows
private theorem box13233_6_gram9_run0_eq : (box13233_6_gram8_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4)) = box13233_6_gram9_run0 := by decide +kernel

private theorem box13233_6_gram9_run : box13233_6_gram8_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4) = box13233_6_gram9_run0 :=
  box13233_6_gram9_run0_eq

def box13233_6_gram9 : Tree 12 := .close 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4
private theorem box13233_6_gram9_checked : box13233_6_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box13233_6_gram9_run (by decide +kernel)

private def box13233_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram8_right.bind (run row13233Orientation.signs 2 0x84baa387))).map Grid.toRows)
private def box13233_6_gram10_run0 : Option (Grid 12) := box13233_6_gram10_run0Rows.map Grid.ofRows
private theorem box13233_6_gram10_run0_eq : (box13233_6_gram8_right.bind (run row13233Orientation.signs 2 0x84baa387)) = box13233_6_gram10_run0 := by decide +kernel

private theorem box13233_6_gram10_run : box13233_6_gram8_right.bind (run row13233Orientation.signs 2 0x84baa387) = box13233_6_gram10_run0 :=
  box13233_6_gram10_run0_eq

private def box13233_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram10_run0 0 0 4 8 (143400962108555) false).map Grid.toRows)
private def box13233_6_gram10_left : Option (Grid 12) := box13233_6_gram10_leftRows.map Grid.ofRows
private theorem box13233_6_gram10_left_eq : splitChild? row13233Orientation.signs box13233_6_gram10_run0 0 0 4 8 (143400962108555) false = box13233_6_gram10_left := by decide +kernel

private def box13233_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram10_run0 0 0 4 8 (143400962108555) true).map Grid.toRows)
private def box13233_6_gram10_right : Option (Grid 12) := box13233_6_gram10_rightRows.map Grid.ofRows
private theorem box13233_6_gram10_right_eq : splitChild? row13233Orientation.signs box13233_6_gram10_run0 0 0 4 8 (143400962108555) true = box13233_6_gram10_right := by decide +kernel

private def box13233_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram10_left.bind (run row13233Orientation.signs 1 0x8694))).map Grid.toRows)
private def box13233_6_gram11_run0 : Option (Grid 12) := box13233_6_gram11_run0Rows.map Grid.ofRows
private theorem box13233_6_gram11_run0_eq : (box13233_6_gram10_left.bind (run row13233Orientation.signs 1 0x8694)) = box13233_6_gram11_run0 := by decide +kernel

private theorem box13233_6_gram11_run : box13233_6_gram10_left.bind (run row13233Orientation.signs 1 0x8694) = box13233_6_gram11_run0 :=
  box13233_6_gram11_run0_eq

private def box13233_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram11_run0 0 0 8 10 (-46567588067085) false).map Grid.toRows)
private def box13233_6_gram11_left : Option (Grid 12) := box13233_6_gram11_leftRows.map Grid.ofRows
private theorem box13233_6_gram11_left_eq : splitChild? row13233Orientation.signs box13233_6_gram11_run0 0 0 8 10 (-46567588067085) false = box13233_6_gram11_left := by decide +kernel

private def box13233_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram11_run0 0 0 8 10 (-46567588067085) true).map Grid.toRows)
private def box13233_6_gram11_right : Option (Grid 12) := box13233_6_gram11_rightRows.map Grid.ofRows
private theorem box13233_6_gram11_right_eq : splitChild? row13233Orientation.signs box13233_6_gram11_run0 0 0 8 10 (-46567588067085) true = box13233_6_gram11_right := by decide +kernel

private def box13233_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram11_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_6_gram12_run0 : Option (Grid 12) := box13233_6_gram12_run0Rows.map Grid.ofRows
private theorem box13233_6_gram12_run0_eq : (box13233_6_gram11_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_6_gram12_run0 := by decide +kernel

private theorem box13233_6_gram12_run : box13233_6_gram11_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_6_gram12_run0 :=
  box13233_6_gram12_run0_eq

def box13233_6_gram12 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_6_gram12_checked : box13233_6_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box13233_6_gram12_run (by decide +kernel)

private def box13233_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram11_right.bind (run row13233Orientation.signs 3 0xa387b385b8a4))).map Grid.toRows)
private def box13233_6_gram13_run0 : Option (Grid 12) := box13233_6_gram13_run0Rows.map Grid.ofRows
private theorem box13233_6_gram13_run0_eq : (box13233_6_gram11_right.bind (run row13233Orientation.signs 3 0xa387b385b8a4)) = box13233_6_gram13_run0 := by decide +kernel

private theorem box13233_6_gram13_run : box13233_6_gram11_right.bind (run row13233Orientation.signs 3 0xa387b385b8a4) = box13233_6_gram13_run0 :=
  box13233_6_gram13_run0_eq

private def box13233_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram13_run0 0 0 4 8 (128042471191341) false).map Grid.toRows)
private def box13233_6_gram13_left : Option (Grid 12) := box13233_6_gram13_leftRows.map Grid.ofRows
private theorem box13233_6_gram13_left_eq : splitChild? row13233Orientation.signs box13233_6_gram13_run0 0 0 4 8 (128042471191341) false = box13233_6_gram13_left := by decide +kernel

private def box13233_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_6_gram13_run0 0 0 4 8 (128042471191341) true).map Grid.toRows)
private def box13233_6_gram13_right : Option (Grid 12) := box13233_6_gram13_rightRows.map Grid.ofRows
private theorem box13233_6_gram13_right_eq : splitChild? row13233Orientation.signs box13233_6_gram13_run0 0 0 4 8 (128042471191341) true = box13233_6_gram13_right := by decide +kernel

private def box13233_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram13_left.bind (run row13233Orientation.signs 32 0xa291a26192a091a021a0a940a130a91090a6a296a0969286a086a0b490848043a0818261403161806130431063b961a8b096a0b4938491849084608481a38143b3414031431064a86398b08661949041403186b9b3a843a8438792a6b9a4b8a4a984))).map Grid.toRows)
private def box13233_6_gram14_run0 : Option (Grid 12) := box13233_6_gram14_run0Rows.map Grid.ofRows
private theorem box13233_6_gram14_run0_eq : (box13233_6_gram13_left.bind (run row13233Orientation.signs 32 0xa291a26192a091a021a0a940a130a91090a6a296a0969286a086a0b490848043a0818261403161806130431063b961a8b096a0b4938491849084608481a38143b3414031431064a86398b08661949041403186b9b3a843a8438792a6b9a4b8a4a984)) = box13233_6_gram14_run0 := by decide +kernel

private def box13233_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram14_run0.bind (run row13233Orientation.signs 17 0xa291a26192a091a021a0a940a130a91090a6a296a0969286a086a0b490848043a081))).map Grid.toRows)
private def box13233_6_gram14_run32 : Option (Grid 12) := box13233_6_gram14_run32Rows.map Grid.ofRows
private theorem box13233_6_gram14_run32_eq : (box13233_6_gram14_run0.bind (run row13233Orientation.signs 17 0xa291a26192a091a021a0a940a130a91090a6a296a0969286a086a0b490848043a081)) = box13233_6_gram14_run32 := by decide +kernel

private theorem box13233_6_gram14_run : box13233_6_gram13_left.bind (run row13233Orientation.signs 49 0xa291a26192a091a021a0a940a130a91090a6a296a0969286a086a0b490848043a0818261403161806130431063b961a8b096a0b4938491849084608481a38143b3414031431064a86398b08661949041403186b9b3a843a8438792a6b9a4b8a4a984) = box13233_6_gram14_run32 :=
  run_from_eq row13233Orientation.signs 32 17 0xa291a26192a091a021a0a940a130a91090a6a296a0969286a086a0b490848043a0818261403161806130431063b961a8b096a0b4938491849084608481a38143b3414031431064a86398b08661949041403186b9b3a843a8438792a6b9a4b8a4a984 box13233_6_gram14_run0_eq (box13233_6_gram14_run32_eq)

def box13233_6_gram14 : Tree 12 := .close 49 0xa291a26192a091a021a0a940a130a91090a6a296a0969286a086a0b490848043a0818261403161806130431063b961a8b096a0b4938491849084608481a38143b3414031431064a86398b08661949041403186b9b3a843a8438792a6b9a4b8a4a984
private theorem box13233_6_gram14_checked : box13233_6_gram14.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box13233_6_gram14_run (by decide +kernel)

private def box13233_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram13_right.bind (run row13233Orientation.signs 32 0x421042ba4098219790a6b296a29642967285918492b382a381a380a3b25372a1b341a03132a081a021a0a3104310a29692867285a03182a0a2969286a086a0b49384a0846084a04140314310b086438554834031431040314310b6a8438554834031431086b940314310b6a864a864984385403186b9b3a85487438792a64385b9a4b8a4a9847584))).map Grid.toRows)
private def box13233_6_gram15_run0 : Option (Grid 12) := box13233_6_gram15_run0Rows.map Grid.ofRows
private theorem box13233_6_gram15_run0_eq : (box13233_6_gram13_right.bind (run row13233Orientation.signs 32 0x421042ba4098219790a6b296a29642967285918492b382a381a380a3b25372a1b341a03132a081a021a0a3104310a29692867285a03182a0a2969286a086a0b49384a0846084a04140314310b086438554834031431040314310b6a8438554834031431086b940314310b6a864a864984385403186b9b3a85487438792a64385b9a4b8a4a9847584)) = box13233_6_gram15_run0 := by decide +kernel

private def box13233_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram15_run0.bind (run row13233Orientation.signs 32 0x421042ba4098219790a6b296a29642967285918492b382a381a380a3b25372a1b341a03132a081a021a0a3104310a29692867285a03182a0a2969286a086a0b49384a0846084a041))).map Grid.toRows)
private def box13233_6_gram15_run32 : Option (Grid 12) := box13233_6_gram15_run32Rows.map Grid.ofRows
private theorem box13233_6_gram15_run32_eq : (box13233_6_gram15_run0.bind (run row13233Orientation.signs 32 0x421042ba4098219790a6b296a29642967285918492b382a381a380a3b25372a1b341a03132a081a021a0a3104310a29692867285a03182a0a2969286a086a0b49384a0846084a041)) = box13233_6_gram15_run32 := by decide +kernel

private def box13233_6_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram15_run32.bind (run row13233Orientation.signs 4 0x421042ba40982197))).map Grid.toRows)
private def box13233_6_gram15_run64 : Option (Grid 12) := box13233_6_gram15_run64Rows.map Grid.ofRows
private theorem box13233_6_gram15_run64_eq : (box13233_6_gram15_run32.bind (run row13233Orientation.signs 4 0x421042ba40982197)) = box13233_6_gram15_run64 := by decide +kernel

private theorem box13233_6_gram15_run : box13233_6_gram13_right.bind (run row13233Orientation.signs 68 0x421042ba4098219790a6b296a29642967285918492b382a381a380a3b25372a1b341a03132a081a021a0a3104310a29692867285a03182a0a2969286a086a0b49384a0846084a04140314310b086438554834031431040314310b6a8438554834031431086b940314310b6a864a864984385403186b9b3a85487438792a64385b9a4b8a4a9847584) = box13233_6_gram15_run64 :=
  run_from_eq row13233Orientation.signs 32 36 0x421042ba4098219790a6b296a29642967285918492b382a381a380a3b25372a1b341a03132a081a021a0a3104310a29692867285a03182a0a2969286a086a0b49384a0846084a04140314310b086438554834031431040314310b6a8438554834031431086b940314310b6a864a864984385403186b9b3a85487438792a64385b9a4b8a4a9847584 box13233_6_gram15_run0_eq (run_from_eq row13233Orientation.signs 32 4 0x421042ba4098219790a6b296a29642967285918492b382a381a380a3b25372a1b341a03132a081a021a0a3104310a29692867285a03182a0a2969286a086a0b49384a0846084a041 box13233_6_gram15_run32_eq (box13233_6_gram15_run64_eq))

def box13233_6_gram15 : Tree 12 := .close 68 0x421042ba4098219790a6b296a29642967285918492b382a381a380a3b25372a1b341a03132a081a021a0a3104310a29692867285a03182a0a2969286a086a0b49384a0846084a04140314310b086438554834031431040314310b6a8438554834031431086b940314310b6a864a864984385403186b9b3a85487438792a64385b9a4b8a4a9847584
private theorem box13233_6_gram15_checked : box13233_6_gram15.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box13233_6_gram15_run (by decide +kernel)

def box13233_6_gram13 : Tree 12 := .split 3 0xa387b385b8a4 4 8 (128042471191341) box13233_6_gram14 box13233_6_gram15
private theorem box13233_6_gram13_checked : box13233_6_gram13.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box13233_6_gram13_run box13233_6_gram13_left_eq box13233_6_gram13_right_eq box13233_6_gram14_checked box13233_6_gram15_checked

def box13233_6_gram11 : Tree 12 := .split 1 0x8694 8 10 (-46567588067085) box13233_6_gram12 box13233_6_gram13
private theorem box13233_6_gram11_checked : box13233_6_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box13233_6_gram11_run box13233_6_gram11_left_eq box13233_6_gram11_right_eq box13233_6_gram12_checked box13233_6_gram13_checked

private def box13233_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram10_right.bind (run row13233Orientation.signs 32 0x908480439062605265a192714031849061807240613021304310321086b961b960b963b861a82197518790a64296928643857285a5b4a0b4b9a4b8a4918490846084a85482547254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a7518742a6a3b5b3a54385a285a5b491745483a18371838143b3414031431061ba649863984385b1a4a1839041403186b964a85487538743874385b8a481a4a984a58475845483))).map Grid.toRows)
private def box13233_6_gram16_run0 : Option (Grid 12) := box13233_6_gram16_run0Rows.map Grid.ofRows
private theorem box13233_6_gram16_run0_eq : (box13233_6_gram10_right.bind (run row13233Orientation.signs 32 0x908480439062605265a192714031849061807240613021304310321086b961b960b963b861a82197518790a64296928643857285a5b4a0b4b9a4b8a4918490846084a85482547254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a7518742a6a3b5b3a54385a285a5b491745483a18371838143b3414031431061ba649863984385b1a4a1839041403186b964a85487538743874385b8a481a4a984a58475845483)) = box13233_6_gram16_run0 := by decide +kernel

private def box13233_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram16_run0.bind (run row13233Orientation.signs 32 0x908480439062605265a192714031849061807240613021304310321086b961b960b963b861a82197518790a64296928643857285a5b4a0b4b9a4b8a4918490846084a85482547254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a7518742a6a3b5))).map Grid.toRows)
private def box13233_6_gram16_run32 : Option (Grid 12) := box13233_6_gram16_run32Rows.map Grid.ofRows
private theorem box13233_6_gram16_run32_eq : (box13233_6_gram16_run0.bind (run row13233Orientation.signs 32 0x908480439062605265a192714031849061807240613021304310321086b961b960b963b861a82197518790a64296928643857285a5b4a0b4b9a4b8a4918490846084a85482547254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a7518742a6a3b5)) = box13233_6_gram16_run32 := by decide +kernel

private def box13233_6_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_6_gram16_run32.bind (run row13233Orientation.signs 26 0x908480439062605265a192714031849061807240613021304310321086b961b960b963b861a82197518790a64296928643857285))).map Grid.toRows)
private def box13233_6_gram16_run64 : Option (Grid 12) := box13233_6_gram16_run64Rows.map Grid.ofRows
private theorem box13233_6_gram16_run64_eq : (box13233_6_gram16_run32.bind (run row13233Orientation.signs 26 0x908480439062605265a192714031849061807240613021304310321086b961b960b963b861a82197518790a64296928643857285)) = box13233_6_gram16_run64 := by decide +kernel

private theorem box13233_6_gram16_run : box13233_6_gram10_right.bind (run row13233Orientation.signs 90 0x908480439062605265a192714031849061807240613021304310321086b961b960b963b861a82197518790a64296928643857285a5b4a0b4b9a4b8a4918490846084a85482547254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a7518742a6a3b5b3a54385a285a5b491745483a18371838143b3414031431061ba649863984385b1a4a1839041403186b964a85487538743874385b8a481a4a984a58475845483) = box13233_6_gram16_run64 :=
  run_from_eq row13233Orientation.signs 32 58 0x908480439062605265a192714031849061807240613021304310321086b961b960b963b861a82197518790a64296928643857285a5b4a0b4b9a4b8a4918490846084a85482547254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a7518742a6a3b5b3a54385a285a5b491745483a18371838143b3414031431061ba649863984385b1a4a1839041403186b964a85487538743874385b8a481a4a984a58475845483 box13233_6_gram16_run0_eq (run_from_eq row13233Orientation.signs 32 26 0x908480439062605265a192714031849061807240613021304310321086b961b960b963b861a82197518790a64296928643857285a5b4a0b4b9a4b8a4918490846084a85482547254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a7518742a6a3b5 box13233_6_gram16_run32_eq (box13233_6_gram16_run64_eq))

def box13233_6_gram16 : Tree 12 := .close 90 0x908480439062605265a192714031849061807240613021304310321086b961b960b963b861a82197518790a64296928643857285a5b4a0b4b9a4b8a4918490846084a85482547254a054a5b381a374835483718381435143b043804370435043a9714251b3414031431054ba51a7518742a6a3b5b3a54385a285a5b491745483a18371838143b3414031431061ba649863984385b1a4a1839041403186b964a85487538743874385b8a481a4a984a58475845483
private theorem box13233_6_gram16_checked : box13233_6_gram16.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box13233_6_gram16_run (by decide +kernel)

def box13233_6_gram10 : Tree 12 := .split 2 0x84baa387 4 8 (143400962108555) box13233_6_gram11 box13233_6_gram16
private theorem box13233_6_gram10_checked : box13233_6_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box13233_6_gram10_run box13233_6_gram10_left_eq box13233_6_gram10_right_eq box13233_6_gram11_checked box13233_6_gram16_checked

def box13233_6_gram8 : Tree 12 := .split 10 0xb741b04184ba64a8b1a7548751b481a4a894b741 8 10 (-73071068048192) box13233_6_gram9 box13233_6_gram10
private theorem box13233_6_gram8_checked : box13233_6_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_6_gram8_run box13233_6_gram8_left_eq box13233_6_gram8_right_eq box13233_6_gram9_checked box13233_6_gram10_checked

def box13233_6_gram0 : Tree 12 := .split 7 0x21303210a897b197a97121309174 4 8 (112683980274127) box13233_6_gram1 box13233_6_gram8
private theorem box13233_6_gram0_checked : box13233_6_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_6_start = true :=
  Tree.checkToFrom_split_eq box13233_6_gram0_run box13233_6_gram0_left_eq box13233_6_gram0_right_eq box13233_6_gram1_checked box13233_6_gram8_checked

def box13233_6 : CoherenceTree 12 := .box box13233_6_gram0

theorem box13233_6_checked : box13233_6.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box13233_6_gram0)
    box13233_6_start_eq box13233_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
