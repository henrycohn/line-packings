module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box8434_7_start : Option (Grid 12) := box8434_7_startRows.map Grid.ofRows
private theorem box8434_7_start_eq : (some (angleStart row8434Pattern row8434Cuts (206373934487043, 206743370393976))) = box8434_7_start := by decide +kernel

private def box8434_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_start.bind (run row8434Orientation.signs 18 0x40313210714343712130321054b976a864a887a6ba95b49575b49874b374817421303210))).map Grid.toRows)
private def box8434_7_gram0_run0 : Option (Grid 12) := box8434_7_gram0_run0Rows.map Grid.ofRows
private theorem box8434_7_gram0_run0_eq : (box8434_7_start.bind (run row8434Orientation.signs 18 0x40313210714343712130321054b976a864a887a6ba95b49575b49874b374817421303210)) = box8434_7_gram0_run0 := by decide +kernel

private theorem box8434_7_gram0_run : box8434_7_start.bind (run row8434Orientation.signs 18 0x40313210714343712130321054b976a864a887a6ba95b49575b49874b374817421303210) = box8434_7_gram0_run0 :=
  box8434_7_gram0_run0_eq

private def box8434_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram0_run0 0 0 1 8 (132768774111015) false).map Grid.toRows)
private def box8434_7_gram0_left : Option (Grid 12) := box8434_7_gram0_leftRows.map Grid.ofRows
private theorem box8434_7_gram0_left_eq : splitChild? row8434Orientation.signs box8434_7_gram0_run0 0 0 1 8 (132768774111015) false = box8434_7_gram0_left := by decide +kernel

private def box8434_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram0_run0 0 0 1 8 (132768774111015) true).map Grid.toRows)
private def box8434_7_gram0_right : Option (Grid 12) := box8434_7_gram0_rightRows.map Grid.ofRows
private theorem box8434_7_gram0_right_eq : splitChild? row8434Orientation.signs box8434_7_gram0_run0 0 0 1 8 (132768774111015) true = box8434_7_gram0_right := by decide +kernel

private def box8434_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram0_left.bind (run row8434Orientation.signs 3 0xa18461848041))).map Grid.toRows)
private def box8434_7_gram1_run0 : Option (Grid 12) := box8434_7_gram1_run0Rows.map Grid.ofRows
private theorem box8434_7_gram1_run0_eq : (box8434_7_gram0_left.bind (run row8434Orientation.signs 3 0xa18461848041)) = box8434_7_gram1_run0 := by decide +kernel

private theorem box8434_7_gram1_run : box8434_7_gram0_left.bind (run row8434Orientation.signs 3 0xa18461848041) = box8434_7_gram1_run0 :=
  box8434_7_gram1_run0_eq

private def box8434_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram1_run0 0 0 1 7 (66039809964434) false).map Grid.toRows)
private def box8434_7_gram1_left : Option (Grid 12) := box8434_7_gram1_leftRows.map Grid.ofRows
private theorem box8434_7_gram1_left_eq : splitChild? row8434Orientation.signs box8434_7_gram1_run0 0 0 1 7 (66039809964434) false = box8434_7_gram1_left := by decide +kernel

private def box8434_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram1_run0 0 0 1 7 (66039809964434) true).map Grid.toRows)
private def box8434_7_gram1_right : Option (Grid 12) := box8434_7_gram1_rightRows.map Grid.ofRows
private theorem box8434_7_gram1_right_eq : splitChild? row8434Orientation.signs box8434_7_gram1_run0 0 0 1 7 (66039809964434) true = box8434_7_gram1_right := by decide +kernel

private def box8434_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram1_left.bind (run row8434Orientation.signs 10 0x4071a041904191a4a174a0747043437140717031))).map Grid.toRows)
private def box8434_7_gram2_run0 : Option (Grid 12) := box8434_7_gram2_run0Rows.map Grid.ofRows
private theorem box8434_7_gram2_run0_eq : (box8434_7_gram1_left.bind (run row8434Orientation.signs 10 0x4071a041904191a4a174a0747043437140717031)) = box8434_7_gram2_run0 := by decide +kernel

private theorem box8434_7_gram2_run : box8434_7_gram1_left.bind (run row8434Orientation.signs 10 0x4071a041904191a4a174a0747043437140717031) = box8434_7_gram2_run0 :=
  box8434_7_gram2_run0_eq

private def box8434_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram2_run0 0 0 1 8 (95781475969534) false).map Grid.toRows)
private def box8434_7_gram2_left : Option (Grid 12) := box8434_7_gram2_leftRows.map Grid.ofRows
private theorem box8434_7_gram2_left_eq : splitChild? row8434Orientation.signs box8434_7_gram2_run0 0 0 1 8 (95781475969534) false = box8434_7_gram2_left := by decide +kernel

private def box8434_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram2_run0 0 0 1 8 (95781475969534) true).map Grid.toRows)
private def box8434_7_gram2_right : Option (Grid 12) := box8434_7_gram2_rightRows.map Grid.ofRows
private theorem box8434_7_gram2_right_eq : splitChild? row8434Orientation.signs box8434_7_gram2_run0 0 0 1 8 (95781475969534) true = box8434_7_gram2_right := by decide +kernel

private def box8434_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram2_left.bind (run row8434Orientation.signs 10 0x769460747691649176a864a861a8a89498418741))).map Grid.toRows)
private def box8434_7_gram3_run0 : Option (Grid 12) := box8434_7_gram3_run0Rows.map Grid.ofRows
private theorem box8434_7_gram3_run0_eq : (box8434_7_gram2_left.bind (run row8434Orientation.signs 10 0x769460747691649176a864a861a8a89498418741)) = box8434_7_gram3_run0 := by decide +kernel

private theorem box8434_7_gram3_run : box8434_7_gram2_left.bind (run row8434Orientation.signs 10 0x769460747691649176a864a861a8a89498418741) = box8434_7_gram3_run0 :=
  box8434_7_gram3_run0_eq

private def box8434_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram3_run0 0 0 1 7 (43593205718607) false).map Grid.toRows)
private def box8434_7_gram3_left : Option (Grid 12) := box8434_7_gram3_leftRows.map Grid.ofRows
private theorem box8434_7_gram3_left_eq : splitChild? row8434Orientation.signs box8434_7_gram3_run0 0 0 1 7 (43593205718607) false = box8434_7_gram3_left := by decide +kernel

private def box8434_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram3_run0 0 0 1 7 (43593205718607) true).map Grid.toRows)
private def box8434_7_gram3_right : Option (Grid 12) := box8434_7_gram3_rightRows.map Grid.ofRows
private theorem box8434_7_gram3_right_eq : splitChild? row8434Orientation.signs box8434_7_gram3_run0 0 0 1 7 (43593205718607) true = box8434_7_gram3_right := by decide +kernel

private def box8434_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram3_left.bind (run row8434Orientation.signs 32 0x6052659151a0617050b960a8b0a590a4b0749074b0737043506276916591a0817081617061a860a8b4878096a08691a451a4a8949874a174a0749074437180716071407187417031))).map Grid.toRows)
private def box8434_7_gram4_run0 : Option (Grid 12) := box8434_7_gram4_run0Rows.map Grid.ofRows
private theorem box8434_7_gram4_run0_eq : (box8434_7_gram3_left.bind (run row8434Orientation.signs 32 0x6052659151a0617050b960a8b0a590a4b0749074b0737043506276916591a0817081617061a860a8b4878096a08691a451a4a8949874a174a0749074437180716071407187417031)) = box8434_7_gram4_run0 := by decide +kernel

private def box8434_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram4_run0.bind (run row8434Orientation.signs 4 0x6052659151a06170))).map Grid.toRows)
private def box8434_7_gram4_run32 : Option (Grid 12) := box8434_7_gram4_run32Rows.map Grid.ofRows
private theorem box8434_7_gram4_run32_eq : (box8434_7_gram4_run0.bind (run row8434Orientation.signs 4 0x6052659151a06170)) = box8434_7_gram4_run32 := by decide +kernel

private theorem box8434_7_gram4_run : box8434_7_gram3_left.bind (run row8434Orientation.signs 36 0x6052659151a0617050b960a8b0a590a4b0749074b0737043506276916591a0817081617061a860a8b4878096a08691a451a4a8949874a174a0749074437180716071407187417031) = box8434_7_gram4_run32 :=
  run_from_eq row8434Orientation.signs 32 4 0x6052659151a0617050b960a8b0a590a4b0749074b0737043506276916591a0817081617061a860a8b4878096a08691a451a4a8949874a174a0749074437180716071407187417031 box8434_7_gram4_run0_eq (box8434_7_gram4_run32_eq)

def box8434_7_gram4 : Tree 12 := .close 36 0x6052659151a0617050b960a8b0a590a4b0749074b0737043506276916591a0817081617061a860a8b4878096a08691a451a4a8949874a174a0749074437180716071407187417031
private theorem box8434_7_gram4_checked : box8434_7_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_7_gram4_run (by decide +kernel)

private def box8434_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram3_right.bind (run row8434Orientation.signs 7 0x9086907480716071407187417031))).map Grid.toRows)
private def box8434_7_gram5_run0 : Option (Grid 12) := box8434_7_gram5_run0Rows.map Grid.ofRows
private theorem box8434_7_gram5_run0_eq : (box8434_7_gram3_right.bind (run row8434Orientation.signs 7 0x9086907480716071407187417031)) = box8434_7_gram5_run0 := by decide +kernel

private theorem box8434_7_gram5_run : box8434_7_gram3_right.bind (run row8434Orientation.signs 7 0x9086907480716071407187417031) = box8434_7_gram5_run0 :=
  box8434_7_gram5_run0_eq

def box8434_7_gram5 : Tree 12 := .close 7 0x9086907480716071407187417031
private theorem box8434_7_gram5_checked : box8434_7_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_7_gram5_run (by decide +kernel)

def box8434_7_gram3 : Tree 12 := .split 10 0x769460747691649176a864a861a8a89498418741 1 7 (43593205718607) box8434_7_gram4 box8434_7_gram5
private theorem box8434_7_gram3_checked : box8434_7_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_7_gram3_run box8434_7_gram3_left_eq box8434_7_gram3_right_eq box8434_7_gram4_checked box8434_7_gram5_checked

private def box8434_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram2_right.bind (run row8434Orientation.signs 4 0x769161a860a88071))).map Grid.toRows)
private def box8434_7_gram6_run0 : Option (Grid 12) := box8434_7_gram6_run0Rows.map Grid.ofRows
private theorem box8434_7_gram6_run0_eq : (box8434_7_gram2_right.bind (run row8434Orientation.signs 4 0x769161a860a88071)) = box8434_7_gram6_run0 := by decide +kernel

private theorem box8434_7_gram6_run : box8434_7_gram2_right.bind (run row8434Orientation.signs 4 0x769161a860a88071) = box8434_7_gram6_run0 :=
  box8434_7_gram6_run0_eq

private def box8434_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram6_run0 0 0 1 7 (43593205718607) false).map Grid.toRows)
private def box8434_7_gram6_left : Option (Grid 12) := box8434_7_gram6_leftRows.map Grid.ofRows
private theorem box8434_7_gram6_left_eq : splitChild? row8434Orientation.signs box8434_7_gram6_run0 0 0 1 7 (43593205718607) false = box8434_7_gram6_left := by decide +kernel

private def box8434_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram6_run0 0 0 1 7 (43593205718607) true).map Grid.toRows)
private def box8434_7_gram6_right : Option (Grid 12) := box8434_7_gram6_rightRows.map Grid.ofRows
private theorem box8434_7_gram6_right_eq : splitChild? row8434Orientation.signs box8434_7_gram6_run0 0 0 1 7 (43593205718607) true = box8434_7_gram6_right := by decide +kernel

private def box8434_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram6_left.bind (run row8434Orientation.signs 32 0x60526591607151a06170a0745074705454a35062605265916071407151a0617075405340652053b7a0745074705450627691659154a051a0617075405062769165916071617061a8a894a074769140719841617061a891a451a49874a1747043769143716071407187417031))).map Grid.toRows)
private def box8434_7_gram7_run0 : Option (Grid 12) := box8434_7_gram7_run0Rows.map Grid.ofRows
private theorem box8434_7_gram7_run0_eq : (box8434_7_gram6_left.bind (run row8434Orientation.signs 32 0x60526591607151a06170a0745074705454a35062605265916071407151a0617075405340652053b7a0745074705450627691659154a051a0617075405062769165916071617061a8a894a074769140719841617061a891a451a49874a1747043769143716071407187417031)) = box8434_7_gram7_run0 := by decide +kernel

private def box8434_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram7_run0.bind (run row8434Orientation.signs 22 0x60526591607151a06170a0745074705454a35062605265916071407151a0617075405340652053b7a0745074))).map Grid.toRows)
private def box8434_7_gram7_run32 : Option (Grid 12) := box8434_7_gram7_run32Rows.map Grid.ofRows
private theorem box8434_7_gram7_run32_eq : (box8434_7_gram7_run0.bind (run row8434Orientation.signs 22 0x60526591607151a06170a0745074705454a35062605265916071407151a0617075405340652053b7a0745074)) = box8434_7_gram7_run32 := by decide +kernel

private theorem box8434_7_gram7_run : box8434_7_gram6_left.bind (run row8434Orientation.signs 54 0x60526591607151a06170a0745074705454a35062605265916071407151a0617075405340652053b7a0745074705450627691659154a051a0617075405062769165916071617061a8a894a074769140719841617061a891a451a49874a1747043769143716071407187417031) = box8434_7_gram7_run32 :=
  run_from_eq row8434Orientation.signs 32 22 0x60526591607151a06170a0745074705454a35062605265916071407151a0617075405340652053b7a0745074705450627691659154a051a0617075405062769165916071617061a8a894a074769140719841617061a891a451a49874a1747043769143716071407187417031 box8434_7_gram7_run0_eq (box8434_7_gram7_run32_eq)

def box8434_7_gram7 : Tree 12 := .close 54 0x60526591607151a06170a0745074705454a35062605265916071407151a0617075405340652053b7a0745074705450627691659154a051a0617075405062769165916071617061a8a894a074769140719841617061a891a451a49874a1747043769143716071407187417031
private theorem box8434_7_gram7_checked : box8434_7_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box8434_7_gram7_run (by decide +kernel)

private def box8434_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram6_right.bind (run row8434Orientation.signs 32 0x9261925151a021906170926061a860a880969086a89498745062605250a1769165916071984151a0617061a891a451a4a174a07490745074506280716071407187417031))).map Grid.toRows)
private def box8434_7_gram8_run0 : Option (Grid 12) := box8434_7_gram8_run0Rows.map Grid.ofRows
private theorem box8434_7_gram8_run0_eq : (box8434_7_gram6_right.bind (run row8434Orientation.signs 32 0x9261925151a021906170926061a860a880969086a89498745062605250a1769165916071984151a0617061a891a451a4a174a07490745074506280716071407187417031)) = box8434_7_gram8_run0 := by decide +kernel

private def box8434_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram8_run0.bind (run row8434Orientation.signs 2 0x92619251))).map Grid.toRows)
private def box8434_7_gram8_run32 : Option (Grid 12) := box8434_7_gram8_run32Rows.map Grid.ofRows
private theorem box8434_7_gram8_run32_eq : (box8434_7_gram8_run0.bind (run row8434Orientation.signs 2 0x92619251)) = box8434_7_gram8_run32 := by decide +kernel

private theorem box8434_7_gram8_run : box8434_7_gram6_right.bind (run row8434Orientation.signs 34 0x9261925151a021906170926061a860a880969086a89498745062605250a1769165916071984151a0617061a891a451a4a174a07490745074506280716071407187417031) = box8434_7_gram8_run32 :=
  run_from_eq row8434Orientation.signs 32 2 0x9261925151a021906170926061a860a880969086a89498745062605250a1769165916071984151a0617061a891a451a4a174a07490745074506280716071407187417031 box8434_7_gram8_run0_eq (box8434_7_gram8_run32_eq)

def box8434_7_gram8 : Tree 12 := .close 34 0x9261925151a021906170926061a860a880969086a89498745062605250a1769165916071984151a0617061a891a451a4a174a07490745074506280716071407187417031
private theorem box8434_7_gram8_checked : box8434_7_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_7_gram8_run (by decide +kernel)

def box8434_7_gram6 : Tree 12 := .split 4 0x769161a860a88071 1 7 (43593205718607) box8434_7_gram7 box8434_7_gram8
private theorem box8434_7_gram6_checked : box8434_7_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_7_gram6_run box8434_7_gram6_left_eq box8434_7_gram6_right_eq box8434_7_gram7_checked box8434_7_gram8_checked

def box8434_7_gram2 : Tree 12 := .split 10 0x4071a041904191a4a174a0747043437140717031 1 8 (95781475969534) box8434_7_gram3 box8434_7_gram6
private theorem box8434_7_gram2_checked : box8434_7_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_7_gram2_run box8434_7_gram2_left_eq box8434_7_gram2_right_eq box8434_7_gram3_checked box8434_7_gram6_checked

private def box8434_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram1_right.bind (run row8434Orientation.signs 32 0x607161a8a097b487a89476949874a174b07490748074714343719071407187417031403176a864a8a894859498747143437198418741904140319174817471434371))).map Grid.toRows)
private def box8434_7_gram9_run0 : Option (Grid 12) := box8434_7_gram9_run0Rows.map Grid.ofRows
private theorem box8434_7_gram9_run0_eq : (box8434_7_gram1_right.bind (run row8434Orientation.signs 32 0x607161a8a097b487a89476949874a174b07490748074714343719071407187417031403176a864a8a894859498747143437198418741904140319174817471434371)) = box8434_7_gram9_run0 := by decide +kernel

private def box8434_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram9_run0.bind (run row8434Orientation.signs 1 0x6071))).map Grid.toRows)
private def box8434_7_gram9_run32 : Option (Grid 12) := box8434_7_gram9_run32Rows.map Grid.ofRows
private theorem box8434_7_gram9_run32_eq : (box8434_7_gram9_run0.bind (run row8434Orientation.signs 1 0x6071)) = box8434_7_gram9_run32 := by decide +kernel

private theorem box8434_7_gram9_run : box8434_7_gram1_right.bind (run row8434Orientation.signs 33 0x607161a8a097b487a89476949874a174b07490748074714343719071407187417031403176a864a8a894859498747143437198418741904140319174817471434371) = box8434_7_gram9_run32 :=
  run_from_eq row8434Orientation.signs 32 1 0x607161a8a097b487a89476949874a174b07490748074714343719071407187417031403176a864a8a894859498747143437198418741904140319174817471434371 box8434_7_gram9_run0_eq (box8434_7_gram9_run32_eq)

private def box8434_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram9_run32 0 0 1 8 (110352475806089) false).map Grid.toRows)
private def box8434_7_gram9_left : Option (Grid 12) := box8434_7_gram9_leftRows.map Grid.ofRows
private theorem box8434_7_gram9_left_eq : splitChild? row8434Orientation.signs box8434_7_gram9_run32 0 0 1 8 (110352475806089) false = box8434_7_gram9_left := by decide +kernel

private def box8434_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram9_run32 0 0 1 8 (110352475806089) true).map Grid.toRows)
private def box8434_7_gram9_right : Option (Grid 12) := box8434_7_gram9_rightRows.map Grid.ofRows
private theorem box8434_7_gram9_right_eq : splitChild? row8434Orientation.signs box8434_7_gram9_run32 0 0 1 8 (110352475806089) true = box8434_7_gram9_right := by decide +kernel

private def box8434_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram9_left.bind (run row8434Orientation.signs 30 0x80528591829150919281827180719261726151a07290219051b950b961a8b0a8a097a08782969286908691a451a4a894b184a1847184987480718741))).map Grid.toRows)
private def box8434_7_gram10_run0 : Option (Grid 12) := box8434_7_gram10_run0Rows.map Grid.ofRows
private theorem box8434_7_gram10_run0_eq : (box8434_7_gram9_left.bind (run row8434Orientation.signs 30 0x80528591829150919281827180719261726151a07290219051b950b961a8b0a8a097a08782969286908691a451a4a894b184a1847184987480718741)) = box8434_7_gram10_run0 := by decide +kernel

private theorem box8434_7_gram10_run : box8434_7_gram9_left.bind (run row8434Orientation.signs 30 0x80528591829150919281827180719261726151a07290219051b950b961a8b0a8a097a08782969286908691a451a4a894b184a1847184987480718741) = box8434_7_gram10_run0 :=
  box8434_7_gram10_run0_eq

def box8434_7_gram10 : Tree 12 := .close 30 0x80528591829150919281827180719261726151a07290219051b950b961a8b0a8a097a08782969286908691a451a4a894b184a1847184987480718741
private theorem box8434_7_gram10_checked : box8434_7_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box8434_7_gram10_run (by decide +kernel)

private theorem box8434_7_gram11_run : box8434_7_gram9_right.bind (run row8434Orientation.signs 0 0x0) = box8434_7_gram9_right :=
  run_from_zero row8434Orientation.signs 0 box8434_7_gram9_right

private def box8434_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram9_right 0 0 1 7 (85349007591587) false).map Grid.toRows)
private def box8434_7_gram11_left : Option (Grid 12) := box8434_7_gram11_leftRows.map Grid.ofRows
private theorem box8434_7_gram11_left_eq : splitChild? row8434Orientation.signs box8434_7_gram9_right 0 0 1 7 (85349007591587) false = box8434_7_gram11_left := by decide +kernel

private def box8434_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram9_right 0 0 1 7 (85349007591587) true).map Grid.toRows)
private def box8434_7_gram11_right : Option (Grid 12) := box8434_7_gram11_rightRows.map Grid.ofRows
private theorem box8434_7_gram11_right_eq : splitChild? row8434Orientation.signs box8434_7_gram9_right 0 0 1 7 (85349007591587) true = box8434_7_gram11_right := by decide +kernel

private def box8434_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram11_left.bind (run row8434Orientation.signs 19 0x605265915091607151a061a891a451a4a8949874a174a0749074507450626071407187417031))).map Grid.toRows)
private def box8434_7_gram12_run0 : Option (Grid 12) := box8434_7_gram12_run0Rows.map Grid.ofRows
private theorem box8434_7_gram12_run0_eq : (box8434_7_gram11_left.bind (run row8434Orientation.signs 19 0x605265915091607151a061a891a451a4a8949874a174a0749074507450626071407187417031)) = box8434_7_gram12_run0 := by decide +kernel

private theorem box8434_7_gram12_run : box8434_7_gram11_left.bind (run row8434Orientation.signs 19 0x605265915091607151a061a891a451a4a8949874a174a0749074507450626071407187417031) = box8434_7_gram12_run0 :=
  box8434_7_gram12_run0_eq

def box8434_7_gram12 : Tree 12 := .close 19 0x605265915091607151a061a891a451a4a8949874a174a0749074507450626071407187417031
private theorem box8434_7_gram12_checked : box8434_7_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_7_gram12_run (by decide +kernel)

private def box8434_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram11_right.bind (run row8434Orientation.signs 15 0x6052659160915091907151a061a8a09791a451a4a1747143437190717031))).map Grid.toRows)
private def box8434_7_gram13_run0 : Option (Grid 12) := box8434_7_gram13_run0Rows.map Grid.ofRows
private theorem box8434_7_gram13_run0_eq : (box8434_7_gram11_right.bind (run row8434Orientation.signs 15 0x6052659160915091907151a061a8a09791a451a4a1747143437190717031)) = box8434_7_gram13_run0 := by decide +kernel

private theorem box8434_7_gram13_run : box8434_7_gram11_right.bind (run row8434Orientation.signs 15 0x6052659160915091907151a061a8a09791a451a4a1747143437190717031) = box8434_7_gram13_run0 :=
  box8434_7_gram13_run0_eq

def box8434_7_gram13 : Tree 12 := .close 15 0x6052659160915091907151a061a8a09791a451a4a1747143437190717031
private theorem box8434_7_gram13_checked : box8434_7_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box8434_7_gram13_run (by decide +kernel)

def box8434_7_gram11 : Tree 12 := .split 0 0x0 1 7 (85349007591587) box8434_7_gram12 box8434_7_gram13
private theorem box8434_7_gram11_checked : box8434_7_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box8434_7_gram11_run box8434_7_gram11_left_eq box8434_7_gram11_right_eq box8434_7_gram12_checked box8434_7_gram13_checked

def box8434_7_gram9 : Tree 12 := .split 33 0x607161a8a097b487a89476949874a174b07490748074714343719071407187417031403176a864a8a894859498747143437198418741904140319174817471434371 1 8 (110352475806089) box8434_7_gram10 box8434_7_gram11
private theorem box8434_7_gram9_checked : box8434_7_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_7_gram9_run box8434_7_gram9_left_eq box8434_7_gram9_right_eq box8434_7_gram10_checked box8434_7_gram11_checked

def box8434_7_gram1 : Tree 12 := .split 3 0xa18461848041 1 7 (66039809964434) box8434_7_gram2 box8434_7_gram9
private theorem box8434_7_gram1_checked : box8434_7_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_7_gram1_run box8434_7_gram1_left_eq box8434_7_gram1_right_eq box8434_7_gram2_checked box8434_7_gram9_checked

private def box8434_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184))).map Grid.toRows)
private def box8434_7_gram14_run0 : Option (Grid 12) := box8434_7_gram14_run0Rows.map Grid.ofRows
private theorem box8434_7_gram14_run0_eq : (box8434_7_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184)) = box8434_7_gram14_run0 := by decide +kernel

private theorem box8434_7_gram14_run : box8434_7_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184) = box8434_7_gram14_run0 :=
  box8434_7_gram14_run0_eq

private def box8434_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram14_run0 0 0 1 7 (68456058562649) false).map Grid.toRows)
private def box8434_7_gram14_left : Option (Grid 12) := box8434_7_gram14_leftRows.map Grid.ofRows
private theorem box8434_7_gram14_left_eq : splitChild? row8434Orientation.signs box8434_7_gram14_run0 0 0 1 7 (68456058562649) false = box8434_7_gram14_left := by decide +kernel

private def box8434_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram14_run0 0 0 1 7 (68456058562649) true).map Grid.toRows)
private def box8434_7_gram14_right : Option (Grid 12) := box8434_7_gram14_rightRows.map Grid.ofRows
private theorem box8434_7_gram14_right_eq : splitChild? row8434Orientation.signs box8434_7_gram14_run0 0 0 1 7 (68456058562649) true = box8434_7_gram14_right := by decide +kernel

private def box8434_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram14_left.bind (run row8434Orientation.signs 10 0xa04161a991a490a4a174a0744071a041a1977031))).map Grid.toRows)
private def box8434_7_gram15_run0 : Option (Grid 12) := box8434_7_gram15_run0Rows.map Grid.ofRows
private theorem box8434_7_gram15_run0_eq : (box8434_7_gram14_left.bind (run row8434Orientation.signs 10 0xa04161a991a490a4a174a0744071a041a1977031)) = box8434_7_gram15_run0 := by decide +kernel

private theorem box8434_7_gram15_run : box8434_7_gram14_left.bind (run row8434Orientation.signs 10 0xa04161a991a490a4a174a0744071a041a1977031) = box8434_7_gram15_run0 :=
  box8434_7_gram15_run0_eq

private def box8434_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram15_run0 0 0 1 8 (169756072252495) false).map Grid.toRows)
private def box8434_7_gram15_left : Option (Grid 12) := box8434_7_gram15_leftRows.map Grid.ofRows
private theorem box8434_7_gram15_left_eq : splitChild? row8434Orientation.signs box8434_7_gram15_run0 0 0 1 8 (169756072252495) false = box8434_7_gram15_left := by decide +kernel

private def box8434_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram15_run0 0 0 1 8 (169756072252495) true).map Grid.toRows)
private def box8434_7_gram15_right : Option (Grid 12) := box8434_7_gram15_rightRows.map Grid.ofRows
private theorem box8434_7_gram15_right_eq : splitChild? row8434Orientation.signs box8434_7_gram15_run0 0 0 1 8 (169756072252495) true = box8434_7_gram15_right := by decide +kernel

private def box8434_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram15_left.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_7_gram16_run0 : Option (Grid 12) := box8434_7_gram16_run0Rows.map Grid.ofRows
private theorem box8434_7_gram16_run0_eq : (box8434_7_gram15_left.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_7_gram16_run0 := by decide +kernel

private theorem box8434_7_gram16_run : box8434_7_gram15_left.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_7_gram16_run0 :=
  box8434_7_gram16_run0_eq

private def box8434_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram16_run0 0 0 1 7 (44801330017714) false).map Grid.toRows)
private def box8434_7_gram16_left : Option (Grid 12) := box8434_7_gram16_leftRows.map Grid.ofRows
private theorem box8434_7_gram16_left_eq : splitChild? row8434Orientation.signs box8434_7_gram16_run0 0 0 1 7 (44801330017714) false = box8434_7_gram16_left := by decide +kernel

private def box8434_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram16_run0 0 0 1 7 (44801330017714) true).map Grid.toRows)
private def box8434_7_gram16_right : Option (Grid 12) := box8434_7_gram16_rightRows.map Grid.ofRows
private theorem box8434_7_gram16_right_eq : splitChild? row8434Orientation.signs box8434_7_gram16_run0 0 0 1 7 (44801330017714) true = box8434_7_gram16_right := by decide +kernel

private def box8434_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram16_left.bind (run row8434Orientation.signs 10 0xb174a074b48791a451a49874a174407187417031))).map Grid.toRows)
private def box8434_7_gram17_run0 : Option (Grid 12) := box8434_7_gram17_run0Rows.map Grid.ofRows
private theorem box8434_7_gram17_run0_eq : (box8434_7_gram16_left.bind (run row8434Orientation.signs 10 0xb174a074b48791a451a49874a174407187417031)) = box8434_7_gram17_run0 := by decide +kernel

private theorem box8434_7_gram17_run : box8434_7_gram16_left.bind (run row8434Orientation.signs 10 0xb174a074b48791a451a49874a174407187417031) = box8434_7_gram17_run0 :=
  box8434_7_gram17_run0_eq

private def box8434_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram17_run0 0 0 1 8 (151262423181755) false).map Grid.toRows)
private def box8434_7_gram17_left : Option (Grid 12) := box8434_7_gram17_leftRows.map Grid.ofRows
private theorem box8434_7_gram17_left_eq : splitChild? row8434Orientation.signs box8434_7_gram17_run0 0 0 1 8 (151262423181755) false = box8434_7_gram17_left := by decide +kernel

private def box8434_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram17_run0 0 0 1 8 (151262423181755) true).map Grid.toRows)
private def box8434_7_gram17_right : Option (Grid 12) := box8434_7_gram17_rightRows.map Grid.ofRows
private theorem box8434_7_gram17_right_eq : splitChild? row8434Orientation.signs box8434_7_gram17_run0 0 0 1 8 (151262423181755) true = box8434_7_gram17_right := by decide +kernel

private def box8434_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram17_left.bind (run row8434Orientation.signs 19 0xb0a5ba745062605250a1ba916591b481b0716071b04151b9b187769161a8b198a84198418741))).map Grid.toRows)
private def box8434_7_gram18_run0 : Option (Grid 12) := box8434_7_gram18_run0Rows.map Grid.ofRows
private theorem box8434_7_gram18_run0_eq : (box8434_7_gram17_left.bind (run row8434Orientation.signs 19 0xb0a5ba745062605250a1ba916591b481b0716071b04151b9b187769161a8b198a84198418741)) = box8434_7_gram18_run0 := by decide +kernel

private theorem box8434_7_gram18_run : box8434_7_gram17_left.bind (run row8434Orientation.signs 19 0xb0a5ba745062605250a1ba916591b481b0716071b04151b9b187769161a8b198a84198418741) = box8434_7_gram18_run0 :=
  box8434_7_gram18_run0_eq

def box8434_7_gram18 : Tree 12 := .close 19 0xb0a5ba745062605250a1ba916591b481b0716071b04151b9b187769161a8b198a84198418741
private theorem box8434_7_gram18_checked : box8434_7_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box8434_7_gram18_run (by decide +kernel)

private def box8434_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram17_right.bind (run row8434Orientation.signs 5 0xb184b471b187b1848741))).map Grid.toRows)
private def box8434_7_gram19_run0 : Option (Grid 12) := box8434_7_gram19_run0Rows.map Grid.ofRows
private theorem box8434_7_gram19_run0_eq : (box8434_7_gram17_right.bind (run row8434Orientation.signs 5 0xb184b471b187b1848741)) = box8434_7_gram19_run0 := by decide +kernel

private theorem box8434_7_gram19_run : box8434_7_gram17_right.bind (run row8434Orientation.signs 5 0xb184b471b187b1848741) = box8434_7_gram19_run0 :=
  box8434_7_gram19_run0_eq

def box8434_7_gram19 : Tree 12 := .close 5 0xb184b471b187b1848741
private theorem box8434_7_gram19_checked : box8434_7_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box8434_7_gram19_run (by decide +kernel)

def box8434_7_gram17 : Tree 12 := .split 10 0xb174a074b48791a451a49874a174407187417031 1 8 (151262423181755) box8434_7_gram18 box8434_7_gram19
private theorem box8434_7_gram17_checked : box8434_7_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box8434_7_gram17_run box8434_7_gram17_left_eq box8434_7_gram17_right_eq box8434_7_gram18_checked box8434_7_gram19_checked

private def box8434_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram16_right.bind (run row8434Orientation.signs 32 0x705454a3506260526591607151a0617053405320506250a176916591607151a0617053a961a89374506276916071a841617061a893a491a451a4a174a0745074437140717031))).map Grid.toRows)
private def box8434_7_gram20_run0 : Option (Grid 12) := box8434_7_gram20_run0Rows.map Grid.ofRows
private theorem box8434_7_gram20_run0_eq : (box8434_7_gram16_right.bind (run row8434Orientation.signs 32 0x705454a3506260526591607151a0617053405320506250a176916591607151a0617053a961a89374506276916071a841617061a893a491a451a4a174a0745074437140717031)) = box8434_7_gram20_run0 := by decide +kernel

private def box8434_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram20_run0.bind (run row8434Orientation.signs 3 0x705454a35062))).map Grid.toRows)
private def box8434_7_gram20_run32 : Option (Grid 12) := box8434_7_gram20_run32Rows.map Grid.ofRows
private theorem box8434_7_gram20_run32_eq : (box8434_7_gram20_run0.bind (run row8434Orientation.signs 3 0x705454a35062)) = box8434_7_gram20_run32 := by decide +kernel

private theorem box8434_7_gram20_run : box8434_7_gram16_right.bind (run row8434Orientation.signs 35 0x705454a3506260526591607151a0617053405320506250a176916591607151a0617053a961a89374506276916071a841617061a893a491a451a4a174a0745074437140717031) = box8434_7_gram20_run32 :=
  run_from_eq row8434Orientation.signs 32 3 0x705454a3506260526591607151a0617053405320506250a176916591607151a0617053a961a89374506276916071a841617061a893a491a451a4a174a0745074437140717031 box8434_7_gram20_run0_eq (box8434_7_gram20_run32_eq)

def box8434_7_gram20 : Tree 12 := .close 35 0x705454a3506260526591607151a0617053405320506250a176916591607151a0617053a961a89374506276916071a841617061a893a491a451a4a174a0745074437140717031
private theorem box8434_7_gram20_checked : box8434_7_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box8434_7_gram20_run (by decide +kernel)

def box8434_7_gram16 : Tree 12 := .split 2 0x769161a8 1 7 (44801330017714) box8434_7_gram17 box8434_7_gram20
private theorem box8434_7_gram16_checked : box8434_7_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box8434_7_gram16_run box8434_7_gram16_left_eq box8434_7_gram16_right_eq box8434_7_gram17_checked box8434_7_gram20_checked

private def box8434_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram15_right.bind (run row8434Orientation.signs 3 0xb184769161a8))).map Grid.toRows)
private def box8434_7_gram21_run0 : Option (Grid 12) := box8434_7_gram21_run0Rows.map Grid.ofRows
private theorem box8434_7_gram21_run0_eq : (box8434_7_gram15_right.bind (run row8434Orientation.signs 3 0xb184769161a8)) = box8434_7_gram21_run0 := by decide +kernel

private theorem box8434_7_gram21_run : box8434_7_gram15_right.bind (run row8434Orientation.signs 3 0xb184769161a8) = box8434_7_gram21_run0 :=
  box8434_7_gram21_run0_eq

private def box8434_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram21_run0 0 0 1 7 (44801330017714) false).map Grid.toRows)
private def box8434_7_gram21_left : Option (Grid 12) := box8434_7_gram21_leftRows.map Grid.ofRows
private theorem box8434_7_gram21_left_eq : splitChild? row8434Orientation.signs box8434_7_gram21_run0 0 0 1 7 (44801330017714) false = box8434_7_gram21_left := by decide +kernel

private def box8434_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram21_run0 0 0 1 7 (44801330017714) true).map Grid.toRows)
private def box8434_7_gram21_right : Option (Grid 12) := box8434_7_gram21_rightRows.map Grid.ofRows
private theorem box8434_7_gram21_right_eq : splitChild? row8434Orientation.signs box8434_7_gram21_run0 0 0 1 7 (44801330017714) true = box8434_7_gram21_right := by decide +kernel

private def box8434_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram21_left.bind (run row8434Orientation.signs 6 0xb184b471b187b174b4878741))).map Grid.toRows)
private def box8434_7_gram22_run0 : Option (Grid 12) := box8434_7_gram22_run0Rows.map Grid.ofRows
private theorem box8434_7_gram22_run0_eq : (box8434_7_gram21_left.bind (run row8434Orientation.signs 6 0xb184b471b187b174b4878741)) = box8434_7_gram22_run0 := by decide +kernel

private theorem box8434_7_gram22_run : box8434_7_gram21_left.bind (run row8434Orientation.signs 6 0xb184b471b187b174b4878741) = box8434_7_gram22_run0 :=
  box8434_7_gram22_run0_eq

def box8434_7_gram22 : Tree 12 := .close 6 0xb184b471b187b174b4878741
private theorem box8434_7_gram22_checked : box8434_7_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box8434_7_gram22_run (by decide +kernel)

private def box8434_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram21_right.bind (run row8434Orientation.signs 29 0x6052659151a050b9b087b0a5b0746074b043506250a17691659151b9b48791a451a4a1746174a07490746074b073647143718071407187417031))).map Grid.toRows)
private def box8434_7_gram23_run0 : Option (Grid 12) := box8434_7_gram23_run0Rows.map Grid.ofRows
private theorem box8434_7_gram23_run0_eq : (box8434_7_gram21_right.bind (run row8434Orientation.signs 29 0x6052659151a050b9b087b0a5b0746074b043506250a17691659151b9b48791a451a4a1746174a07490746074b073647143718071407187417031)) = box8434_7_gram23_run0 := by decide +kernel

private theorem box8434_7_gram23_run : box8434_7_gram21_right.bind (run row8434Orientation.signs 29 0x6052659151a050b9b087b0a5b0746074b043506250a17691659151b9b48791a451a4a1746174a07490746074b073647143718071407187417031) = box8434_7_gram23_run0 :=
  box8434_7_gram23_run0_eq

def box8434_7_gram23 : Tree 12 := .close 29 0x6052659151a050b9b087b0a5b0746074b043506250a17691659151b9b48791a451a4a1746174a07490746074b073647143718071407187417031
private theorem box8434_7_gram23_checked : box8434_7_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box8434_7_gram23_run (by decide +kernel)

def box8434_7_gram21 : Tree 12 := .split 3 0xb184769161a8 1 7 (44801330017714) box8434_7_gram22 box8434_7_gram23
private theorem box8434_7_gram21_checked : box8434_7_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box8434_7_gram21_run box8434_7_gram21_left_eq box8434_7_gram21_right_eq box8434_7_gram22_checked box8434_7_gram23_checked

def box8434_7_gram15 : Tree 12 := .split 10 0xa04161a991a490a4a174a0744071a041a1977031 1 8 (169756072252495) box8434_7_gram16 box8434_7_gram21
private theorem box8434_7_gram15_checked : box8434_7_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box8434_7_gram15_run box8434_7_gram15_left_eq box8434_7_gram15_right_eq box8434_7_gram16_checked box8434_7_gram21_checked

private def box8434_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram14_right.bind (run row8434Orientation.signs 31 0x53a9a031403151b9a3976397a09791a451a49374a17490745074b07371434371907171434371407170317143437190414031a19793a4b174917471434371))).map Grid.toRows)
private def box8434_7_gram24_run0 : Option (Grid 12) := box8434_7_gram24_run0Rows.map Grid.ofRows
private theorem box8434_7_gram24_run0_eq : (box8434_7_gram14_right.bind (run row8434Orientation.signs 31 0x53a9a031403151b9a3976397a09791a451a49374a17490745074b07371434371907171434371407170317143437190414031a19793a4b174917471434371)) = box8434_7_gram24_run0 := by decide +kernel

private theorem box8434_7_gram24_run : box8434_7_gram14_right.bind (run row8434Orientation.signs 31 0x53a9a031403151b9a3976397a09791a451a49374a17490745074b07371434371907171434371407170317143437190414031a19793a4b174917471434371) = box8434_7_gram24_run0 :=
  box8434_7_gram24_run0_eq

private def box8434_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram24_run0 0 0 1 8 (169756072252495) false).map Grid.toRows)
private def box8434_7_gram24_left : Option (Grid 12) := box8434_7_gram24_leftRows.map Grid.ofRows
private theorem box8434_7_gram24_left_eq : splitChild? row8434Orientation.signs box8434_7_gram24_run0 0 0 1 8 (169756072252495) false = box8434_7_gram24_left := by decide +kernel

private def box8434_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram24_run0 0 0 1 8 (169756072252495) true).map Grid.toRows)
private def box8434_7_gram24_right : Option (Grid 12) := box8434_7_gram24_rightRows.map Grid.ofRows
private theorem box8434_7_gram24_right_eq : splitChild? row8434Orientation.signs box8434_7_gram24_run0 0 0 1 8 (169756072252495) true = box8434_7_gram24_right := by decide +kernel

private def box8434_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_7_gram25_run0 : Option (Grid 12) := box8434_7_gram25_run0Rows.map Grid.ofRows
private theorem box8434_7_gram25_run0_eq : (box8434_7_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_7_gram25_run0 := by decide +kernel

private theorem box8434_7_gram25_run : box8434_7_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_7_gram25_run0 :=
  box8434_7_gram25_run0_eq

private def box8434_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram25_run0 0 0 1 8 (151262423181755) false).map Grid.toRows)
private def box8434_7_gram25_left : Option (Grid 12) := box8434_7_gram25_leftRows.map Grid.ofRows
private theorem box8434_7_gram25_left_eq : splitChild? row8434Orientation.signs box8434_7_gram25_run0 0 0 1 8 (151262423181755) false = box8434_7_gram25_left := by decide +kernel

private def box8434_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram25_run0 0 0 1 8 (151262423181755) true).map Grid.toRows)
private def box8434_7_gram25_right : Option (Grid 12) := box8434_7_gram25_rightRows.map Grid.ofRows
private theorem box8434_7_gram25_right_eq : splitChild? row8434Orientation.signs box8434_7_gram25_run0 0 0 1 8 (151262423181755) true = box8434_7_gram25_right := by decide +kernel

private def box8434_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram25_left.bind (run row8434Orientation.signs 14 0x5470754054a750626052659151a0754050626591607161a8a89498a1))).map Grid.toRows)
private def box8434_7_gram26_run0 : Option (Grid 12) := box8434_7_gram26_run0Rows.map Grid.ofRows
private theorem box8434_7_gram26_run0_eq : (box8434_7_gram25_left.bind (run row8434Orientation.signs 14 0x5470754054a750626052659151a0754050626591607161a8a89498a1)) = box8434_7_gram26_run0 := by decide +kernel

private theorem box8434_7_gram26_run : box8434_7_gram25_left.bind (run row8434Orientation.signs 14 0x5470754054a750626052659151a0754050626591607161a8a89498a1) = box8434_7_gram26_run0 :=
  box8434_7_gram26_run0_eq

def box8434_7_gram26 : Tree 12 := .close 14 0x5470754054a750626052659151a0754050626591607161a8a89498a1
private theorem box8434_7_gram26_checked : box8434_7_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box8434_7_gram26_run (by decide +kernel)

private def box8434_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram25_right.bind (run row8434Orientation.signs 19 0x54707540507454a35062659151a07540531050745062659151a0506260717691659161a8a841))).map Grid.toRows)
private def box8434_7_gram27_run0 : Option (Grid 12) := box8434_7_gram27_run0Rows.map Grid.ofRows
private theorem box8434_7_gram27_run0_eq : (box8434_7_gram25_right.bind (run row8434Orientation.signs 19 0x54707540507454a35062659151a07540531050745062659151a0506260717691659161a8a841)) = box8434_7_gram27_run0 := by decide +kernel

private theorem box8434_7_gram27_run : box8434_7_gram25_right.bind (run row8434Orientation.signs 19 0x54707540507454a35062659151a07540531050745062659151a0506260717691659161a8a841) = box8434_7_gram27_run0 :=
  box8434_7_gram27_run0_eq

def box8434_7_gram27 : Tree 12 := .close 19 0x54707540507454a35062659151a07540531050745062659151a0506260717691659161a8a841
private theorem box8434_7_gram27_checked : box8434_7_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box8434_7_gram27_run (by decide +kernel)

def box8434_7_gram25 : Tree 12 := .split 2 0x769161a8 1 8 (151262423181755) box8434_7_gram26 box8434_7_gram27
private theorem box8434_7_gram25_checked : box8434_7_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box8434_7_gram25_run box8434_7_gram25_left_eq box8434_7_gram25_right_eq box8434_7_gram26_checked box8434_7_gram27_checked

private def box8434_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184))).map Grid.toRows)
private def box8434_7_gram28_run0 : Option (Grid 12) := box8434_7_gram28_run0Rows.map Grid.ofRows
private theorem box8434_7_gram28_run0_eq : (box8434_7_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184)) = box8434_7_gram28_run0 := by decide +kernel

private theorem box8434_7_gram28_run : box8434_7_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184) = box8434_7_gram28_run0 :=
  box8434_7_gram28_run0_eq

private def box8434_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram28_run0 0 0 1 8 (188249721323235) false).map Grid.toRows)
private def box8434_7_gram28_left : Option (Grid 12) := box8434_7_gram28_leftRows.map Grid.ofRows
private theorem box8434_7_gram28_left_eq : splitChild? row8434Orientation.signs box8434_7_gram28_run0 0 0 1 8 (188249721323235) false = box8434_7_gram28_left := by decide +kernel

private def box8434_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram28_run0 0 0 1 8 (188249721323235) true).map Grid.toRows)
private def box8434_7_gram28_right : Option (Grid 12) := box8434_7_gram28_rightRows.map Grid.ofRows
private theorem box8434_7_gram28_right_eq : splitChild? row8434Orientation.signs box8434_7_gram28_run0 0 0 1 8 (188249721323235) true = box8434_7_gram28_right := by decide +kernel

private def box8434_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram28_left.bind (run row8434Orientation.signs 4 0x7691659161a898a1))).map Grid.toRows)
private def box8434_7_gram29_run0 : Option (Grid 12) := box8434_7_gram29_run0Rows.map Grid.ofRows
private theorem box8434_7_gram29_run0_eq : (box8434_7_gram28_left.bind (run row8434Orientation.signs 4 0x7691659161a898a1)) = box8434_7_gram29_run0 := by decide +kernel

private theorem box8434_7_gram29_run : box8434_7_gram28_left.bind (run row8434Orientation.signs 4 0x7691659161a898a1) = box8434_7_gram29_run0 :=
  box8434_7_gram29_run0_eq

private def box8434_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram29_run0 0 0 1 7 (86197672158970) false).map Grid.toRows)
private def box8434_7_gram29_left : Option (Grid 12) := box8434_7_gram29_leftRows.map Grid.ofRows
private theorem box8434_7_gram29_left_eq : splitChild? row8434Orientation.signs box8434_7_gram29_run0 0 0 1 7 (86197672158970) false = box8434_7_gram29_left := by decide +kernel

private def box8434_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram29_run0 0 0 1 7 (86197672158970) true).map Grid.toRows)
private def box8434_7_gram29_right : Option (Grid 12) := box8434_7_gram29_rightRows.map Grid.ofRows
private theorem box8434_7_gram29_right_eq : splitChild? row8434Orientation.signs box8434_7_gram29_run0 0 0 1 7 (86197672158970) true = box8434_7_gram29_right := by decide +kernel

private def box8434_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram29_left.bind (run row8434Orientation.signs 20 0x605265915091607151a061a891a451a4a8949874a174a07490745074506276916071407187417031))).map Grid.toRows)
private def box8434_7_gram30_run0 : Option (Grid 12) := box8434_7_gram30_run0Rows.map Grid.ofRows
private theorem box8434_7_gram30_run0_eq : (box8434_7_gram29_left.bind (run row8434Orientation.signs 20 0x605265915091607151a061a891a451a4a8949874a174a07490745074506276916071407187417031)) = box8434_7_gram30_run0 := by decide +kernel

private theorem box8434_7_gram30_run : box8434_7_gram29_left.bind (run row8434Orientation.signs 20 0x605265915091607151a061a891a451a4a8949874a174a07490745074506276916071407187417031) = box8434_7_gram30_run0 :=
  box8434_7_gram30_run0_eq

def box8434_7_gram30 : Tree 12 := .close 20 0x605265915091607151a061a891a451a4a8949874a174a07490745074506276916071407187417031
private theorem box8434_7_gram30_checked : box8434_7_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box8434_7_gram30_run (by decide +kernel)

private def box8434_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram29_right.bind (run row8434Orientation.signs 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031))).map Grid.toRows)
private def box8434_7_gram31_run0 : Option (Grid 12) := box8434_7_gram31_run0Rows.map Grid.ofRows
private theorem box8434_7_gram31_run0_eq : (box8434_7_gram29_right.bind (run row8434Orientation.signs 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031)) = box8434_7_gram31_run0 := by decide +kernel

private theorem box8434_7_gram31_run : box8434_7_gram29_right.bind (run row8434Orientation.signs 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031) = box8434_7_gram31_run0 :=
  box8434_7_gram31_run0_eq

def box8434_7_gram31 : Tree 12 := .close 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031
private theorem box8434_7_gram31_checked : box8434_7_gram31.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box8434_7_gram31_run (by decide +kernel)

def box8434_7_gram29 : Tree 12 := .split 4 0x7691659161a898a1 1 7 (86197672158970) box8434_7_gram30 box8434_7_gram31
private theorem box8434_7_gram29_checked : box8434_7_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box8434_7_gram29_run box8434_7_gram29_left_eq box8434_7_gram29_right_eq box8434_7_gram30_checked box8434_7_gram31_checked

private def box8434_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram28_right.bind (run row8434Orientation.signs 7 0x51b963a883a6b184769161a88341))).map Grid.toRows)
private def box8434_7_gram32_run0 : Option (Grid 12) := box8434_7_gram32_run0Rows.map Grid.ofRows
private theorem box8434_7_gram32_run0_eq : (box8434_7_gram28_right.bind (run row8434Orientation.signs 7 0x51b963a883a6b184769161a88341)) = box8434_7_gram32_run0 := by decide +kernel

private theorem box8434_7_gram32_run : box8434_7_gram28_right.bind (run row8434Orientation.signs 7 0x51b963a883a6b184769161a88341) = box8434_7_gram32_run0 :=
  box8434_7_gram32_run0_eq

private def box8434_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram32_run0 0 0 1 7 (86197672158970) false).map Grid.toRows)
private def box8434_7_gram32_left : Option (Grid 12) := box8434_7_gram32_leftRows.map Grid.ofRows
private theorem box8434_7_gram32_left_eq : splitChild? row8434Orientation.signs box8434_7_gram32_run0 0 0 1 7 (86197672158970) false = box8434_7_gram32_left := by decide +kernel

private def box8434_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_7_gram32_run0 0 0 1 7 (86197672158970) true).map Grid.toRows)
private def box8434_7_gram32_right : Option (Grid 12) := box8434_7_gram32_rightRows.map Grid.ofRows
private theorem box8434_7_gram32_right_eq : splitChild? row8434Orientation.signs box8434_7_gram32_run0 0 0 1 7 (86197672158970) true = box8434_7_gram32_right := by decide +kernel

private def box8434_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram32_left.bind (run row8434Orientation.signs 17 0xb095b07450745062659151a0b48791746174a0749074607476916471407187417031))).map Grid.toRows)
private def box8434_7_gram33_run0 : Option (Grid 12) := box8434_7_gram33_run0Rows.map Grid.ofRows
private theorem box8434_7_gram33_run0_eq : (box8434_7_gram32_left.bind (run row8434Orientation.signs 17 0xb095b07450745062659151a0b48791746174a0749074607476916471407187417031)) = box8434_7_gram33_run0 := by decide +kernel

private theorem box8434_7_gram33_run : box8434_7_gram32_left.bind (run row8434Orientation.signs 17 0xb095b07450745062659151a0b48791746174a0749074607476916471407187417031) = box8434_7_gram33_run0 :=
  box8434_7_gram33_run0_eq

def box8434_7_gram33 : Tree 12 := .close 17 0xb095b07450745062659151a0b48791746174a0749074607476916471407187417031
private theorem box8434_7_gram33_checked : box8434_7_gram33.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box8434_7_gram33_run (by decide +kernel)

private def box8434_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram32_right.bind (run row8434Orientation.signs 32 0x705454a340535362506254a175916591609150914371907140717031403151a053b953a963a861a8a397a097b38791a451a493746374a174907464a3a84371435091837143719071407187417031))).map Grid.toRows)
private def box8434_7_gram34_run0 : Option (Grid 12) := box8434_7_gram34_run0Rows.map Grid.ofRows
private theorem box8434_7_gram34_run0_eq : (box8434_7_gram32_right.bind (run row8434Orientation.signs 32 0x705454a340535362506254a175916591609150914371907140717031403151a053b953a963a861a8a397a097b38791a451a493746374a174907464a3a84371435091837143719071407187417031)) = box8434_7_gram34_run0 := by decide +kernel

private def box8434_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_7_gram34_run0.bind (run row8434Orientation.signs 7 0x705454a340535362506254a17591))).map Grid.toRows)
private def box8434_7_gram34_run32 : Option (Grid 12) := box8434_7_gram34_run32Rows.map Grid.ofRows
private theorem box8434_7_gram34_run32_eq : (box8434_7_gram34_run0.bind (run row8434Orientation.signs 7 0x705454a340535362506254a17591)) = box8434_7_gram34_run32 := by decide +kernel

private theorem box8434_7_gram34_run : box8434_7_gram32_right.bind (run row8434Orientation.signs 39 0x705454a340535362506254a175916591609150914371907140717031403151a053b953a963a861a8a397a097b38791a451a493746374a174907464a3a84371435091837143719071407187417031) = box8434_7_gram34_run32 :=
  run_from_eq row8434Orientation.signs 32 7 0x705454a340535362506254a175916591609150914371907140717031403151a053b953a963a861a8a397a097b38791a451a493746374a174907464a3a84371435091837143719071407187417031 box8434_7_gram34_run0_eq (box8434_7_gram34_run32_eq)

def box8434_7_gram34 : Tree 12 := .close 39 0x705454a340535362506254a175916591609150914371907140717031403151a053b953a963a861a8a397a097b38791a451a493746374a174907464a3a84371435091837143719071407187417031
private theorem box8434_7_gram34_checked : box8434_7_gram34.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box8434_7_gram34_run (by decide +kernel)

def box8434_7_gram32 : Tree 12 := .split 7 0x51b963a883a6b184769161a88341 1 7 (86197672158970) box8434_7_gram33 box8434_7_gram34
private theorem box8434_7_gram32_checked : box8434_7_gram32.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box8434_7_gram32_run box8434_7_gram32_left_eq box8434_7_gram32_right_eq box8434_7_gram33_checked box8434_7_gram34_checked

def box8434_7_gram28 : Tree 12 := .split 2 0x51b9b184 1 8 (188249721323235) box8434_7_gram29 box8434_7_gram32
private theorem box8434_7_gram28_checked : box8434_7_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box8434_7_gram28_run box8434_7_gram28_left_eq box8434_7_gram28_right_eq box8434_7_gram29_checked box8434_7_gram32_checked

def box8434_7_gram24 : Tree 12 := .split 31 0x53a9a031403151b9a3976397a09791a451a49374a17490745074b07371434371907171434371407170317143437190414031a19793a4b174917471434371 1 8 (169756072252495) box8434_7_gram25 box8434_7_gram28
private theorem box8434_7_gram24_checked : box8434_7_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box8434_7_gram24_run box8434_7_gram24_left_eq box8434_7_gram24_right_eq box8434_7_gram25_checked box8434_7_gram28_checked

def box8434_7_gram14 : Tree 12 := .split 2 0xb1846184 1 7 (68456058562649) box8434_7_gram15 box8434_7_gram24
private theorem box8434_7_gram14_checked : box8434_7_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_7_gram14_run box8434_7_gram14_left_eq box8434_7_gram14_right_eq box8434_7_gram15_checked box8434_7_gram24_checked

def box8434_7_gram0 : Tree 12 := .split 18 0x40313210714343712130321054b976a864a887a6ba95b49575b49874b374817421303210 1 8 (132768774111015) box8434_7_gram1 box8434_7_gram14
private theorem box8434_7_gram0_checked : box8434_7_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_7_start = true :=
  Tree.checkToFrom_split_eq box8434_7_gram0_run box8434_7_gram0_left_eq box8434_7_gram0_right_eq box8434_7_gram1_checked box8434_7_gram14_checked

def box8434_7 : CoherenceTree 12 := .box box8434_7_gram0

theorem box8434_7_checked : box8434_7.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box8434_7_gram0)
    box8434_7_start_eq box8434_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
