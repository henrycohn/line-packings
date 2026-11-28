module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27759_14_start : Option (Grid 12) := box27759_14_startRows.map Grid.ofRows
private theorem box27759_14_start_eq : (some (angleStart row27759Pattern row27759Cuts (208959985835573, 209329421742506))) = box27759_14_start := by decide +kernel

private def box27759_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_start.bind (run row27759Orientation.signs 3 0xba828271a051))).map Grid.toRows)
private def box27759_14_gram0_run0 : Option (Grid 12) := box27759_14_gram0_run0Rows.map Grid.ofRows
private theorem box27759_14_gram0_run0_eq : (box27759_14_start.bind (run row27759Orientation.signs 3 0xba828271a051)) = box27759_14_gram0_run0 := by decide +kernel

private theorem box27759_14_gram0_run : box27759_14_start.bind (run row27759Orientation.signs 3 0xba828271a051) = box27759_14_gram0_run0 :=
  box27759_14_gram0_run0_eq

private def box27759_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram0_run0 0 0 8 9 (121023470286590) false).map Grid.toRows)
private def box27759_14_gram0_left : Option (Grid 12) := box27759_14_gram0_leftRows.map Grid.ofRows
private theorem box27759_14_gram0_left_eq : splitChild? row27759Orientation.signs box27759_14_gram0_run0 0 0 8 9 (121023470286590) false = box27759_14_gram0_left := by decide +kernel

private def box27759_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram0_run0 0 0 8 9 (121023470286590) true).map Grid.toRows)
private def box27759_14_gram0_right : Option (Grid 12) := box27759_14_gram0_rightRows.map Grid.ofRows
private theorem box27759_14_gram0_right_eq : splitChild? row27759Orientation.signs box27759_14_gram0_run0 0 0 8 9 (121023470286590) true = box27759_14_gram0_right := by decide +kernel

private def box27759_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183))).map Grid.toRows)
private def box27759_14_gram1_run0 : Option (Grid 12) := box27759_14_gram1_run0Rows.map Grid.ofRows
private theorem box27759_14_gram1_run0_eq : (box27759_14_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183)) = box27759_14_gram1_run0 := by decide +kernel

private theorem box27759_14_gram1_run : box27759_14_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183) = box27759_14_gram1_run0 :=
  box27759_14_gram1_run0_eq

private def box27759_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram1_run0 0 0 1 9 (145510241815949) false).map Grid.toRows)
private def box27759_14_gram1_left : Option (Grid 12) := box27759_14_gram1_leftRows.map Grid.ofRows
private theorem box27759_14_gram1_left_eq : splitChild? row27759Orientation.signs box27759_14_gram1_run0 0 0 1 9 (145510241815949) false = box27759_14_gram1_left := by decide +kernel

private def box27759_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram1_run0 0 0 1 9 (145510241815949) true).map Grid.toRows)
private def box27759_14_gram1_right : Option (Grid 12) := box27759_14_gram1_rightRows.map Grid.ofRows
private theorem box27759_14_gram1_right_eq : splitChild? row27759Orientation.signs box27759_14_gram1_run0 0 0 1 9 (145510241815949) true = box27759_14_gram1_right := by decide +kernel

private def box27759_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram1_left.bind (run row27759Orientation.signs 7 0xb531b493b1938193439180915091))).map Grid.toRows)
private def box27759_14_gram2_run0 : Option (Grid 12) := box27759_14_gram2_run0Rows.map Grid.ofRows
private theorem box27759_14_gram2_run0_eq : (box27759_14_gram1_left.bind (run row27759Orientation.signs 7 0xb531b493b1938193439180915091)) = box27759_14_gram2_run0 := by decide +kernel

private theorem box27759_14_gram2_run : box27759_14_gram1_left.bind (run row27759Orientation.signs 7 0xb531b493b1938193439180915091) = box27759_14_gram2_run0 :=
  box27759_14_gram2_run0_eq

private def box27759_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram2_run0 0 0 8 9 (77636583934731) false).map Grid.toRows)
private def box27759_14_gram2_left : Option (Grid 12) := box27759_14_gram2_leftRows.map Grid.ofRows
private theorem box27759_14_gram2_left_eq : splitChild? row27759Orientation.signs box27759_14_gram2_run0 0 0 8 9 (77636583934731) false = box27759_14_gram2_left := by decide +kernel

private def box27759_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram2_run0 0 0 8 9 (77636583934731) true).map Grid.toRows)
private def box27759_14_gram2_right : Option (Grid 12) := box27759_14_gram2_rightRows.map Grid.ofRows
private theorem box27759_14_gram2_right_eq : splitChild? row27759Orientation.signs box27759_14_gram2_run0 0 0 8 9 (77636583934731) true = box27759_14_gram2_right := by decide +kernel

private def box27759_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram2_left.bind (run row27759Orientation.signs 10 0x41a5a495a195a9539541534143b9b398a9839183))).map Grid.toRows)
private def box27759_14_gram3_run0 : Option (Grid 12) := box27759_14_gram3_run0Rows.map Grid.ofRows
private theorem box27759_14_gram3_run0_eq : (box27759_14_gram2_left.bind (run row27759Orientation.signs 10 0x41a5a495a195a9539541534143b9b398a9839183)) = box27759_14_gram3_run0 := by decide +kernel

private theorem box27759_14_gram3_run : box27759_14_gram2_left.bind (run row27759Orientation.signs 10 0x41a5a495a195a9539541534143b9b398a9839183) = box27759_14_gram3_run0 :=
  box27759_14_gram3_run0_eq

def box27759_14_gram3 : Tree 12 := .close 10 0x41a5a495a195a9539541534143b9b398a9839183
private theorem box27759_14_gram3_checked : box27759_14_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_14_gram3_run (by decide +kernel)

private def box27759_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram2_right.bind (run row27759Orientation.signs 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398))).map Grid.toRows)
private def box27759_14_gram4_run0 : Option (Grid 12) := box27759_14_gram4_run0Rows.map Grid.ofRows
private theorem box27759_14_gram4_run0_eq : (box27759_14_gram2_right.bind (run row27759Orientation.signs 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398)) = box27759_14_gram4_run0 := by decide +kernel

private theorem box27759_14_gram4_run : box27759_14_gram2_right.bind (run row27759Orientation.signs 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398) = box27759_14_gram4_run0 :=
  box27759_14_gram4_run0_eq

private def box27759_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram4_run0 0 0 1 9 (113600651852671) false).map Grid.toRows)
private def box27759_14_gram4_left : Option (Grid 12) := box27759_14_gram4_leftRows.map Grid.ofRows
private theorem box27759_14_gram4_left_eq : splitChild? row27759Orientation.signs box27759_14_gram4_run0 0 0 1 9 (113600651852671) false = box27759_14_gram4_left := by decide +kernel

private def box27759_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram4_run0 0 0 1 9 (113600651852671) true).map Grid.toRows)
private def box27759_14_gram4_right : Option (Grid 12) := box27759_14_gram4_rightRows.map Grid.ofRows
private theorem box27759_14_gram4_right_eq : splitChild? row27759Orientation.signs box27759_14_gram4_run0 0 0 1 9 (113600651852671) true = box27759_14_gram4_right := by decide +kernel

private def box27759_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram4_left.bind (run row27759Orientation.signs 23 0xa953a971974153419731a730a195a0957194a1547054a783a483a083a95390537591739143918091509197419541))).map Grid.toRows)
private def box27759_14_gram5_run0 : Option (Grid 12) := box27759_14_gram5_run0Rows.map Grid.ofRows
private theorem box27759_14_gram5_run0_eq : (box27759_14_gram4_left.bind (run row27759Orientation.signs 23 0xa953a971974153419731a730a195a0957194a1547054a783a483a083a95390537591739143918091509197419541)) = box27759_14_gram5_run0 := by decide +kernel

private theorem box27759_14_gram5_run : box27759_14_gram4_left.bind (run row27759Orientation.signs 23 0xa953a971974153419731a730a195a0957194a1547054a783a483a083a95390537591739143918091509197419541) = box27759_14_gram5_run0 :=
  box27759_14_gram5_run0_eq

def box27759_14_gram5 : Tree 12 := .close 23 0xa953a971974153419731a730a195a0957194a1547054a783a483a083a95390537591739143918091509197419541
private theorem box27759_14_gram5_checked : box27759_14_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_14_gram5_run (by decide +kernel)

private def box27759_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram4_right.bind (run row27759Orientation.signs 12 0x41a5a495a195a953534143b9b395b5a8b593859343919541))).map Grid.toRows)
private def box27759_14_gram6_run0 : Option (Grid 12) := box27759_14_gram6_run0Rows.map Grid.ofRows
private theorem box27759_14_gram6_run0_eq : (box27759_14_gram4_right.bind (run row27759Orientation.signs 12 0x41a5a495a195a953534143b9b395b5a8b593859343919541)) = box27759_14_gram6_run0 := by decide +kernel

private theorem box27759_14_gram6_run : box27759_14_gram4_right.bind (run row27759Orientation.signs 12 0x41a5a495a195a953534143b9b395b5a8b593859343919541) = box27759_14_gram6_run0 :=
  box27759_14_gram6_run0_eq

def box27759_14_gram6 : Tree 12 := .close 12 0x41a5a495a195a953534143b9b395b5a8b593859343919541
private theorem box27759_14_gram6_checked : box27759_14_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27759_14_gram6_run (by decide +kernel)

def box27759_14_gram4 : Tree 12 := .split 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398 1 9 (113600651852671) box27759_14_gram5 box27759_14_gram6
private theorem box27759_14_gram4_checked : box27759_14_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_14_gram4_run box27759_14_gram4_left_eq box27759_14_gram4_right_eq box27759_14_gram5_checked box27759_14_gram6_checked

def box27759_14_gram2 : Tree 12 := .split 7 0xb531b493b1938193439180915091 8 9 (77636583934731) box27759_14_gram3 box27759_14_gram4
private theorem box27759_14_gram2_checked : box27759_14_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_14_gram2_run box27759_14_gram2_left_eq box27759_14_gram2_right_eq box27759_14_gram3_checked box27759_14_gram4_checked

private theorem box27759_14_gram7_run : box27759_14_gram1_right.bind (run row27759Orientation.signs 0 0x0) = box27759_14_gram1_right :=
  run_from_zero row27759Orientation.signs 0 box27759_14_gram1_right

private def box27759_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram1_right 0 0 8 9 (76870494558632) false).map Grid.toRows)
private def box27759_14_gram7_left : Option (Grid 12) := box27759_14_gram7_leftRows.map Grid.ofRows
private theorem box27759_14_gram7_left_eq : splitChild? row27759Orientation.signs box27759_14_gram1_right 0 0 8 9 (76870494558632) false = box27759_14_gram7_left := by decide +kernel

private def box27759_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram1_right 0 0 8 9 (76870494558632) true).map Grid.toRows)
private def box27759_14_gram7_right : Option (Grid 12) := box27759_14_gram7_rightRows.map Grid.ofRows
private theorem box27759_14_gram7_right_eq : splitChild? row27759Orientation.signs box27759_14_gram1_right 0 0 8 9 (76870494558632) true = box27759_14_gram7_right := by decide +kernel

private def box27759_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram7_left.bind (run row27759Orientation.signs 28 0xb083504340b1b490439043b9b39897b498b340b1b490b39898b3b193b083b39898b3b398a15498b3b398a49598b3a093a953b3988093a983))).map Grid.toRows)
private def box27759_14_gram8_run0 : Option (Grid 12) := box27759_14_gram8_run0Rows.map Grid.ofRows
private theorem box27759_14_gram8_run0_eq : (box27759_14_gram7_left.bind (run row27759Orientation.signs 28 0xb083504340b1b490439043b9b39897b498b340b1b490b39898b3b193b083b39898b3b398a15498b3b398a49598b3a093a953b3988093a983)) = box27759_14_gram8_run0 := by decide +kernel

private theorem box27759_14_gram8_run : box27759_14_gram7_left.bind (run row27759Orientation.signs 28 0xb083504340b1b490439043b9b39897b498b340b1b490b39898b3b193b083b39898b3b398a15498b3b398a49598b3a093a953b3988093a983) = box27759_14_gram8_run0 :=
  box27759_14_gram8_run0_eq

private def box27759_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram8_run0 0 0 1 9 (177419831779227) false).map Grid.toRows)
private def box27759_14_gram8_left : Option (Grid 12) := box27759_14_gram8_leftRows.map Grid.ofRows
private theorem box27759_14_gram8_left_eq : splitChild? row27759Orientation.signs box27759_14_gram8_run0 0 0 1 9 (177419831779227) false = box27759_14_gram8_left := by decide +kernel

private def box27759_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram8_run0 0 0 1 9 (177419831779227) true).map Grid.toRows)
private def box27759_14_gram8_right : Option (Grid 12) := box27759_14_gram8_rightRows.map Grid.ofRows
private theorem box27759_14_gram8_right_eq : splitChild? row27759Orientation.signs box27759_14_gram8_run0 0 0 1 9 (177419831779227) true = box27759_14_gram8_right := by decide +kernel

private def box27759_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram8_left.bind (run row27759Orientation.signs 30 0x917597a475a491a4a7947594a974a754a154a953a45343b19781a4515341a43043b9a1b8a09597b47594b1938193a95343915091a05195419031b490))).map Grid.toRows)
private def box27759_14_gram9_run0 : Option (Grid 12) := box27759_14_gram9_run0Rows.map Grid.ofRows
private theorem box27759_14_gram9_run0_eq : (box27759_14_gram8_left.bind (run row27759Orientation.signs 30 0x917597a475a491a4a7947594a974a754a154a953a45343b19781a4515341a43043b9a1b8a09597b47594b1938193a95343915091a05195419031b490)) = box27759_14_gram9_run0 := by decide +kernel

private theorem box27759_14_gram9_run : box27759_14_gram8_left.bind (run row27759Orientation.signs 30 0x917597a475a491a4a7947594a974a754a154a953a45343b19781a4515341a43043b9a1b8a09597b47594b1938193a95343915091a05195419031b490) = box27759_14_gram9_run0 :=
  box27759_14_gram9_run0_eq

def box27759_14_gram9 : Tree 12 := .close 30 0x917597a475a491a4a7947594a974a754a154a953a45343b19781a4515341a43043b9a1b8a09597b47594b1938193a95343915091a05195419031b490
private theorem box27759_14_gram9_checked : box27759_14_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27759_14_gram9_run (by decide +kernel)

private def box27759_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram8_right.bind (run row27759Orientation.signs 25 0xa095a0945094a9b3a953ba43a04340b1a451a0515341a4b0b490439043b9a1b8ba98a095b1938193a953a051954150419031))).map Grid.toRows)
private def box27759_14_gram10_run0 : Option (Grid 12) := box27759_14_gram10_run0Rows.map Grid.ofRows
private theorem box27759_14_gram10_run0_eq : (box27759_14_gram8_right.bind (run row27759Orientation.signs 25 0xa095a0945094a9b3a953ba43a04340b1a451a0515341a4b0b490439043b9a1b8ba98a095b1938193a953a051954150419031)) = box27759_14_gram10_run0 := by decide +kernel

private theorem box27759_14_gram10_run : box27759_14_gram8_right.bind (run row27759Orientation.signs 25 0xa095a0945094a9b3a953ba43a04340b1a451a0515341a4b0b490439043b9a1b8ba98a095b1938193a953a051954150419031) = box27759_14_gram10_run0 :=
  box27759_14_gram10_run0_eq

def box27759_14_gram10 : Tree 12 := .close 25 0xa095a0945094a9b3a953ba43a04340b1a451a0515341a4b0b490439043b9a1b8ba98a095b1938193a953a051954150419031
private theorem box27759_14_gram10_checked : box27759_14_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box27759_14_gram10_run (by decide +kernel)

def box27759_14_gram8 : Tree 12 := .split 28 0xb083504340b1b490439043b9b39897b498b340b1b490b39898b3b193b083b39898b3b398a15498b3b398a49598b3a093a953b3988093a983 1 9 (177419831779227) box27759_14_gram9 box27759_14_gram10
private theorem box27759_14_gram8_checked : box27759_14_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box27759_14_gram8_run box27759_14_gram8_left_eq box27759_14_gram8_right_eq box27759_14_gram9_checked box27759_14_gram10_checked

private theorem box27759_14_gram11_run : box27759_14_gram7_right.bind (run row27759Orientation.signs 0 0x0) = box27759_14_gram7_right :=
  run_from_zero row27759Orientation.signs 0 box27759_14_gram7_right

private def box27759_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram7_right 0 0 1 9 (177419831779227) false).map Grid.toRows)
private def box27759_14_gram11_left : Option (Grid 12) := box27759_14_gram11_leftRows.map Grid.ofRows
private theorem box27759_14_gram11_left_eq : splitChild? row27759Orientation.signs box27759_14_gram7_right 0 0 1 9 (177419831779227) false = box27759_14_gram11_left := by decide +kernel

private def box27759_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram7_right 0 0 1 9 (177419831779227) true).map Grid.toRows)
private def box27759_14_gram11_right : Option (Grid 12) := box27759_14_gram11_rightRows.map Grid.ofRows
private theorem box27759_14_gram11_right_eq : splitChild? row27759Orientation.signs box27759_14_gram7_right 0 0 1 9 (177419831779227) true = box27759_14_gram11_right := by decide +kernel

private def box27759_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541))).map Grid.toRows)
private def box27759_14_gram12_run0 : Option (Grid 12) := box27759_14_gram12_run0Rows.map Grid.ofRows
private theorem box27759_14_gram12_run0_eq : (box27759_14_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541)) = box27759_14_gram12_run0 := by decide +kernel

private theorem box27759_14_gram12_run : box27759_14_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541) = box27759_14_gram12_run0 :=
  box27759_14_gram12_run0_eq

private def box27759_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram12_run0 0 0 8 9 (98946982422611) false).map Grid.toRows)
private def box27759_14_gram12_left : Option (Grid 12) := box27759_14_gram12_leftRows.map Grid.ofRows
private theorem box27759_14_gram12_left_eq : splitChild? row27759Orientation.signs box27759_14_gram12_run0 0 0 8 9 (98946982422611) false = box27759_14_gram12_left := by decide +kernel

private def box27759_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram12_run0 0 0 8 9 (98946982422611) true).map Grid.toRows)
private def box27759_14_gram12_right : Option (Grid 12) := box27759_14_gram12_rightRows.map Grid.ofRows
private theorem box27759_14_gram12_right_eq : splitChild? row27759Orientation.signs box27759_14_gram12_run0 0 0 8 9 (98946982422611) true = box27759_14_gram12_right := by decide +kernel

private def box27759_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram12_left.bind (run row27759Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27759_14_gram13_run0 : Option (Grid 12) := box27759_14_gram13_run0Rows.map Grid.ofRows
private theorem box27759_14_gram13_run0_eq : (box27759_14_gram12_left.bind (run row27759Orientation.signs 1 0xa983)) = box27759_14_gram13_run0 := by decide +kernel

private theorem box27759_14_gram13_run : box27759_14_gram12_left.bind (run row27759Orientation.signs 1 0xa983) = box27759_14_gram13_run0 :=
  box27759_14_gram13_run0_eq

private def box27759_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram13_run0 0 0 1 9 (161465036797588) false).map Grid.toRows)
private def box27759_14_gram13_left : Option (Grid 12) := box27759_14_gram13_leftRows.map Grid.ofRows
private theorem box27759_14_gram13_left_eq : splitChild? row27759Orientation.signs box27759_14_gram13_run0 0 0 1 9 (161465036797588) false = box27759_14_gram13_left := by decide +kernel

private def box27759_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram13_run0 0 0 1 9 (161465036797588) true).map Grid.toRows)
private def box27759_14_gram13_right : Option (Grid 12) := box27759_14_gram13_rightRows.map Grid.ofRows
private theorem box27759_14_gram13_right_eq : splitChild? row27759Orientation.signs box27759_14_gram13_run0 0 0 1 9 (161465036797588) true = box27759_14_gram13_right := by decide +kernel

private def box27759_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541))).map Grid.toRows)
private def box27759_14_gram14_run0 : Option (Grid 12) := box27759_14_gram14_run0Rows.map Grid.ofRows
private theorem box27759_14_gram14_run0_eq : (box27759_14_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541)) = box27759_14_gram14_run0 := by decide +kernel

private theorem box27759_14_gram14_run : box27759_14_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541) = box27759_14_gram14_run0 :=
  box27759_14_gram14_run0_eq

def box27759_14_gram14 : Tree 12 := .close 5 0x41a5a495a195a9539541
private theorem box27759_14_gram14_checked : box27759_14_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box27759_14_gram14_run (by decide +kernel)

private def box27759_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram13_right.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541))).map Grid.toRows)
private def box27759_14_gram15_run0 : Option (Grid 12) := box27759_14_gram15_run0Rows.map Grid.ofRows
private theorem box27759_14_gram15_run0_eq : (box27759_14_gram13_right.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541)) = box27759_14_gram15_run0 := by decide +kernel

private theorem box27759_14_gram15_run : box27759_14_gram13_right.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541) = box27759_14_gram15_run0 :=
  box27759_14_gram15_run0_eq

def box27759_14_gram15 : Tree 12 := .close 6 0x41a5a495a195a95353919541
private theorem box27759_14_gram15_checked : box27759_14_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box27759_14_gram15_run (by decide +kernel)

def box27759_14_gram13 : Tree 12 := .split 1 0xa983 1 9 (161465036797588) box27759_14_gram14 box27759_14_gram15
private theorem box27759_14_gram13_checked : box27759_14_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box27759_14_gram13_run box27759_14_gram13_left_eq box27759_14_gram13_right_eq box27759_14_gram14_checked box27759_14_gram15_checked

private def box27759_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram12_right.bind (run row27759Orientation.signs 8 0x953153b9b5a8859353b9b5a8b3988593))).map Grid.toRows)
private def box27759_14_gram16_run0 : Option (Grid 12) := box27759_14_gram16_run0Rows.map Grid.ofRows
private theorem box27759_14_gram16_run0_eq : (box27759_14_gram12_right.bind (run row27759Orientation.signs 8 0x953153b9b5a8859353b9b5a8b3988593)) = box27759_14_gram16_run0 := by decide +kernel

private theorem box27759_14_gram16_run : box27759_14_gram12_right.bind (run row27759Orientation.signs 8 0x953153b9b5a8859353b9b5a8b3988593) = box27759_14_gram16_run0 :=
  box27759_14_gram16_run0_eq

def box27759_14_gram16 : Tree 12 := .close 8 0x953153b9b5a8859353b9b5a8b3988593
private theorem box27759_14_gram16_checked : box27759_14_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box27759_14_gram16_run (by decide +kernel)

def box27759_14_gram12 : Tree 12 := .split 3 0x534143919541 8 9 (98946982422611) box27759_14_gram13 box27759_14_gram16
private theorem box27759_14_gram12_checked : box27759_14_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box27759_14_gram12_run box27759_14_gram12_left_eq box27759_14_gram12_right_eq box27759_14_gram13_checked box27759_14_gram16_checked

private theorem box27759_14_gram17_run : box27759_14_gram11_right.bind (run row27759Orientation.signs 0 0x0) = box27759_14_gram11_right :=
  run_from_zero row27759Orientation.signs 0 box27759_14_gram11_right

private def box27759_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram11_right 0 0 8 9 (98946982422611) false).map Grid.toRows)
private def box27759_14_gram17_left : Option (Grid 12) := box27759_14_gram17_leftRows.map Grid.ofRows
private theorem box27759_14_gram17_left_eq : splitChild? row27759Orientation.signs box27759_14_gram11_right 0 0 8 9 (98946982422611) false = box27759_14_gram17_left := by decide +kernel

private def box27759_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram11_right 0 0 8 9 (98946982422611) true).map Grid.toRows)
private def box27759_14_gram17_right : Option (Grid 12) := box27759_14_gram17_rightRows.map Grid.ofRows
private theorem box27759_14_gram17_right_eq : splitChild? row27759Orientation.signs box27759_14_gram11_right 0 0 8 9 (98946982422611) true = box27759_14_gram17_right := by decide +kernel

private def box27759_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983))).map Grid.toRows)
private def box27759_14_gram18_run0 : Option (Grid 12) := box27759_14_gram18_run0Rows.map Grid.ofRows
private theorem box27759_14_gram18_run0_eq : (box27759_14_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983)) = box27759_14_gram18_run0 := by decide +kernel

private theorem box27759_14_gram18_run : box27759_14_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983) = box27759_14_gram18_run0 :=
  box27759_14_gram18_run0_eq

private def box27759_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram18_run0 0 0 1 9 (193374626760866) false).map Grid.toRows)
private def box27759_14_gram18_left : Option (Grid 12) := box27759_14_gram18_leftRows.map Grid.ofRows
private theorem box27759_14_gram18_left_eq : splitChild? row27759Orientation.signs box27759_14_gram18_run0 0 0 1 9 (193374626760866) false = box27759_14_gram18_left := by decide +kernel

private def box27759_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram18_run0 0 0 1 9 (193374626760866) true).map Grid.toRows)
private def box27759_14_gram18_right : Option (Grid 12) := box27759_14_gram18_rightRows.map Grid.ofRows
private theorem box27759_14_gram18_right_eq : splitChild? row27759Orientation.signs box27759_14_gram18_run0 0 0 1 9 (193374626760866) true = box27759_14_gram18_right := by decide +kernel

private def box27759_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram18_left.bind (run row27759Orientation.signs 16 0x80a4a094a954a45384b18491a451a05153414031a1b8b1938193809343919031))).map Grid.toRows)
private def box27759_14_gram19_run0 : Option (Grid 12) := box27759_14_gram19_run0Rows.map Grid.ofRows
private theorem box27759_14_gram19_run0_eq : (box27759_14_gram18_left.bind (run row27759Orientation.signs 16 0x80a4a094a954a45384b18491a451a05153414031a1b8b1938193809343919031)) = box27759_14_gram19_run0 := by decide +kernel

private theorem box27759_14_gram19_run : box27759_14_gram18_left.bind (run row27759Orientation.signs 16 0x80a4a094a954a45384b18491a451a05153414031a1b8b1938193809343919031) = box27759_14_gram19_run0 :=
  box27759_14_gram19_run0_eq

def box27759_14_gram19 : Tree 12 := .close 16 0x80a4a094a954a45384b18491a451a05153414031a1b8b1938193809343919031
private theorem box27759_14_gram19_checked : box27759_14_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box27759_14_gram19_run (by decide +kernel)

private def box27759_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram18_right.bind (run row27759Orientation.signs 17 0x10a8a094a954a453a451a05153414031a1b84395b193819380934391509195419031))).map Grid.toRows)
private def box27759_14_gram20_run0 : Option (Grid 12) := box27759_14_gram20_run0Rows.map Grid.ofRows
private theorem box27759_14_gram20_run0_eq : (box27759_14_gram18_right.bind (run row27759Orientation.signs 17 0x10a8a094a954a453a451a05153414031a1b84395b193819380934391509195419031)) = box27759_14_gram20_run0 := by decide +kernel

private theorem box27759_14_gram20_run : box27759_14_gram18_right.bind (run row27759Orientation.signs 17 0x10a8a094a954a453a451a05153414031a1b84395b193819380934391509195419031) = box27759_14_gram20_run0 :=
  box27759_14_gram20_run0_eq

def box27759_14_gram20 : Tree 12 := .close 17 0x10a8a094a954a453a451a05153414031a1b84395b193819380934391509195419031
private theorem box27759_14_gram20_checked : box27759_14_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box27759_14_gram20_run (by decide +kernel)

def box27759_14_gram18 : Tree 12 := .split 2 0xb398a983 1 9 (193374626760866) box27759_14_gram19 box27759_14_gram20
private theorem box27759_14_gram18_checked : box27759_14_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box27759_14_gram18_run box27759_14_gram18_left_eq box27759_14_gram18_right_eq box27759_14_gram19_checked box27759_14_gram20_checked

private def box27759_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram17_right.bind (run row27759Orientation.signs 2 0xa9b8b398))).map Grid.toRows)
private def box27759_14_gram21_run0 : Option (Grid 12) := box27759_14_gram21_run0Rows.map Grid.ofRows
private theorem box27759_14_gram21_run0_eq : (box27759_14_gram17_right.bind (run row27759Orientation.signs 2 0xa9b8b398)) = box27759_14_gram21_run0 := by decide +kernel

private theorem box27759_14_gram21_run : box27759_14_gram17_right.bind (run row27759Orientation.signs 2 0xa9b8b398) = box27759_14_gram21_run0 :=
  box27759_14_gram21_run0_eq

private def box27759_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram21_run0 0 0 1 9 (193374626760866) false).map Grid.toRows)
private def box27759_14_gram21_left : Option (Grid 12) := box27759_14_gram21_leftRows.map Grid.ofRows
private theorem box27759_14_gram21_left_eq : splitChild? row27759Orientation.signs box27759_14_gram21_run0 0 0 1 9 (193374626760866) false = box27759_14_gram21_left := by decide +kernel

private def box27759_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram21_run0 0 0 1 9 (193374626760866) true).map Grid.toRows)
private def box27759_14_gram21_right : Option (Grid 12) := box27759_14_gram21_rightRows.map Grid.ofRows
private theorem box27759_14_gram21_right_eq : splitChild? row27759Orientation.signs box27759_14_gram21_run0 0 0 1 9 (193374626760866) true = box27759_14_gram21_right := by decide +kernel

private def box27759_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram21_left.bind (run row27759Orientation.signs 8 0x503153b9b5a885935391509195419031))).map Grid.toRows)
private def box27759_14_gram22_run0 : Option (Grid 12) := box27759_14_gram22_run0Rows.map Grid.ofRows
private theorem box27759_14_gram22_run0_eq : (box27759_14_gram21_left.bind (run row27759Orientation.signs 8 0x503153b9b5a885935391509195419031)) = box27759_14_gram22_run0 := by decide +kernel

private theorem box27759_14_gram22_run : box27759_14_gram21_left.bind (run row27759Orientation.signs 8 0x503153b9b5a885935391509195419031) = box27759_14_gram22_run0 :=
  box27759_14_gram22_run0_eq

def box27759_14_gram22 : Tree 12 := .close 8 0x503153b9b5a885935391509195419031
private theorem box27759_14_gram22_checked : box27759_14_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box27759_14_gram22_run (by decide +kernel)

private def box27759_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram21_right.bind (run row27759Orientation.signs 16 0x10a8a095a094a954a453a451a051a1b8b1938193809350934391509195419031))).map Grid.toRows)
private def box27759_14_gram23_run0 : Option (Grid 12) := box27759_14_gram23_run0Rows.map Grid.ofRows
private theorem box27759_14_gram23_run0_eq : (box27759_14_gram21_right.bind (run row27759Orientation.signs 16 0x10a8a095a094a954a453a451a051a1b8b1938193809350934391509195419031)) = box27759_14_gram23_run0 := by decide +kernel

private theorem box27759_14_gram23_run : box27759_14_gram21_right.bind (run row27759Orientation.signs 16 0x10a8a095a094a954a453a451a051a1b8b1938193809350934391509195419031) = box27759_14_gram23_run0 :=
  box27759_14_gram23_run0_eq

def box27759_14_gram23 : Tree 12 := .close 16 0x10a8a095a094a954a453a451a051a1b8b1938193809350934391509195419031
private theorem box27759_14_gram23_checked : box27759_14_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box27759_14_gram23_run (by decide +kernel)

def box27759_14_gram21 : Tree 12 := .split 2 0xa9b8b398 1 9 (193374626760866) box27759_14_gram22 box27759_14_gram23
private theorem box27759_14_gram21_checked : box27759_14_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box27759_14_gram21_run box27759_14_gram21_left_eq box27759_14_gram21_right_eq box27759_14_gram22_checked box27759_14_gram23_checked

def box27759_14_gram17 : Tree 12 := .split 0 0x0 8 9 (98946982422611) box27759_14_gram18 box27759_14_gram21
private theorem box27759_14_gram17_checked : box27759_14_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box27759_14_gram17_run box27759_14_gram17_left_eq box27759_14_gram17_right_eq box27759_14_gram18_checked box27759_14_gram21_checked

def box27759_14_gram11 : Tree 12 := .split 0 0x0 1 9 (177419831779227) box27759_14_gram12 box27759_14_gram17
private theorem box27759_14_gram11_checked : box27759_14_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box27759_14_gram11_run box27759_14_gram11_left_eq box27759_14_gram11_right_eq box27759_14_gram12_checked box27759_14_gram17_checked

def box27759_14_gram7 : Tree 12 := .split 0 0x0 8 9 (76870494558632) box27759_14_gram8 box27759_14_gram11
private theorem box27759_14_gram7_checked : box27759_14_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_14_gram7_run box27759_14_gram7_left_eq box27759_14_gram7_right_eq box27759_14_gram8_checked box27759_14_gram11_checked

def box27759_14_gram1 : Tree 12 := .split 2 0xb3989183 1 9 (145510241815949) box27759_14_gram2 box27759_14_gram7
private theorem box27759_14_gram1_checked : box27759_14_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_14_gram1_run box27759_14_gram1_left_eq box27759_14_gram1_right_eq box27759_14_gram2_checked box27759_14_gram7_checked

private def box27759_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram0_right.bind (run row27759Orientation.signs 1 0x97b8))).map Grid.toRows)
private def box27759_14_gram24_run0 : Option (Grid 12) := box27759_14_gram24_run0Rows.map Grid.ofRows
private theorem box27759_14_gram24_run0_eq : (box27759_14_gram0_right.bind (run row27759Orientation.signs 1 0x97b8)) = box27759_14_gram24_run0 := by decide +kernel

private theorem box27759_14_gram24_run : box27759_14_gram0_right.bind (run row27759Orientation.signs 1 0x97b8) = box27759_14_gram24_run0 :=
  box27759_14_gram24_run0_eq

private def box27759_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram24_run0 0 0 1 9 (148285807372848) false).map Grid.toRows)
private def box27759_14_gram24_left : Option (Grid 12) := box27759_14_gram24_leftRows.map Grid.ofRows
private theorem box27759_14_gram24_left_eq : splitChild? row27759Orientation.signs box27759_14_gram24_run0 0 0 1 9 (148285807372848) false = box27759_14_gram24_left := by decide +kernel

private def box27759_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram24_run0 0 0 1 9 (148285807372848) true).map Grid.toRows)
private def box27759_14_gram24_right : Option (Grid 12) := box27759_14_gram24_rightRows.map Grid.ofRows
private theorem box27759_14_gram24_right_eq : splitChild? row27759Orientation.signs box27759_14_gram24_run0 0 0 1 9 (148285807372848) true = box27759_14_gram24_right := by decide +kernel

private def box27759_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram24_left.bind (run row27759Orientation.signs 24 0xb481b193b39881934391984195415341b384918484938193439191848493ba8243914371827198417194918484934391))).map Grid.toRows)
private def box27759_14_gram25_run0 : Option (Grid 12) := box27759_14_gram25_run0Rows.map Grid.ofRows
private theorem box27759_14_gram25_run0_eq : (box27759_14_gram24_left.bind (run row27759Orientation.signs 24 0xb481b193b39881934391984195415341b384918484938193439191848493ba8243914371827198417194918484934391)) = box27759_14_gram25_run0 := by decide +kernel

private theorem box27759_14_gram25_run : box27759_14_gram24_left.bind (run row27759Orientation.signs 24 0xb481b193b39881934391984195415341b384918484938193439191848493ba8243914371827198417194918484934391) = box27759_14_gram25_run0 :=
  box27759_14_gram25_run0_eq

private def box27759_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram25_run0 0 0 8 9 (149000188156297) false).map Grid.toRows)
private def box27759_14_gram25_left : Option (Grid 12) := box27759_14_gram25_leftRows.map Grid.ofRows
private theorem box27759_14_gram25_left_eq : splitChild? row27759Orientation.signs box27759_14_gram25_run0 0 0 8 9 (149000188156297) false = box27759_14_gram25_left := by decide +kernel

private def box27759_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram25_run0 0 0 8 9 (149000188156297) true).map Grid.toRows)
private def box27759_14_gram25_right : Option (Grid 12) := box27759_14_gram25_rightRows.map Grid.ofRows
private theorem box27759_14_gram25_right_eq : splitChild? row27759Orientation.signs box27759_14_gram25_run0 0 0 8 9 (149000188156297) true = box27759_14_gram25_right := by decide +kernel

private def box27759_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram25_left.bind (run row27759Orientation.signs 28 0x41a5a194a954a453a15391534351954153b9a9b8b5a8a4859184b59385938493ba82439182719541534143b8b5a8b3989184859384938193))).map Grid.toRows)
private def box27759_14_gram26_run0 : Option (Grid 12) := box27759_14_gram26_run0Rows.map Grid.ofRows
private theorem box27759_14_gram26_run0_eq : (box27759_14_gram25_left.bind (run row27759Orientation.signs 28 0x41a5a194a954a453a15391534351954153b9a9b8b5a8a4859184b59385938493ba82439182719541534143b8b5a8b3989184859384938193)) = box27759_14_gram26_run0 := by decide +kernel

private theorem box27759_14_gram26_run : box27759_14_gram25_left.bind (run row27759Orientation.signs 28 0x41a5a194a954a453a15391534351954153b9a9b8b5a8a4859184b59385938493ba82439182719541534143b8b5a8b3989184859384938193) = box27759_14_gram26_run0 :=
  box27759_14_gram26_run0_eq

def box27759_14_gram26 : Tree 12 := .close 28 0x41a5a194a954a453a15391534351954153b9a9b8b5a8a4859184b59385938493ba82439182719541534143b8b5a8b3989184859384938193
private theorem box27759_14_gram26_checked : box27759_14_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box27759_14_gram26_run (by decide +kernel)

private def box27759_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram25_right.bind (run row27759Orientation.signs 14 0xa493a953a453439195415341a9b843b8b398a485918485938493a983))).map Grid.toRows)
private def box27759_14_gram27_run0 : Option (Grid 12) := box27759_14_gram27_run0Rows.map Grid.ofRows
private theorem box27759_14_gram27_run0_eq : (box27759_14_gram25_right.bind (run row27759Orientation.signs 14 0xa493a953a453439195415341a9b843b8b398a485918485938493a983)) = box27759_14_gram27_run0 := by decide +kernel

private theorem box27759_14_gram27_run : box27759_14_gram25_right.bind (run row27759Orientation.signs 14 0xa493a953a453439195415341a9b843b8b398a485918485938493a983) = box27759_14_gram27_run0 :=
  box27759_14_gram27_run0_eq

def box27759_14_gram27 : Tree 12 := .close 14 0xa493a953a453439195415341a9b843b8b398a485918485938493a983
private theorem box27759_14_gram27_checked : box27759_14_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27759_14_gram27_run (by decide +kernel)

def box27759_14_gram25 : Tree 12 := .split 24 0xb481b193b39881934391984195415341b384918484938193439191848493ba8243914371827198417194918484934391 8 9 (149000188156297) box27759_14_gram26 box27759_14_gram27
private theorem box27759_14_gram25_checked : box27759_14_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27759_14_gram25_run box27759_14_gram25_left_eq box27759_14_gram25_right_eq box27759_14_gram26_checked box27759_14_gram27_checked

private theorem box27759_14_gram28_run : box27759_14_gram24_right.bind (run row27759Orientation.signs 0 0x0) = box27759_14_gram24_right :=
  run_from_zero row27759Orientation.signs 0 box27759_14_gram24_right

private def box27759_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram24_right 0 0 8 9 (165176446014548) false).map Grid.toRows)
private def box27759_14_gram28_left : Option (Grid 12) := box27759_14_gram28_leftRows.map Grid.ofRows
private theorem box27759_14_gram28_left_eq : splitChild? row27759Orientation.signs box27759_14_gram24_right 0 0 8 9 (165176446014548) false = box27759_14_gram28_left := by decide +kernel

private def box27759_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram24_right 0 0 8 9 (165176446014548) true).map Grid.toRows)
private def box27759_14_gram28_right : Option (Grid 12) := box27759_14_gram28_rightRows.map Grid.ofRows
private theorem box27759_14_gram28_right_eq : splitChild? row27759Orientation.signs box27759_14_gram24_right 0 0 8 9 (165176446014548) true = box27759_14_gram28_right := by decide +kernel

private def box27759_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram28_left.bind (run row27759Orientation.signs 7 0xb58380318490a9b8b39885938193))).map Grid.toRows)
private def box27759_14_gram29_run0 : Option (Grid 12) := box27759_14_gram29_run0Rows.map Grid.ofRows
private theorem box27759_14_gram29_run0_eq : (box27759_14_gram28_left.bind (run row27759Orientation.signs 7 0xb58380318490a9b8b39885938193)) = box27759_14_gram29_run0 := by decide +kernel

private theorem box27759_14_gram29_run : box27759_14_gram28_left.bind (run row27759Orientation.signs 7 0xb58380318490a9b8b39885938193) = box27759_14_gram29_run0 :=
  box27759_14_gram29_run0_eq

private def box27759_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram29_run0 0 0 1 9 (178807614557677) false).map Grid.toRows)
private def box27759_14_gram29_left : Option (Grid 12) := box27759_14_gram29_leftRows.map Grid.ofRows
private theorem box27759_14_gram29_left_eq : splitChild? row27759Orientation.signs box27759_14_gram29_run0 0 0 1 9 (178807614557677) false = box27759_14_gram29_left := by decide +kernel

private def box27759_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram29_run0 0 0 1 9 (178807614557677) true).map Grid.toRows)
private def box27759_14_gram29_right : Option (Grid 12) := box27759_14_gram29_rightRows.map Grid.ofRows
private theorem box27759_14_gram29_right_eq : splitChild? row27759Orientation.signs box27759_14_gram29_run0 0 0 1 9 (178807614557677) true = box27759_14_gram29_right := by decide +kernel

private def box27759_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram29_left.bind (run row27759Orientation.signs 14 0xa395a953a941a193a941a954a154a4535341a4858593849343919541))).map Grid.toRows)
private def box27759_14_gram30_run0 : Option (Grid 12) := box27759_14_gram30_run0Rows.map Grid.ofRows
private theorem box27759_14_gram30_run0_eq : (box27759_14_gram29_left.bind (run row27759Orientation.signs 14 0xa395a953a941a193a941a954a154a4535341a4858593849343919541)) = box27759_14_gram30_run0 := by decide +kernel

private theorem box27759_14_gram30_run : box27759_14_gram29_left.bind (run row27759Orientation.signs 14 0xa395a953a941a193a941a954a154a4535341a4858593849343919541) = box27759_14_gram30_run0 :=
  box27759_14_gram30_run0_eq

def box27759_14_gram30 : Tree 12 := .close 14 0xa395a953a941a193a941a954a154a4535341a4858593849343919541
private theorem box27759_14_gram30_checked : box27759_14_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box27759_14_gram30_run (by decide +kernel)

private def box27759_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram29_right.bind (run row27759Orientation.signs 17 0xa043a051a193a941a984a154a453504384904395a485b5938593b193809343919541))).map Grid.toRows)
private def box27759_14_gram31_run0 : Option (Grid 12) := box27759_14_gram31_run0Rows.map Grid.ofRows
private theorem box27759_14_gram31_run0_eq : (box27759_14_gram29_right.bind (run row27759Orientation.signs 17 0xa043a051a193a941a984a154a453504384904395a485b5938593b193809343919541)) = box27759_14_gram31_run0 := by decide +kernel

private theorem box27759_14_gram31_run : box27759_14_gram29_right.bind (run row27759Orientation.signs 17 0xa043a051a193a941a984a154a453504384904395a485b5938593b193809343919541) = box27759_14_gram31_run0 :=
  box27759_14_gram31_run0_eq

private def box27759_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram31_run0 0 0 8 9 (143099958150569) false).map Grid.toRows)
private def box27759_14_gram31_left : Option (Grid 12) := box27759_14_gram31_leftRows.map Grid.ofRows
private theorem box27759_14_gram31_left_eq : splitChild? row27759Orientation.signs box27759_14_gram31_run0 0 0 8 9 (143099958150569) false = box27759_14_gram31_left := by decide +kernel

private def box27759_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_14_gram31_run0 0 0 8 9 (143099958150569) true).map Grid.toRows)
private def box27759_14_gram31_right : Option (Grid 12) := box27759_14_gram31_rightRows.map Grid.ofRows
private theorem box27759_14_gram31_right_eq : splitChild? row27759Orientation.signs box27759_14_gram31_run0 0 0 8 9 (143099958150569) true = box27759_14_gram31_right := by decide +kernel

private def box27759_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram31_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba93a940b398a0988093))).map Grid.toRows)
private def box27759_14_gram32_run0 : Option (Grid 12) := box27759_14_gram32_run0Rows.map Grid.ofRows
private theorem box27759_14_gram32_run0_eq : (box27759_14_gram31_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba93a940b398a0988093)) = box27759_14_gram32_run0 := by decide +kernel

private theorem box27759_14_gram32_run : box27759_14_gram31_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba93a940b398a0988093) = box27759_14_gram32_run0 :=
  box27759_14_gram32_run0_eq

def box27759_14_gram32 : Tree 12 := .close 7 0x53b9b5a8ba93a940b398a0988093
private theorem box27759_14_gram32_checked : box27759_14_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box27759_14_gram32_run (by decide +kernel)

private def box27759_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram31_right.bind (run row27759Orientation.signs 11 0x53b9b5a8ba53ba43b48153b9b5a8b398b19885938193))).map Grid.toRows)
private def box27759_14_gram33_run0 : Option (Grid 12) := box27759_14_gram33_run0Rows.map Grid.ofRows
private theorem box27759_14_gram33_run0_eq : (box27759_14_gram31_right.bind (run row27759Orientation.signs 11 0x53b9b5a8ba53ba43b48153b9b5a8b398b19885938193)) = box27759_14_gram33_run0 := by decide +kernel

private theorem box27759_14_gram33_run : box27759_14_gram31_right.bind (run row27759Orientation.signs 11 0x53b9b5a8ba53ba43b48153b9b5a8b398b19885938193) = box27759_14_gram33_run0 :=
  box27759_14_gram33_run0_eq

def box27759_14_gram33 : Tree 12 := .close 11 0x53b9b5a8ba53ba43b48153b9b5a8b398b19885938193
private theorem box27759_14_gram33_checked : box27759_14_gram33.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box27759_14_gram33_run (by decide +kernel)

def box27759_14_gram31 : Tree 12 := .split 17 0xa043a051a193a941a984a154a453504384904395a485b5938593b193809343919541 8 9 (143099958150569) box27759_14_gram32 box27759_14_gram33
private theorem box27759_14_gram31_checked : box27759_14_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box27759_14_gram31_run box27759_14_gram31_left_eq box27759_14_gram31_right_eq box27759_14_gram32_checked box27759_14_gram33_checked

def box27759_14_gram29 : Tree 12 := .split 7 0xb58380318490a9b8b39885938193 1 9 (178807614557677) box27759_14_gram30 box27759_14_gram31
private theorem box27759_14_gram29_checked : box27759_14_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box27759_14_gram29_run box27759_14_gram29_left_eq box27759_14_gram29_right_eq box27759_14_gram30_checked box27759_14_gram31_checked

private def box27759_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_14_gram28_right.bind (run row27759Orientation.signs 1 0x9087))).map Grid.toRows)
private def box27759_14_gram34_run0 : Option (Grid 12) := box27759_14_gram34_run0Rows.map Grid.ofRows
private theorem box27759_14_gram34_run0_eq : (box27759_14_gram28_right.bind (run row27759Orientation.signs 1 0x9087)) = box27759_14_gram34_run0 := by decide +kernel

private theorem box27759_14_gram34_run : box27759_14_gram28_right.bind (run row27759Orientation.signs 1 0x9087) = box27759_14_gram34_run0 :=
  box27759_14_gram34_run0_eq

def box27759_14_gram34 : Tree 12 := .close 1 0x9087
private theorem box27759_14_gram34_checked : box27759_14_gram34.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27759_14_gram34_run (by decide +kernel)

def box27759_14_gram28 : Tree 12 := .split 0 0x0 8 9 (165176446014548) box27759_14_gram29 box27759_14_gram34
private theorem box27759_14_gram28_checked : box27759_14_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27759_14_gram28_run box27759_14_gram28_left_eq box27759_14_gram28_right_eq box27759_14_gram29_checked box27759_14_gram34_checked

def box27759_14_gram24 : Tree 12 := .split 1 0x97b8 1 9 (148285807372848) box27759_14_gram25 box27759_14_gram28
private theorem box27759_14_gram24_checked : box27759_14_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_14_gram24_run box27759_14_gram24_left_eq box27759_14_gram24_right_eq box27759_14_gram25_checked box27759_14_gram28_checked

def box27759_14_gram0 : Tree 12 := .split 3 0xba828271a051 8 9 (121023470286590) box27759_14_gram1 box27759_14_gram24
private theorem box27759_14_gram0_checked : box27759_14_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_14_start = true :=
  Tree.checkToFrom_split_eq box27759_14_gram0_run box27759_14_gram0_left_eq box27759_14_gram0_right_eq box27759_14_gram1_checked box27759_14_gram24_checked

def box27759_14 : CoherenceTree 12 := .box box27759_14_gram0

theorem box27759_14_checked : box27759_14.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27759_14_gram0)
    box27759_14_start_eq box27759_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
