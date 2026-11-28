module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27759_13_start : Option (Grid 12) := box27759_13_startRows.map Grid.ofRows
private theorem box27759_13_start_eq : (some (angleStart row27759Pattern row27759Cuts (208590549928640, 208959985835573))) = box27759_13_start := by decide +kernel

private def box27759_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_start.bind (run row27759Orientation.signs 9 0x321021303210b384ba828271a05121303210))).map Grid.toRows)
private def box27759_13_gram0_run0 : Option (Grid 12) := box27759_13_gram0_run0Rows.map Grid.ofRows
private theorem box27759_13_gram0_run0_eq : (box27759_13_start.bind (run row27759Orientation.signs 9 0x321021303210b384ba828271a05121303210)) = box27759_13_gram0_run0 := by decide +kernel

private theorem box27759_13_gram0_run : box27759_13_start.bind (run row27759Orientation.signs 9 0x321021303210b384ba828271a05121303210) = box27759_13_gram0_run0 :=
  box27759_13_gram0_run0_eq

private def box27759_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram0_run0 0 0 8 9 (120321873988820) false).map Grid.toRows)
private def box27759_13_gram0_left : Option (Grid 12) := box27759_13_gram0_leftRows.map Grid.ofRows
private theorem box27759_13_gram0_left_eq : splitChild? row27759Orientation.signs box27759_13_gram0_run0 0 0 8 9 (120321873988820) false = box27759_13_gram0_left := by decide +kernel

private def box27759_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram0_run0 0 0 8 9 (120321873988820) true).map Grid.toRows)
private def box27759_13_gram0_right : Option (Grid 12) := box27759_13_gram0_rightRows.map Grid.ofRows
private theorem box27759_13_gram0_right_eq : splitChild? row27759Orientation.signs box27759_13_gram0_run0 0 0 8 9 (120321873988820) true = box27759_13_gram0_right := by decide +kernel

private def box27759_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183))).map Grid.toRows)
private def box27759_13_gram1_run0 : Option (Grid 12) := box27759_13_gram1_run0Rows.map Grid.ofRows
private theorem box27759_13_gram1_run0_eq : (box27759_13_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183)) = box27759_13_gram1_run0 := by decide +kernel

private theorem box27759_13_gram1_run : box27759_13_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183) = box27759_13_gram1_run0 :=
  box27759_13_gram1_run0_eq

private def box27759_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram1_run0 0 0 1 9 (144947584631872) false).map Grid.toRows)
private def box27759_13_gram1_left : Option (Grid 12) := box27759_13_gram1_leftRows.map Grid.ofRows
private theorem box27759_13_gram1_left_eq : splitChild? row27759Orientation.signs box27759_13_gram1_run0 0 0 1 9 (144947584631872) false = box27759_13_gram1_left := by decide +kernel

private def box27759_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram1_run0 0 0 1 9 (144947584631872) true).map Grid.toRows)
private def box27759_13_gram1_right : Option (Grid 12) := box27759_13_gram1_rightRows.map Grid.ofRows
private theorem box27759_13_gram1_right_eq : splitChild? row27759Orientation.signs box27759_13_gram1_run0 0 0 1 9 (144947584631872) true = box27759_13_gram1_right := by decide +kernel

private def box27759_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram1_left.bind (run row27759Orientation.signs 8 0x80318091b581b493b193819343915091))).map Grid.toRows)
private def box27759_13_gram2_run0 : Option (Grid 12) := box27759_13_gram2_run0Rows.map Grid.ofRows
private theorem box27759_13_gram2_run0_eq : (box27759_13_gram1_left.bind (run row27759Orientation.signs 8 0x80318091b581b493b193819343915091)) = box27759_13_gram2_run0 := by decide +kernel

private theorem box27759_13_gram2_run : box27759_13_gram1_left.bind (run row27759Orientation.signs 8 0x80318091b581b493b193819343915091) = box27759_13_gram2_run0 :=
  box27759_13_gram2_run0_eq

private def box27759_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram2_run0 0 0 8 9 (76976828766350) false).map Grid.toRows)
private def box27759_13_gram2_left : Option (Grid 12) := box27759_13_gram2_leftRows.map Grid.ofRows
private theorem box27759_13_gram2_left_eq : splitChild? row27759Orientation.signs box27759_13_gram2_run0 0 0 8 9 (76976828766350) false = box27759_13_gram2_left := by decide +kernel

private def box27759_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram2_run0 0 0 8 9 (76976828766350) true).map Grid.toRows)
private def box27759_13_gram2_right : Option (Grid 12) := box27759_13_gram2_rightRows.map Grid.ofRows
private theorem box27759_13_gram2_right_eq : splitChild? row27759Orientation.signs box27759_13_gram2_run0 0 0 8 9 (76976828766350) true = box27759_13_gram2_right := by decide +kernel

private def box27759_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram2_left.bind (run row27759Orientation.signs 9 0x41a5a495a195a9539541534143b9a9839183))).map Grid.toRows)
private def box27759_13_gram3_run0 : Option (Grid 12) := box27759_13_gram3_run0Rows.map Grid.ofRows
private theorem box27759_13_gram3_run0_eq : (box27759_13_gram2_left.bind (run row27759Orientation.signs 9 0x41a5a495a195a9539541534143b9a9839183)) = box27759_13_gram3_run0 := by decide +kernel

private theorem box27759_13_gram3_run : box27759_13_gram2_left.bind (run row27759Orientation.signs 9 0x41a5a495a195a9539541534143b9a9839183) = box27759_13_gram3_run0 :=
  box27759_13_gram3_run0_eq

def box27759_13_gram3 : Tree 12 := .close 9 0x41a5a495a195a9539541534143b9a9839183
private theorem box27759_13_gram3_checked : box27759_13_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_13_gram3_run (by decide +kernel)

private def box27759_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram2_right.bind (run row27759Orientation.signs 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398))).map Grid.toRows)
private def box27759_13_gram4_run0 : Option (Grid 12) := box27759_13_gram4_run0Rows.map Grid.ofRows
private theorem box27759_13_gram4_run0_eq : (box27759_13_gram2_right.bind (run row27759Orientation.signs 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398)) = box27759_13_gram4_run0 := by decide +kernel

private theorem box27759_13_gram4_run : box27759_13_gram2_right.bind (run row27759Orientation.signs 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398) = box27759_13_gram4_run0 :=
  box27759_13_gram4_run0_eq

private def box27759_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram4_run0 0 0 1 9 (112941384030022) false).map Grid.toRows)
private def box27759_13_gram4_left : Option (Grid 12) := box27759_13_gram4_leftRows.map Grid.ofRows
private theorem box27759_13_gram4_left_eq : splitChild? row27759Orientation.signs box27759_13_gram4_run0 0 0 1 9 (112941384030022) false = box27759_13_gram4_left := by decide +kernel

private def box27759_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram4_run0 0 0 1 9 (112941384030022) true).map Grid.toRows)
private def box27759_13_gram4_right : Option (Grid 12) := box27759_13_gram4_rightRows.map Grid.ofRows
private theorem box27759_13_gram4_right_eq : splitChild? row27759Orientation.signs box27759_13_gram4_run0 0 0 1 9 (112941384030022) true = box27759_13_gram4_right := by decide +kernel

private def box27759_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram4_left.bind (run row27759Orientation.signs 21 0xa953a97197415341a730a320a195a0957194a7547354a1547054a483a083a95390537591439150919541))).map Grid.toRows)
private def box27759_13_gram5_run0 : Option (Grid 12) := box27759_13_gram5_run0Rows.map Grid.ofRows
private theorem box27759_13_gram5_run0_eq : (box27759_13_gram4_left.bind (run row27759Orientation.signs 21 0xa953a97197415341a730a320a195a0957194a7547354a1547054a483a083a95390537591439150919541)) = box27759_13_gram5_run0 := by decide +kernel

private theorem box27759_13_gram5_run : box27759_13_gram4_left.bind (run row27759Orientation.signs 21 0xa953a97197415341a730a320a195a0957194a7547354a1547054a483a083a95390537591439150919541) = box27759_13_gram5_run0 :=
  box27759_13_gram5_run0_eq

def box27759_13_gram5 : Tree 12 := .close 21 0xa953a97197415341a730a320a195a0957194a7547354a1547054a483a083a95390537591439150919541
private theorem box27759_13_gram5_checked : box27759_13_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_13_gram5_run (by decide +kernel)

private def box27759_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram4_right.bind (run row27759Orientation.signs 14 0x41a5a495a195a953534143b9b395b490b5a8b5938593439195419031))).map Grid.toRows)
private def box27759_13_gram6_run0 : Option (Grid 12) := box27759_13_gram6_run0Rows.map Grid.ofRows
private theorem box27759_13_gram6_run0_eq : (box27759_13_gram4_right.bind (run row27759Orientation.signs 14 0x41a5a495a195a953534143b9b395b490b5a8b5938593439195419031)) = box27759_13_gram6_run0 := by decide +kernel

private theorem box27759_13_gram6_run : box27759_13_gram4_right.bind (run row27759Orientation.signs 14 0x41a5a495a195a953534143b9b395b490b5a8b5938593439195419031) = box27759_13_gram6_run0 :=
  box27759_13_gram6_run0_eq

def box27759_13_gram6 : Tree 12 := .close 14 0x41a5a495a195a953534143b9b395b490b5a8b5938593439195419031
private theorem box27759_13_gram6_checked : box27759_13_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27759_13_gram6_run (by decide +kernel)

def box27759_13_gram4 : Tree 12 := .split 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398 1 9 (112941384030022) box27759_13_gram5 box27759_13_gram6
private theorem box27759_13_gram4_checked : box27759_13_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_13_gram4_run box27759_13_gram4_left_eq box27759_13_gram4_right_eq box27759_13_gram5_checked box27759_13_gram6_checked

def box27759_13_gram2 : Tree 12 := .split 8 0x80318091b581b493b193819343915091 8 9 (76976828766350) box27759_13_gram3 box27759_13_gram4
private theorem box27759_13_gram2_checked : box27759_13_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_13_gram2_run box27759_13_gram2_left_eq box27759_13_gram2_right_eq box27759_13_gram3_checked box27759_13_gram4_checked

private def box27759_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram1_right.bind (run row27759Orientation.signs 1 0xb193))).map Grid.toRows)
private def box27759_13_gram7_run0 : Option (Grid 12) := box27759_13_gram7_run0Rows.map Grid.ofRows
private theorem box27759_13_gram7_run0_eq : (box27759_13_gram1_right.bind (run row27759Orientation.signs 1 0xb193)) = box27759_13_gram7_run0 := by decide +kernel

private theorem box27759_13_gram7_run : box27759_13_gram1_right.bind (run row27759Orientation.signs 1 0xb193) = box27759_13_gram7_run0 :=
  box27759_13_gram7_run0_eq

private def box27759_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram7_run0 0 0 8 9 (76002818065444) false).map Grid.toRows)
private def box27759_13_gram7_left : Option (Grid 12) := box27759_13_gram7_leftRows.map Grid.ofRows
private theorem box27759_13_gram7_left_eq : splitChild? row27759Orientation.signs box27759_13_gram7_run0 0 0 8 9 (76002818065444) false = box27759_13_gram7_left := by decide +kernel

private def box27759_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram7_run0 0 0 8 9 (76002818065444) true).map Grid.toRows)
private def box27759_13_gram7_right : Option (Grid 12) := box27759_13_gram7_rightRows.map Grid.ofRows
private theorem box27759_13_gram7_right_eq : splitChild? row27759Orientation.signs box27759_13_gram7_run0 0 0 8 9 (76002818065444) true = box27759_13_gram7_right := by decide +kernel

private def box27759_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram7_left.bind (run row27759Orientation.signs 30 0xb39840b1b49043b998b3b193b083504340b1b49043b9b39898b3b19340b1b490b39898b3b193b083b39898b3b398a49598b3a083a953b3988093a983))).map Grid.toRows)
private def box27759_13_gram8_run0 : Option (Grid 12) := box27759_13_gram8_run0Rows.map Grid.ofRows
private theorem box27759_13_gram8_run0_eq : (box27759_13_gram7_left.bind (run row27759Orientation.signs 30 0xb39840b1b49043b998b3b193b083504340b1b49043b9b39898b3b19340b1b490b39898b3b193b083b39898b3b398a49598b3a083a953b3988093a983)) = box27759_13_gram8_run0 := by decide +kernel

private theorem box27759_13_gram8_run : box27759_13_gram7_left.bind (run row27759Orientation.signs 30 0xb39840b1b49043b998b3b193b083504340b1b49043b9b39898b3b19340b1b490b39898b3b193b083b39898b3b398a49598b3a083a953b3988093a983) = box27759_13_gram8_run0 :=
  box27759_13_gram8_run0_eq

private def box27759_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram8_run0 0 0 1 9 (176953785233722) false).map Grid.toRows)
private def box27759_13_gram8_left : Option (Grid 12) := box27759_13_gram8_leftRows.map Grid.ofRows
private theorem box27759_13_gram8_left_eq : splitChild? row27759Orientation.signs box27759_13_gram8_run0 0 0 1 9 (176953785233722) false = box27759_13_gram8_left := by decide +kernel

private def box27759_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram8_run0 0 0 1 9 (176953785233722) true).map Grid.toRows)
private def box27759_13_gram8_right : Option (Grid 12) := box27759_13_gram8_rightRows.map Grid.ofRows
private theorem box27759_13_gram8_right_eq : splitChild? row27759Orientation.signs box27759_13_gram8_run0 0 0 1 9 (176953785233722) true = box27759_13_gram8_right := by decide +kernel

private def box27759_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram8_left.bind (run row27759Orientation.signs 16 0xa48585a48593a45384b15341a49084b9a095b193a95343915091a05195419031))).map Grid.toRows)
private def box27759_13_gram9_run0 : Option (Grid 12) := box27759_13_gram9_run0Rows.map Grid.ofRows
private theorem box27759_13_gram9_run0_eq : (box27759_13_gram8_left.bind (run row27759Orientation.signs 16 0xa48585a48593a45384b15341a49084b9a095b193a95343915091a05195419031)) = box27759_13_gram9_run0 := by decide +kernel

private theorem box27759_13_gram9_run : box27759_13_gram8_left.bind (run row27759Orientation.signs 16 0xa48585a48593a45384b15341a49084b9a095b193a95343915091a05195419031) = box27759_13_gram9_run0 :=
  box27759_13_gram9_run0_eq

def box27759_13_gram9 : Tree 12 := .close 16 0xa48585a48593a45384b15341a49084b9a095b193a95343915091a05195419031
private theorem box27759_13_gram9_checked : box27759_13_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27759_13_gram9_run (by decide +kernel)

private def box27759_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram8_right.bind (run row27759Orientation.signs 29 0xa094a953a04340b1a451a0515341a4b0b490439043b9a1b8ba98b398a095a15498b3b1938193b093a953504340b1a051954150419031b4904390))).map Grid.toRows)
private def box27759_13_gram10_run0 : Option (Grid 12) := box27759_13_gram10_run0Rows.map Grid.ofRows
private theorem box27759_13_gram10_run0_eq : (box27759_13_gram8_right.bind (run row27759Orientation.signs 29 0xa094a953a04340b1a451a0515341a4b0b490439043b9a1b8ba98b398a095a15498b3b1938193b093a953504340b1a051954150419031b4904390)) = box27759_13_gram10_run0 := by decide +kernel

private theorem box27759_13_gram10_run : box27759_13_gram8_right.bind (run row27759Orientation.signs 29 0xa094a953a04340b1a451a0515341a4b0b490439043b9a1b8ba98b398a095a15498b3b1938193b093a953504340b1a051954150419031b4904390) = box27759_13_gram10_run0 :=
  box27759_13_gram10_run0_eq

def box27759_13_gram10 : Tree 12 := .close 29 0xa094a953a04340b1a451a0515341a4b0b490439043b9a1b8ba98b398a095a15498b3b1938193b093a953504340b1a051954150419031b4904390
private theorem box27759_13_gram10_checked : box27759_13_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27759_13_gram10_run (by decide +kernel)

def box27759_13_gram8 : Tree 12 := .split 30 0xb39840b1b49043b998b3b193b083504340b1b49043b9b39898b3b19340b1b490b39898b3b193b083b39898b3b398a49598b3a083a953b3988093a983 1 9 (176953785233722) box27759_13_gram9 box27759_13_gram10
private theorem box27759_13_gram8_checked : box27759_13_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27759_13_gram8_run box27759_13_gram8_left_eq box27759_13_gram8_right_eq box27759_13_gram9_checked box27759_13_gram10_checked

private def box27759_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593))).map Grid.toRows)
private def box27759_13_gram11_run0 : Option (Grid 12) := box27759_13_gram11_run0Rows.map Grid.ofRows
private theorem box27759_13_gram11_run0_eq : (box27759_13_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593)) = box27759_13_gram11_run0 := by decide +kernel

private theorem box27759_13_gram11_run : box27759_13_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593) = box27759_13_gram11_run0 :=
  box27759_13_gram11_run0_eq

private def box27759_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram11_run0 0 0 1 9 (176953785233722) false).map Grid.toRows)
private def box27759_13_gram11_left : Option (Grid 12) := box27759_13_gram11_leftRows.map Grid.ofRows
private theorem box27759_13_gram11_left_eq : splitChild? row27759Orientation.signs box27759_13_gram11_run0 0 0 1 9 (176953785233722) false = box27759_13_gram11_left := by decide +kernel

private def box27759_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram11_run0 0 0 1 9 (176953785233722) true).map Grid.toRows)
private def box27759_13_gram11_right : Option (Grid 12) := box27759_13_gram11_rightRows.map Grid.ofRows
private theorem box27759_13_gram11_right_eq : splitChild? row27759Orientation.signs box27759_13_gram11_run0 0 0 1 9 (176953785233722) true = box27759_13_gram11_right := by decide +kernel

private def box27759_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541))).map Grid.toRows)
private def box27759_13_gram12_run0 : Option (Grid 12) := box27759_13_gram12_run0Rows.map Grid.ofRows
private theorem box27759_13_gram12_run0_eq : (box27759_13_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541)) = box27759_13_gram12_run0 := by decide +kernel

private theorem box27759_13_gram12_run : box27759_13_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541) = box27759_13_gram12_run0 :=
  box27759_13_gram12_run0_eq

private def box27759_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram12_run0 0 0 8 9 (98162346027132) false).map Grid.toRows)
private def box27759_13_gram12_left : Option (Grid 12) := box27759_13_gram12_leftRows.map Grid.ofRows
private theorem box27759_13_gram12_left_eq : splitChild? row27759Orientation.signs box27759_13_gram12_run0 0 0 8 9 (98162346027132) false = box27759_13_gram12_left := by decide +kernel

private def box27759_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram12_run0 0 0 8 9 (98162346027132) true).map Grid.toRows)
private def box27759_13_gram12_right : Option (Grid 12) := box27759_13_gram12_rightRows.map Grid.ofRows
private theorem box27759_13_gram12_right_eq : splitChild? row27759Orientation.signs box27759_13_gram12_run0 0 0 8 9 (98162346027132) true = box27759_13_gram12_right := by decide +kernel

private def box27759_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram12_left.bind (run row27759Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27759_13_gram13_run0 : Option (Grid 12) := box27759_13_gram13_run0Rows.map Grid.ofRows
private theorem box27759_13_gram13_run0_eq : (box27759_13_gram12_left.bind (run row27759Orientation.signs 1 0xa983)) = box27759_13_gram13_run0 := by decide +kernel

private theorem box27759_13_gram13_run : box27759_13_gram12_left.bind (run row27759Orientation.signs 1 0xa983) = box27759_13_gram13_run0 :=
  box27759_13_gram13_run0_eq

private def box27759_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram13_run0 0 0 1 9 (160950684932797) false).map Grid.toRows)
private def box27759_13_gram13_left : Option (Grid 12) := box27759_13_gram13_leftRows.map Grid.ofRows
private theorem box27759_13_gram13_left_eq : splitChild? row27759Orientation.signs box27759_13_gram13_run0 0 0 1 9 (160950684932797) false = box27759_13_gram13_left := by decide +kernel

private def box27759_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram13_run0 0 0 1 9 (160950684932797) true).map Grid.toRows)
private def box27759_13_gram13_right : Option (Grid 12) := box27759_13_gram13_rightRows.map Grid.ofRows
private theorem box27759_13_gram13_right_eq : splitChild? row27759Orientation.signs box27759_13_gram13_run0 0 0 1 9 (160950684932797) true = box27759_13_gram13_right := by decide +kernel

private def box27759_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541))).map Grid.toRows)
private def box27759_13_gram14_run0 : Option (Grid 12) := box27759_13_gram14_run0Rows.map Grid.ofRows
private theorem box27759_13_gram14_run0_eq : (box27759_13_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541)) = box27759_13_gram14_run0 := by decide +kernel

private theorem box27759_13_gram14_run : box27759_13_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541) = box27759_13_gram14_run0 :=
  box27759_13_gram14_run0_eq

def box27759_13_gram14 : Tree 12 := .close 5 0x41a5a495a195a9539541
private theorem box27759_13_gram14_checked : box27759_13_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box27759_13_gram14_run (by decide +kernel)

private def box27759_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram13_right.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541))).map Grid.toRows)
private def box27759_13_gram15_run0 : Option (Grid 12) := box27759_13_gram15_run0Rows.map Grid.ofRows
private theorem box27759_13_gram15_run0_eq : (box27759_13_gram13_right.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541)) = box27759_13_gram15_run0 := by decide +kernel

private theorem box27759_13_gram15_run : box27759_13_gram13_right.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541) = box27759_13_gram15_run0 :=
  box27759_13_gram15_run0_eq

def box27759_13_gram15 : Tree 12 := .close 6 0x41a5a495a195a95353919541
private theorem box27759_13_gram15_checked : box27759_13_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box27759_13_gram15_run (by decide +kernel)

def box27759_13_gram13 : Tree 12 := .split 1 0xa983 1 9 (160950684932797) box27759_13_gram14 box27759_13_gram15
private theorem box27759_13_gram13_checked : box27759_13_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box27759_13_gram13_run box27759_13_gram13_left_eq box27759_13_gram13_right_eq box27759_13_gram14_checked box27759_13_gram15_checked

private def box27759_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram12_right.bind (run row27759Orientation.signs 8 0x953153b9b5a8859353b9b5a8b3988593))).map Grid.toRows)
private def box27759_13_gram16_run0 : Option (Grid 12) := box27759_13_gram16_run0Rows.map Grid.ofRows
private theorem box27759_13_gram16_run0_eq : (box27759_13_gram12_right.bind (run row27759Orientation.signs 8 0x953153b9b5a8859353b9b5a8b3988593)) = box27759_13_gram16_run0 := by decide +kernel

private theorem box27759_13_gram16_run : box27759_13_gram12_right.bind (run row27759Orientation.signs 8 0x953153b9b5a8859353b9b5a8b3988593) = box27759_13_gram16_run0 :=
  box27759_13_gram16_run0_eq

def box27759_13_gram16 : Tree 12 := .close 8 0x953153b9b5a8859353b9b5a8b3988593
private theorem box27759_13_gram16_checked : box27759_13_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box27759_13_gram16_run (by decide +kernel)

def box27759_13_gram12 : Tree 12 := .split 3 0x534143919541 8 9 (98162346027132) box27759_13_gram13 box27759_13_gram16
private theorem box27759_13_gram12_checked : box27759_13_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27759_13_gram12_run box27759_13_gram12_left_eq box27759_13_gram12_right_eq box27759_13_gram13_checked box27759_13_gram16_checked

private theorem box27759_13_gram17_run : box27759_13_gram11_right.bind (run row27759Orientation.signs 0 0x0) = box27759_13_gram11_right :=
  run_from_zero row27759Orientation.signs 0 box27759_13_gram11_right

private def box27759_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram11_right 0 0 8 9 (98162346027132) false).map Grid.toRows)
private def box27759_13_gram17_left : Option (Grid 12) := box27759_13_gram17_leftRows.map Grid.ofRows
private theorem box27759_13_gram17_left_eq : splitChild? row27759Orientation.signs box27759_13_gram11_right 0 0 8 9 (98162346027132) false = box27759_13_gram17_left := by decide +kernel

private def box27759_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram11_right 0 0 8 9 (98162346027132) true).map Grid.toRows)
private def box27759_13_gram17_right : Option (Grid 12) := box27759_13_gram17_rightRows.map Grid.ofRows
private theorem box27759_13_gram17_right_eq : splitChild? row27759Orientation.signs box27759_13_gram11_right 0 0 8 9 (98162346027132) true = box27759_13_gram17_right := by decide +kernel

private def box27759_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983))).map Grid.toRows)
private def box27759_13_gram18_run0 : Option (Grid 12) := box27759_13_gram18_run0Rows.map Grid.ofRows
private theorem box27759_13_gram18_run0_eq : (box27759_13_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983)) = box27759_13_gram18_run0 := by decide +kernel

private theorem box27759_13_gram18_run : box27759_13_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983) = box27759_13_gram18_run0 :=
  box27759_13_gram18_run0_eq

private def box27759_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram18_run0 0 0 1 9 (192956885534647) false).map Grid.toRows)
private def box27759_13_gram18_left : Option (Grid 12) := box27759_13_gram18_leftRows.map Grid.ofRows
private theorem box27759_13_gram18_left_eq : splitChild? row27759Orientation.signs box27759_13_gram18_run0 0 0 1 9 (192956885534647) false = box27759_13_gram18_left := by decide +kernel

private def box27759_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram18_run0 0 0 1 9 (192956885534647) true).map Grid.toRows)
private def box27759_13_gram18_right : Option (Grid 12) := box27759_13_gram18_rightRows.map Grid.ofRows
private theorem box27759_13_gram18_right_eq : splitChild? row27759Orientation.signs box27759_13_gram18_run0 0 0 1 9 (192956885534647) true = box27759_13_gram18_right := by decide +kernel

private def box27759_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram18_left.bind (run row27759Orientation.signs 15 0x80a4a094a954a45384b18491a451a0515341a1b8b1938193809343919031))).map Grid.toRows)
private def box27759_13_gram19_run0 : Option (Grid 12) := box27759_13_gram19_run0Rows.map Grid.ofRows
private theorem box27759_13_gram19_run0_eq : (box27759_13_gram18_left.bind (run row27759Orientation.signs 15 0x80a4a094a954a45384b18491a451a0515341a1b8b1938193809343919031)) = box27759_13_gram19_run0 := by decide +kernel

private theorem box27759_13_gram19_run : box27759_13_gram18_left.bind (run row27759Orientation.signs 15 0x80a4a094a954a45384b18491a451a0515341a1b8b1938193809343919031) = box27759_13_gram19_run0 :=
  box27759_13_gram19_run0_eq

def box27759_13_gram19 : Tree 12 := .close 15 0x80a4a094a954a45384b18491a451a0515341a1b8b1938193809343919031
private theorem box27759_13_gram19_checked : box27759_13_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box27759_13_gram19_run (by decide +kernel)

private def box27759_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram18_right.bind (run row27759Orientation.signs 15 0x10a8a094a954a453a451a0515341a1b84395b19381938093439150919541))).map Grid.toRows)
private def box27759_13_gram20_run0 : Option (Grid 12) := box27759_13_gram20_run0Rows.map Grid.ofRows
private theorem box27759_13_gram20_run0_eq : (box27759_13_gram18_right.bind (run row27759Orientation.signs 15 0x10a8a094a954a453a451a0515341a1b84395b19381938093439150919541)) = box27759_13_gram20_run0 := by decide +kernel

private theorem box27759_13_gram20_run : box27759_13_gram18_right.bind (run row27759Orientation.signs 15 0x10a8a094a954a453a451a0515341a1b84395b19381938093439150919541) = box27759_13_gram20_run0 :=
  box27759_13_gram20_run0_eq

def box27759_13_gram20 : Tree 12 := .close 15 0x10a8a094a954a453a451a0515341a1b84395b19381938093439150919541
private theorem box27759_13_gram20_checked : box27759_13_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box27759_13_gram20_run (by decide +kernel)

def box27759_13_gram18 : Tree 12 := .split 2 0xb398a983 1 9 (192956885534647) box27759_13_gram19 box27759_13_gram20
private theorem box27759_13_gram18_checked : box27759_13_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box27759_13_gram18_run box27759_13_gram18_left_eq box27759_13_gram18_right_eq box27759_13_gram19_checked box27759_13_gram20_checked

private def box27759_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram17_right.bind (run row27759Orientation.signs 2 0xa9b8b398))).map Grid.toRows)
private def box27759_13_gram21_run0 : Option (Grid 12) := box27759_13_gram21_run0Rows.map Grid.ofRows
private theorem box27759_13_gram21_run0_eq : (box27759_13_gram17_right.bind (run row27759Orientation.signs 2 0xa9b8b398)) = box27759_13_gram21_run0 := by decide +kernel

private theorem box27759_13_gram21_run : box27759_13_gram17_right.bind (run row27759Orientation.signs 2 0xa9b8b398) = box27759_13_gram21_run0 :=
  box27759_13_gram21_run0_eq

private def box27759_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram21_run0 0 0 1 9 (192956885534647) false).map Grid.toRows)
private def box27759_13_gram21_left : Option (Grid 12) := box27759_13_gram21_leftRows.map Grid.ofRows
private theorem box27759_13_gram21_left_eq : splitChild? row27759Orientation.signs box27759_13_gram21_run0 0 0 1 9 (192956885534647) false = box27759_13_gram21_left := by decide +kernel

private def box27759_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram21_run0 0 0 1 9 (192956885534647) true).map Grid.toRows)
private def box27759_13_gram21_right : Option (Grid 12) := box27759_13_gram21_rightRows.map Grid.ofRows
private theorem box27759_13_gram21_right_eq : splitChild? row27759Orientation.signs box27759_13_gram21_run0 0 0 1 9 (192956885534647) true = box27759_13_gram21_right := by decide +kernel

private def box27759_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram21_left.bind (run row27759Orientation.signs 8 0x503153b9b5a885935391509195419031))).map Grid.toRows)
private def box27759_13_gram22_run0 : Option (Grid 12) := box27759_13_gram22_run0Rows.map Grid.ofRows
private theorem box27759_13_gram22_run0_eq : (box27759_13_gram21_left.bind (run row27759Orientation.signs 8 0x503153b9b5a885935391509195419031)) = box27759_13_gram22_run0 := by decide +kernel

private theorem box27759_13_gram22_run : box27759_13_gram21_left.bind (run row27759Orientation.signs 8 0x503153b9b5a885935391509195419031) = box27759_13_gram22_run0 :=
  box27759_13_gram22_run0_eq

def box27759_13_gram22 : Tree 12 := .close 8 0x503153b9b5a885935391509195419031
private theorem box27759_13_gram22_checked : box27759_13_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box27759_13_gram22_run (by decide +kernel)

private def box27759_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram21_right.bind (run row27759Orientation.signs 19 0x10a8a095a094a9545093a453a0515341a1b84395a4858593b193819380938491439195419031))).map Grid.toRows)
private def box27759_13_gram23_run0 : Option (Grid 12) := box27759_13_gram23_run0Rows.map Grid.ofRows
private theorem box27759_13_gram23_run0_eq : (box27759_13_gram21_right.bind (run row27759Orientation.signs 19 0x10a8a095a094a9545093a453a0515341a1b84395a4858593b193819380938491439195419031)) = box27759_13_gram23_run0 := by decide +kernel

private theorem box27759_13_gram23_run : box27759_13_gram21_right.bind (run row27759Orientation.signs 19 0x10a8a095a094a9545093a453a0515341a1b84395a4858593b193819380938491439195419031) = box27759_13_gram23_run0 :=
  box27759_13_gram23_run0_eq

def box27759_13_gram23 : Tree 12 := .close 19 0x10a8a095a094a9545093a453a0515341a1b84395a4858593b193819380938491439195419031
private theorem box27759_13_gram23_checked : box27759_13_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box27759_13_gram23_run (by decide +kernel)

def box27759_13_gram21 : Tree 12 := .split 2 0xa9b8b398 1 9 (192956885534647) box27759_13_gram22 box27759_13_gram23
private theorem box27759_13_gram21_checked : box27759_13_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box27759_13_gram21_run box27759_13_gram21_left_eq box27759_13_gram21_right_eq box27759_13_gram22_checked box27759_13_gram23_checked

def box27759_13_gram17 : Tree 12 := .split 0 0x0 8 9 (98162346027132) box27759_13_gram18 box27759_13_gram21
private theorem box27759_13_gram17_checked : box27759_13_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27759_13_gram17_run box27759_13_gram17_left_eq box27759_13_gram17_right_eq box27759_13_gram18_checked box27759_13_gram21_checked

def box27759_13_gram11 : Tree 12 := .split 2 0xb5818593 1 9 (176953785233722) box27759_13_gram12 box27759_13_gram17
private theorem box27759_13_gram11_checked : box27759_13_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27759_13_gram11_run box27759_13_gram11_left_eq box27759_13_gram11_right_eq box27759_13_gram12_checked box27759_13_gram17_checked

def box27759_13_gram7 : Tree 12 := .split 1 0xb193 8 9 (76002818065444) box27759_13_gram8 box27759_13_gram11
private theorem box27759_13_gram7_checked : box27759_13_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_13_gram7_run box27759_13_gram7_left_eq box27759_13_gram7_right_eq box27759_13_gram8_checked box27759_13_gram11_checked

def box27759_13_gram1 : Tree 12 := .split 2 0xb3989183 1 9 (144947584631872) box27759_13_gram2 box27759_13_gram7
private theorem box27759_13_gram1_checked : box27759_13_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_13_gram1_run box27759_13_gram1_left_eq box27759_13_gram1_right_eq box27759_13_gram2_checked box27759_13_gram7_checked

private def box27759_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram0_right.bind (run row27759Orientation.signs 2 0x91848490))).map Grid.toRows)
private def box27759_13_gram24_run0 : Option (Grid 12) := box27759_13_gram24_run0Rows.map Grid.ofRows
private theorem box27759_13_gram24_run0_eq : (box27759_13_gram0_right.bind (run row27759Orientation.signs 2 0x91848490)) = box27759_13_gram24_run0 := by decide +kernel

private theorem box27759_13_gram24_run : box27759_13_gram0_right.bind (run row27759Orientation.signs 2 0x91848490) = box27759_13_gram24_run0 :=
  box27759_13_gram24_run0_eq

private def box27759_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram24_run0 0 0 1 9 (145613811514939) false).map Grid.toRows)
private def box27759_13_gram24_left : Option (Grid 12) := box27759_13_gram24_leftRows.map Grid.ofRows
private theorem box27759_13_gram24_left_eq : splitChild? row27759Orientation.signs box27759_13_gram24_run0 0 0 1 9 (145613811514939) false = box27759_13_gram24_left := by decide +kernel

private def box27759_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram24_run0 0 0 1 9 (145613811514939) true).map Grid.toRows)
private def box27759_13_gram24_right : Option (Grid 12) := box27759_13_gram24_rightRows.map Grid.ofRows
private theorem box27759_13_gram24_right_eq : splitChild? row27759Orientation.signs box27759_13_gram24_run0 0 0 1 9 (145613811514939) true = box27759_13_gram24_right := by decide +kernel

private def box27759_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram24_left.bind (run row27759Orientation.signs 12 0xb593984181934391b581b384918485938493b19343919841))).map Grid.toRows)
private def box27759_13_gram25_run0 : Option (Grid 12) := box27759_13_gram25_run0Rows.map Grid.ofRows
private theorem box27759_13_gram25_run0_eq : (box27759_13_gram24_left.bind (run row27759Orientation.signs 12 0xb593984181934391b581b384918485938493b19343919841)) = box27759_13_gram25_run0 := by decide +kernel

private theorem box27759_13_gram25_run : box27759_13_gram24_left.bind (run row27759Orientation.signs 12 0xb593984181934391b581b384918485938493b19343919841) = box27759_13_gram25_run0 :=
  box27759_13_gram25_run0_eq

private def box27759_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram25_run0 0 0 8 9 (149715107034842) false).map Grid.toRows)
private def box27759_13_gram25_left : Option (Grid 12) := box27759_13_gram25_leftRows.map Grid.ofRows
private theorem box27759_13_gram25_left_eq : splitChild? row27759Orientation.signs box27759_13_gram25_run0 0 0 8 9 (149715107034842) false = box27759_13_gram25_left := by decide +kernel

private def box27759_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram25_run0 0 0 8 9 (149715107034842) true).map Grid.toRows)
private def box27759_13_gram25_right : Option (Grid 12) := box27759_13_gram25_rightRows.map Grid.ofRows
private theorem box27759_13_gram25_right_eq : splitChild? row27759Orientation.signs box27759_13_gram25_run0 0 0 8 9 (149715107034842) true = box27759_13_gram25_right := by decide +kernel

private def box27759_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram25_left.bind (run row27759Orientation.signs 14 0x534143b8b5a8918485938493b0838091b4819541534143b8b398b198))).map Grid.toRows)
private def box27759_13_gram26_run0 : Option (Grid 12) := box27759_13_gram26_run0Rows.map Grid.ofRows
private theorem box27759_13_gram26_run0_eq : (box27759_13_gram25_left.bind (run row27759Orientation.signs 14 0x534143b8b5a8918485938493b0838091b4819541534143b8b398b198)) = box27759_13_gram26_run0 := by decide +kernel

private theorem box27759_13_gram26_run : box27759_13_gram25_left.bind (run row27759Orientation.signs 14 0x534143b8b5a8918485938493b0838091b4819541534143b8b398b198) = box27759_13_gram26_run0 :=
  box27759_13_gram26_run0_eq

private def box27759_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram26_run0 0 0 1 9 (118542749379310) false).map Grid.toRows)
private def box27759_13_gram26_left : Option (Grid 12) := box27759_13_gram26_leftRows.map Grid.ofRows
private theorem box27759_13_gram26_left_eq : splitChild? row27759Orientation.signs box27759_13_gram26_run0 0 0 1 9 (118542749379310) false = box27759_13_gram26_left := by decide +kernel

private def box27759_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram26_run0 0 0 1 9 (118542749379310) true).map Grid.toRows)
private def box27759_13_gram26_right : Option (Grid 12) := box27759_13_gram26_rightRows.map Grid.ofRows
private theorem box27759_13_gram26_right_eq : splitChild? row27759Orientation.signs box27759_13_gram26_run0 0 0 1 9 (118542749379310) true = box27759_13_gram26_right := by decide +kernel

private def box27759_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram26_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541))).map Grid.toRows)
private def box27759_13_gram27_run0 : Option (Grid 12) := box27759_13_gram27_run0Rows.map Grid.ofRows
private theorem box27759_13_gram27_run0_eq : (box27759_13_gram26_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541)) = box27759_13_gram27_run0 := by decide +kernel

private theorem box27759_13_gram27_run : box27759_13_gram26_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541) = box27759_13_gram27_run0 :=
  box27759_13_gram27_run0_eq

def box27759_13_gram27 : Tree 12 := .close 10 0xb095b084b5938493b05390534391809150919541
private theorem box27759_13_gram27_checked : box27759_13_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27759_13_gram27_run (by decide +kernel)

private def box27759_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram26_right.bind (run row27759Orientation.signs 3 0xb395b5939541))).map Grid.toRows)
private def box27759_13_gram28_run0 : Option (Grid 12) := box27759_13_gram28_run0Rows.map Grid.ofRows
private theorem box27759_13_gram28_run0_eq : (box27759_13_gram26_right.bind (run row27759Orientation.signs 3 0xb395b5939541)) = box27759_13_gram28_run0 := by decide +kernel

private theorem box27759_13_gram28_run : box27759_13_gram26_right.bind (run row27759Orientation.signs 3 0xb395b5939541) = box27759_13_gram28_run0 :=
  box27759_13_gram28_run0_eq

def box27759_13_gram28 : Tree 12 := .close 3 0xb395b5939541
private theorem box27759_13_gram28_checked : box27759_13_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box27759_13_gram28_run (by decide +kernel)

def box27759_13_gram26 : Tree 12 := .split 14 0x534143b8b5a8918485938493b0838091b4819541534143b8b398b198 1 9 (118542749379310) box27759_13_gram27 box27759_13_gram28
private theorem box27759_13_gram26_checked : box27759_13_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box27759_13_gram26_run box27759_13_gram26_left_eq box27759_13_gram26_right_eq box27759_13_gram27_checked box27759_13_gram28_checked

private def box27759_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram25_right.bind (run row27759Orientation.signs 32 0xb0a4a094ba84b084a084b054b5a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b184918485938493))).map Grid.toRows)
private def box27759_13_gram29_run0 : Option (Grid 12) := box27759_13_gram29_run0Rows.map Grid.ofRows
private theorem box27759_13_gram29_run0_eq : (box27759_13_gram25_right.bind (run row27759Orientation.signs 32 0xb0a4a094ba84b084a084b054b5a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b184918485938493)) = box27759_13_gram29_run0 := by decide +kernel

private def box27759_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram29_run0.bind (run row27759Orientation.signs 5 0xb0a4a094ba84b084a084))).map Grid.toRows)
private def box27759_13_gram29_run32 : Option (Grid 12) := box27759_13_gram29_run32Rows.map Grid.ofRows
private theorem box27759_13_gram29_run32_eq : (box27759_13_gram29_run0.bind (run row27759Orientation.signs 5 0xb0a4a094ba84b084a084)) = box27759_13_gram29_run32 := by decide +kernel

private theorem box27759_13_gram29_run : box27759_13_gram25_right.bind (run row27759Orientation.signs 37 0xb0a4a094ba84b084a084b054b5a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b184918485938493) = box27759_13_gram29_run32 :=
  run_from_eq row27759Orientation.signs 32 5 0xb0a4a094ba84b084a084b054b5a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b184918485938493 box27759_13_gram29_run0_eq (box27759_13_gram29_run32_eq)

def box27759_13_gram29 : Tree 12 := .close 37 0xb0a4a094ba84b084a084b054b5a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b184918485938493
private theorem box27759_13_gram29_checked : box27759_13_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box27759_13_gram29_run (by decide +kernel)

def box27759_13_gram25 : Tree 12 := .split 12 0xb593984181934391b581b384918485938493b19343919841 8 9 (149715107034842) box27759_13_gram26 box27759_13_gram29
private theorem box27759_13_gram25_checked : box27759_13_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box27759_13_gram25_run box27759_13_gram25_left_eq box27759_13_gram25_right_eq box27759_13_gram26_checked box27759_13_gram29_checked

private theorem box27759_13_gram30_run : box27759_13_gram24_right.bind (run row27759Orientation.signs 0 0x0) = box27759_13_gram24_right :=
  run_from_zero row27759Orientation.signs 0 box27759_13_gram24_right

private def box27759_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram24_right 0 0 8 9 (164640929912196) false).map Grid.toRows)
private def box27759_13_gram30_left : Option (Grid 12) := box27759_13_gram30_leftRows.map Grid.ofRows
private theorem box27759_13_gram30_left_eq : splitChild? row27759Orientation.signs box27759_13_gram24_right 0 0 8 9 (164640929912196) false = box27759_13_gram30_left := by decide +kernel

private def box27759_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram24_right 0 0 8 9 (164640929912196) true).map Grid.toRows)
private def box27759_13_gram30_right : Option (Grid 12) := box27759_13_gram30_rightRows.map Grid.ofRows
private theorem box27759_13_gram30_right_eq : splitChild? row27759Orientation.signs box27759_13_gram24_right 0 0 8 9 (164640929912196) true = box27759_13_gram30_right := by decide +kernel

private def box27759_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram30_left.bind (run row27759Orientation.signs 4 0x8031a9b8b3988193))).map Grid.toRows)
private def box27759_13_gram31_run0 : Option (Grid 12) := box27759_13_gram31_run0Rows.map Grid.ofRows
private theorem box27759_13_gram31_run0_eq : (box27759_13_gram30_left.bind (run row27759Orientation.signs 4 0x8031a9b8b3988193)) = box27759_13_gram31_run0 := by decide +kernel

private theorem box27759_13_gram31_run : box27759_13_gram30_left.bind (run row27759Orientation.signs 4 0x8031a9b8b3988193) = box27759_13_gram31_run0 :=
  box27759_13_gram31_run0_eq

private def box27759_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram31_run0 0 0 1 9 (177286898675256) false).map Grid.toRows)
private def box27759_13_gram31_left : Option (Grid 12) := box27759_13_gram31_leftRows.map Grid.ofRows
private theorem box27759_13_gram31_left_eq : splitChild? row27759Orientation.signs box27759_13_gram31_run0 0 0 1 9 (177286898675256) false = box27759_13_gram31_left := by decide +kernel

private def box27759_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram31_run0 0 0 1 9 (177286898675256) true).map Grid.toRows)
private def box27759_13_gram31_right : Option (Grid 12) := box27759_13_gram31_rightRows.map Grid.ofRows
private theorem box27759_13_gram31_right_eq : splitChild? row27759Orientation.signs box27759_13_gram31_run0 0 0 1 9 (177286898675256) true = box27759_13_gram31_right := by decide +kernel

private def box27759_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram31_left.bind (run row27759Orientation.signs 14 0xa395a953a941a193a941a954a154a4535341a4858593849343919541))).map Grid.toRows)
private def box27759_13_gram32_run0 : Option (Grid 12) := box27759_13_gram32_run0Rows.map Grid.ofRows
private theorem box27759_13_gram32_run0_eq : (box27759_13_gram31_left.bind (run row27759Orientation.signs 14 0xa395a953a941a193a941a954a154a4535341a4858593849343919541)) = box27759_13_gram32_run0 := by decide +kernel

private theorem box27759_13_gram32_run : box27759_13_gram31_left.bind (run row27759Orientation.signs 14 0xa395a953a941a193a941a954a154a4535341a4858593849343919541) = box27759_13_gram32_run0 :=
  box27759_13_gram32_run0_eq

def box27759_13_gram32 : Tree 12 := .close 14 0xa395a953a941a193a941a954a154a4535341a4858593849343919541
private theorem box27759_13_gram32_checked : box27759_13_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box27759_13_gram32_run (by decide +kernel)

private def box27759_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram31_right.bind (run row27759Orientation.signs 18 0xa940a043a051a193a941a984a154a453504384904395a4858593b1938093439195419031))).map Grid.toRows)
private def box27759_13_gram33_run0 : Option (Grid 12) := box27759_13_gram33_run0Rows.map Grid.ofRows
private theorem box27759_13_gram33_run0_eq : (box27759_13_gram31_right.bind (run row27759Orientation.signs 18 0xa940a043a051a193a941a984a154a453504384904395a4858593b1938093439195419031)) = box27759_13_gram33_run0 := by decide +kernel

private theorem box27759_13_gram33_run : box27759_13_gram31_right.bind (run row27759Orientation.signs 18 0xa940a043a051a193a941a984a154a453504384904395a4858593b1938093439195419031) = box27759_13_gram33_run0 :=
  box27759_13_gram33_run0_eq

private def box27759_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram33_run0 0 0 8 9 (142481401950508) false).map Grid.toRows)
private def box27759_13_gram33_left : Option (Grid 12) := box27759_13_gram33_leftRows.map Grid.ofRows
private theorem box27759_13_gram33_left_eq : splitChild? row27759Orientation.signs box27759_13_gram33_run0 0 0 8 9 (142481401950508) false = box27759_13_gram33_left := by decide +kernel

private def box27759_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_13_gram33_run0 0 0 8 9 (142481401950508) true).map Grid.toRows)
private def box27759_13_gram33_right : Option (Grid 12) := box27759_13_gram33_rightRows.map Grid.ofRows
private theorem box27759_13_gram33_right_eq : splitChild? row27759Orientation.signs box27759_13_gram33_run0 0 0 8 9 (142481401950508) true = box27759_13_gram33_right := by decide +kernel

private def box27759_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram33_left.bind (run row27759Orientation.signs 11 0x53a9a9b8a3b8ba9895a3ba93a940a9b8b398a0988093))).map Grid.toRows)
private def box27759_13_gram34_run0 : Option (Grid 12) := box27759_13_gram34_run0Rows.map Grid.ofRows
private theorem box27759_13_gram34_run0_eq : (box27759_13_gram33_left.bind (run row27759Orientation.signs 11 0x53a9a9b8a3b8ba9895a3ba93a940a9b8b398a0988093)) = box27759_13_gram34_run0 := by decide +kernel

private theorem box27759_13_gram34_run : box27759_13_gram33_left.bind (run row27759Orientation.signs 11 0x53a9a9b8a3b8ba9895a3ba93a940a9b8b398a0988093) = box27759_13_gram34_run0 :=
  box27759_13_gram34_run0_eq

def box27759_13_gram34 : Tree 12 := .close 11 0x53a9a9b8a3b8ba9895a3ba93a940a9b8b398a0988093
private theorem box27759_13_gram34_checked : box27759_13_gram34.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box27759_13_gram34_run (by decide +kernel)

private def box27759_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram33_right.bind (run row27759Orientation.signs 12 0xa95353b9a9b8b5a8b593ba43b481b5a8b398b19885938193))).map Grid.toRows)
private def box27759_13_gram35_run0 : Option (Grid 12) := box27759_13_gram35_run0Rows.map Grid.ofRows
private theorem box27759_13_gram35_run0_eq : (box27759_13_gram33_right.bind (run row27759Orientation.signs 12 0xa95353b9a9b8b5a8b593ba43b481b5a8b398b19885938193)) = box27759_13_gram35_run0 := by decide +kernel

private theorem box27759_13_gram35_run : box27759_13_gram33_right.bind (run row27759Orientation.signs 12 0xa95353b9a9b8b5a8b593ba43b481b5a8b398b19885938193) = box27759_13_gram35_run0 :=
  box27759_13_gram35_run0_eq

def box27759_13_gram35 : Tree 12 := .close 12 0xa95353b9a9b8b5a8b593ba43b481b5a8b398b19885938193
private theorem box27759_13_gram35_checked : box27759_13_gram35.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box27759_13_gram35_run (by decide +kernel)

def box27759_13_gram33 : Tree 12 := .split 18 0xa940a043a051a193a941a984a154a453504384904395a4858593b1938093439195419031 8 9 (142481401950508) box27759_13_gram34 box27759_13_gram35
private theorem box27759_13_gram33_checked : box27759_13_gram33.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box27759_13_gram33_run box27759_13_gram33_left_eq box27759_13_gram33_right_eq box27759_13_gram34_checked box27759_13_gram35_checked

def box27759_13_gram31 : Tree 12 := .split 4 0x8031a9b8b3988193 1 9 (177286898675256) box27759_13_gram32 box27759_13_gram33
private theorem box27759_13_gram31_checked : box27759_13_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box27759_13_gram31_run box27759_13_gram31_left_eq box27759_13_gram31_right_eq box27759_13_gram32_checked box27759_13_gram33_checked

private def box27759_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_13_gram30_right.bind (run row27759Orientation.signs 1 0x9087))).map Grid.toRows)
private def box27759_13_gram36_run0 : Option (Grid 12) := box27759_13_gram36_run0Rows.map Grid.ofRows
private theorem box27759_13_gram36_run0_eq : (box27759_13_gram30_right.bind (run row27759Orientation.signs 1 0x9087)) = box27759_13_gram36_run0 := by decide +kernel

private theorem box27759_13_gram36_run : box27759_13_gram30_right.bind (run row27759Orientation.signs 1 0x9087) = box27759_13_gram36_run0 :=
  box27759_13_gram36_run0_eq

def box27759_13_gram36 : Tree 12 := .close 1 0x9087
private theorem box27759_13_gram36_checked : box27759_13_gram36.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27759_13_gram36_run (by decide +kernel)

def box27759_13_gram30 : Tree 12 := .split 0 0x0 8 9 (164640929912196) box27759_13_gram31 box27759_13_gram36
private theorem box27759_13_gram30_checked : box27759_13_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box27759_13_gram30_run box27759_13_gram30_left_eq box27759_13_gram30_right_eq box27759_13_gram31_checked box27759_13_gram36_checked

def box27759_13_gram24 : Tree 12 := .split 2 0x91848490 1 9 (145613811514939) box27759_13_gram25 box27759_13_gram30
private theorem box27759_13_gram24_checked : box27759_13_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_13_gram24_run box27759_13_gram24_left_eq box27759_13_gram24_right_eq box27759_13_gram25_checked box27759_13_gram30_checked

def box27759_13_gram0 : Tree 12 := .split 9 0x321021303210b384ba828271a05121303210 8 9 (120321873988820) box27759_13_gram1 box27759_13_gram24
private theorem box27759_13_gram0_checked : box27759_13_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_13_start = true :=
  Tree.checkToFrom_split_eq box27759_13_gram0_run box27759_13_gram0_left_eq box27759_13_gram0_right_eq box27759_13_gram1_checked box27759_13_gram24_checked

def box27759_13 : CoherenceTree 12 := .box box27759_13_gram0

theorem box27759_13_checked : box27759_13.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27759_13_gram0)
    box27759_13_start_eq box27759_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
