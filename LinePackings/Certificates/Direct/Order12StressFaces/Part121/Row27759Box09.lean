module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27759_9_start : Option (Grid 12) := box27759_9_startRows.map Grid.ofRows
private theorem box27759_9_start_eq : (some (angleStart row27759Pattern row27759Cuts (207112806300908, 207482242207841))) = box27759_9_start := by decide +kernel

private def box27759_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_start.bind (run row27759Orientation.signs 5 0xb38476b2ba8282714390))).map Grid.toRows)
private def box27759_9_gram0_run0 : Option (Grid 12) := box27759_9_gram0_run0Rows.map Grid.ofRows
private theorem box27759_9_gram0_run0_eq : (box27759_9_start.bind (run row27759Orientation.signs 5 0xb38476b2ba8282714390)) = box27759_9_gram0_run0 := by decide +kernel

private theorem box27759_9_gram0_run : box27759_9_start.bind (run row27759Orientation.signs 5 0xb38476b2ba8282714390) = box27759_9_gram0_run0 :=
  box27759_9_gram0_run0_eq

private def box27759_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram0_run0 0 0 8 9 (117528569079968) false).map Grid.toRows)
private def box27759_9_gram0_left : Option (Grid 12) := box27759_9_gram0_leftRows.map Grid.ofRows
private theorem box27759_9_gram0_left_eq : splitChild? row27759Orientation.signs box27759_9_gram0_run0 0 0 8 9 (117528569079968) false = box27759_9_gram0_left := by decide +kernel

private def box27759_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram0_run0 0 0 8 9 (117528569079968) true).map Grid.toRows)
private def box27759_9_gram0_right : Option (Grid 12) := box27759_9_gram0_rightRows.map Grid.ofRows
private theorem box27759_9_gram0_right_eq : splitChild? row27759Orientation.signs box27759_9_gram0_run0 0 0 8 9 (117528569079968) true = box27759_9_gram0_right := by decide +kernel

private def box27759_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183))).map Grid.toRows)
private def box27759_9_gram1_run0 : Option (Grid 12) := box27759_9_gram1_run0Rows.map Grid.ofRows
private theorem box27759_9_gram1_run0_eq : (box27759_9_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183)) = box27759_9_gram1_run0 := by decide +kernel

private theorem box27759_9_gram1_run : box27759_9_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183) = box27759_9_gram1_run0 :=
  box27759_9_gram1_run0_eq

private def box27759_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram1_run0 0 0 1 9 (142709549627754) false).map Grid.toRows)
private def box27759_9_gram1_left : Option (Grid 12) := box27759_9_gram1_leftRows.map Grid.ofRows
private theorem box27759_9_gram1_left_eq : splitChild? row27759Orientation.signs box27759_9_gram1_run0 0 0 1 9 (142709549627754) false = box27759_9_gram1_left := by decide +kernel

private def box27759_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram1_run0 0 0 1 9 (142709549627754) true).map Grid.toRows)
private def box27759_9_gram1_right : Option (Grid 12) := box27759_9_gram1_rightRows.map Grid.ofRows
private theorem box27759_9_gram1_right_eq : splitChild? row27759Orientation.signs box27759_9_gram1_run0 0 0 1 9 (142709549627754) true = box27759_9_gram1_right := by decide +kernel

private def box27759_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram1_left.bind (run row27759Orientation.signs 7 0xb5318031b493b193819343918091))).map Grid.toRows)
private def box27759_9_gram2_run0 : Option (Grid 12) := box27759_9_gram2_run0Rows.map Grid.ofRows
private theorem box27759_9_gram2_run0_eq : (box27759_9_gram1_left.bind (run row27759Orientation.signs 7 0xb5318031b493b193819343918091)) = box27759_9_gram2_run0 := by decide +kernel

private theorem box27759_9_gram2_run : box27759_9_gram1_left.bind (run row27759Orientation.signs 7 0xb5318031b493b193819343918091) = box27759_9_gram2_run0 :=
  box27759_9_gram2_run0_eq

private def box27759_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram2_run0 0 0 8 9 (74365612705601) false).map Grid.toRows)
private def box27759_9_gram2_left : Option (Grid 12) := box27759_9_gram2_leftRows.map Grid.ofRows
private theorem box27759_9_gram2_left_eq : splitChild? row27759Orientation.signs box27759_9_gram2_run0 0 0 8 9 (74365612705601) false = box27759_9_gram2_left := by decide +kernel

private def box27759_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram2_run0 0 0 8 9 (74365612705601) true).map Grid.toRows)
private def box27759_9_gram2_right : Option (Grid 12) := box27759_9_gram2_rightRows.map Grid.ofRows
private theorem box27759_9_gram2_right_eq : splitChild? row27759Orientation.signs box27759_9_gram2_run0 0 0 8 9 (74365612705601) true = box27759_9_gram2_right := by decide +kernel

private def box27759_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183))).map Grid.toRows)
private def box27759_9_gram3_run0 : Option (Grid 12) := box27759_9_gram3_run0Rows.map Grid.ofRows
private theorem box27759_9_gram3_run0_eq : (box27759_9_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183)) = box27759_9_gram3_run0 := by decide +kernel

private theorem box27759_9_gram3_run : box27759_9_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183) = box27759_9_gram3_run0 :=
  box27759_9_gram3_run0_eq

def box27759_9_gram3 : Tree 12 := .close 7 0x41a5a495a195a9539541a9839183
private theorem box27759_9_gram3_checked : box27759_9_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_9_gram3_run (by decide +kernel)

private def box27759_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram2_right.bind (run row27759Orientation.signs 11 0xba828271a9b87194ba82827197b4b490b08343b9b398))).map Grid.toRows)
private def box27759_9_gram4_run0 : Option (Grid 12) := box27759_9_gram4_run0Rows.map Grid.ofRows
private theorem box27759_9_gram4_run0_eq : (box27759_9_gram2_right.bind (run row27759Orientation.signs 11 0xba828271a9b87194ba82827197b4b490b08343b9b398)) = box27759_9_gram4_run0 := by decide +kernel

private theorem box27759_9_gram4_run : box27759_9_gram2_right.bind (run row27759Orientation.signs 11 0xba828271a9b87194ba82827197b4b490b08343b9b398) = box27759_9_gram4_run0 :=
  box27759_9_gram4_run0_eq

private def box27759_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram4_run0 0 0 1 9 (110323203337710) false).map Grid.toRows)
private def box27759_9_gram4_left : Option (Grid 12) := box27759_9_gram4_leftRows.map Grid.ofRows
private theorem box27759_9_gram4_left_eq : splitChild? row27759Orientation.signs box27759_9_gram4_run0 0 0 1 9 (110323203337710) false = box27759_9_gram4_left := by decide +kernel

private def box27759_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram4_run0 0 0 1 9 (110323203337710) true).map Grid.toRows)
private def box27759_9_gram4_right : Option (Grid 12) := box27759_9_gram4_rightRows.map Grid.ofRows
private theorem box27759_9_gram4_right_eq : splitChild? row27759Orientation.signs box27759_9_gram4_run0 0 0 1 9 (110323203337710) true = box27759_9_gram4_right := by decide +kernel

private def box27759_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram4_left.bind (run row27759Orientation.signs 12 0x531053b950b9b5a88593ba73905385917391509197419541))).map Grid.toRows)
private def box27759_9_gram5_run0 : Option (Grid 12) := box27759_9_gram5_run0Rows.map Grid.ofRows
private theorem box27759_9_gram5_run0_eq : (box27759_9_gram4_left.bind (run row27759Orientation.signs 12 0x531053b950b9b5a88593ba73905385917391509197419541)) = box27759_9_gram5_run0 := by decide +kernel

private theorem box27759_9_gram5_run : box27759_9_gram4_left.bind (run row27759Orientation.signs 12 0x531053b950b9b5a88593ba73905385917391509197419541) = box27759_9_gram5_run0 :=
  box27759_9_gram5_run0_eq

def box27759_9_gram5 : Tree 12 := .close 12 0x531053b950b9b5a88593ba73905385917391509197419541
private theorem box27759_9_gram5_checked : box27759_9_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_9_gram5_run (by decide +kernel)

private def box27759_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram4_right.bind (run row27759Orientation.signs 23 0xa094a084a954a05484a3a45353415041403143b9b395b490b5a8a485b593859384b153414031b193439195419031))).map Grid.toRows)
private def box27759_9_gram6_run0 : Option (Grid 12) := box27759_9_gram6_run0Rows.map Grid.ofRows
private theorem box27759_9_gram6_run0_eq : (box27759_9_gram4_right.bind (run row27759Orientation.signs 23 0xa094a084a954a05484a3a45353415041403143b9b395b490b5a8a485b593859384b153414031b193439195419031)) = box27759_9_gram6_run0 := by decide +kernel

private theorem box27759_9_gram6_run : box27759_9_gram4_right.bind (run row27759Orientation.signs 23 0xa094a084a954a05484a3a45353415041403143b9b395b490b5a8a485b593859384b153414031b193439195419031) = box27759_9_gram6_run0 :=
  box27759_9_gram6_run0_eq

def box27759_9_gram6 : Tree 12 := .close 23 0xa094a084a954a05484a3a45353415041403143b9b395b490b5a8a485b593859384b153414031b193439195419031
private theorem box27759_9_gram6_checked : box27759_9_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27759_9_gram6_run (by decide +kernel)

def box27759_9_gram4 : Tree 12 := .split 11 0xba828271a9b87194ba82827197b4b490b08343b9b398 1 9 (110323203337710) box27759_9_gram5 box27759_9_gram6
private theorem box27759_9_gram4_checked : box27759_9_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_9_gram4_run box27759_9_gram4_left_eq box27759_9_gram4_right_eq box27759_9_gram5_checked box27759_9_gram6_checked

def box27759_9_gram2 : Tree 12 := .split 7 0xb5318031b493b193819343918091 8 9 (74365612705601) box27759_9_gram3 box27759_9_gram4
private theorem box27759_9_gram2_checked : box27759_9_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_9_gram2_run box27759_9_gram2_left_eq box27759_9_gram2_right_eq box27759_9_gram3_checked box27759_9_gram4_checked

private theorem box27759_9_gram7_run : box27759_9_gram1_right.bind (run row27759Orientation.signs 0 0x0) = box27759_9_gram1_right :=
  run_from_zero row27759Orientation.signs 0 box27759_9_gram1_right

private def box27759_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram1_right 0 0 8 9 (72551732516032) false).map Grid.toRows)
private def box27759_9_gram7_left : Option (Grid 12) := box27759_9_gram7_leftRows.map Grid.ofRows
private theorem box27759_9_gram7_left_eq : splitChild? row27759Orientation.signs box27759_9_gram1_right 0 0 8 9 (72551732516032) false = box27759_9_gram7_left := by decide +kernel

private def box27759_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram1_right 0 0 8 9 (72551732516032) true).map Grid.toRows)
private def box27759_9_gram7_right : Option (Grid 12) := box27759_9_gram7_rightRows.map Grid.ofRows
private theorem box27759_9_gram7_right_eq : splitChild? row27759Orientation.signs box27759_9_gram1_right 0 0 8 9 (72551732516032) true = box27759_9_gram7_right := by decide +kernel

private def box27759_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram7_left.bind (run row27759Orientation.signs 32 0xa354a453a4515341a49043a5a095a154a95340b1a451a05153415041a4b0b490439043b9ba98b398a095a154a953504340b1a05153415041b490439043b9a49598b3b193a093b083a953504340b1b490439043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193b083b3988093a983))).map Grid.toRows)
private def box27759_9_gram8_run0 : Option (Grid 12) := box27759_9_gram8_run0Rows.map Grid.ofRows
private theorem box27759_9_gram8_run0_eq : (box27759_9_gram7_left.bind (run row27759Orientation.signs 32 0xa354a453a4515341a49043a5a095a154a95340b1a451a05153415041a4b0b490439043b9ba98b398a095a154a953504340b1a05153415041b490439043b9a49598b3b193a093b083a953504340b1b490439043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193b083b3988093a983)) = box27759_9_gram8_run0 := by decide +kernel

private def box27759_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram8_run0.bind (run row27759Orientation.signs 29 0xa354a453a4515341a49043a5a095a154a95340b1a451a05153415041a4b0b490439043b9ba98b398a095a154a953504340b1a05153415041b490))).map Grid.toRows)
private def box27759_9_gram8_run32 : Option (Grid 12) := box27759_9_gram8_run32Rows.map Grid.ofRows
private theorem box27759_9_gram8_run32_eq : (box27759_9_gram8_run0.bind (run row27759Orientation.signs 29 0xa354a453a4515341a49043a5a095a154a95340b1a451a05153415041a4b0b490439043b9ba98b398a095a154a953504340b1a05153415041b490)) = box27759_9_gram8_run32 := by decide +kernel

private theorem box27759_9_gram8_run : box27759_9_gram7_left.bind (run row27759Orientation.signs 61 0xa354a453a4515341a49043a5a095a154a95340b1a451a05153415041a4b0b490439043b9ba98b398a095a154a953504340b1a05153415041b490439043b9a49598b3b193a093b083a953504340b1b490439043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193b083b3988093a983) = box27759_9_gram8_run32 :=
  run_from_eq row27759Orientation.signs 32 29 0xa354a453a4515341a49043a5a095a154a95340b1a451a05153415041a4b0b490439043b9ba98b398a095a154a953504340b1a05153415041b490439043b9a49598b3b193a093b083a953504340b1b490439043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193b083b3988093a983 box27759_9_gram8_run0_eq (box27759_9_gram8_run32_eq)

def box27759_9_gram8 : Tree 12 := .close 61 0xa354a453a4515341a49043a5a095a154a95340b1a451a05153415041a4b0b490439043b9ba98b398a095a154a953504340b1a05153415041b490439043b9a49598b3b193a093b083a953504340b1b490439043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193b083b3988093a983
private theorem box27759_9_gram8_checked : box27759_9_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27759_9_gram8_run (by decide +kernel)

private theorem box27759_9_gram9_run : box27759_9_gram7_right.bind (run row27759Orientation.signs 0 0x0) = box27759_9_gram7_right :=
  run_from_zero row27759Orientation.signs 0 box27759_9_gram7_right

private def box27759_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram7_right 0 0 1 9 (175095895917797) false).map Grid.toRows)
private def box27759_9_gram9_left : Option (Grid 12) := box27759_9_gram9_leftRows.map Grid.ofRows
private theorem box27759_9_gram9_left_eq : splitChild? row27759Orientation.signs box27759_9_gram7_right 0 0 1 9 (175095895917797) false = box27759_9_gram9_left := by decide +kernel

private def box27759_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram7_right 0 0 1 9 (175095895917797) true).map Grid.toRows)
private def box27759_9_gram9_right : Option (Grid 12) := box27759_9_gram9_rightRows.map Grid.ofRows
private theorem box27759_9_gram9_right_eq : splitChild? row27759Orientation.signs box27759_9_gram7_right 0 0 1 9 (175095895917797) true = box27759_9_gram9_right := by decide +kernel

private def box27759_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram9_left.bind (run row27759Orientation.signs 6 0x534140318093439195419031))).map Grid.toRows)
private def box27759_9_gram10_run0 : Option (Grid 12) := box27759_9_gram10_run0Rows.map Grid.ofRows
private theorem box27759_9_gram10_run0_eq : (box27759_9_gram9_left.bind (run row27759Orientation.signs 6 0x534140318093439195419031)) = box27759_9_gram10_run0 := by decide +kernel

private theorem box27759_9_gram10_run : box27759_9_gram9_left.bind (run row27759Orientation.signs 6 0x534140318093439195419031) = box27759_9_gram10_run0 :=
  box27759_9_gram10_run0_eq

private def box27759_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram10_run0 0 0 8 9 (95040150798000) false).map Grid.toRows)
private def box27759_9_gram10_left : Option (Grid 12) := box27759_9_gram10_leftRows.map Grid.ofRows
private theorem box27759_9_gram10_left_eq : splitChild? row27759Orientation.signs box27759_9_gram10_run0 0 0 8 9 (95040150798000) false = box27759_9_gram10_left := by decide +kernel

private def box27759_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram10_run0 0 0 8 9 (95040150798000) true).map Grid.toRows)
private def box27759_9_gram10_right : Option (Grid 12) := box27759_9_gram10_rightRows.map Grid.ofRows
private theorem box27759_9_gram10_right_eq : splitChild? row27759Orientation.signs box27759_9_gram10_run0 0 0 8 9 (95040150798000) true = box27759_9_gram10_right := by decide +kernel

private def box27759_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram10_left.bind (run row27759Orientation.signs 19 0xa954a953a453a451534143b943a5a495a195a154a9535341b49043a5a495b083a953b398a983))).map Grid.toRows)
private def box27759_9_gram11_run0 : Option (Grid 12) := box27759_9_gram11_run0Rows.map Grid.ofRows
private theorem box27759_9_gram11_run0_eq : (box27759_9_gram10_left.bind (run row27759Orientation.signs 19 0xa954a953a453a451534143b943a5a495a195a154a9535341b49043a5a495b083a953b398a983)) = box27759_9_gram11_run0 := by decide +kernel

private theorem box27759_9_gram11_run : box27759_9_gram10_left.bind (run row27759Orientation.signs 19 0xa954a953a453a451534143b943a5a495a195a154a9535341b49043a5a495b083a953b398a983) = box27759_9_gram11_run0 :=
  box27759_9_gram11_run0_eq

def box27759_9_gram11 : Tree 12 := .close 19 0xa954a953a453a451534143b943a5a495a195a154a9535341b49043a5a495b083a953b398a983
private theorem box27759_9_gram11_checked : box27759_9_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27759_9_gram11_run (by decide +kernel)

private def box27759_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram10_right.bind (run row27759Orientation.signs 13 0x953153b9b5a8ba43a48584b1b490b193b0838031b39885938193))).map Grid.toRows)
private def box27759_9_gram12_run0 : Option (Grid 12) := box27759_9_gram12_run0Rows.map Grid.ofRows
private theorem box27759_9_gram12_run0_eq : (box27759_9_gram10_right.bind (run row27759Orientation.signs 13 0x953153b9b5a8ba43a48584b1b490b193b0838031b39885938193)) = box27759_9_gram12_run0 := by decide +kernel

private theorem box27759_9_gram12_run : box27759_9_gram10_right.bind (run row27759Orientation.signs 13 0x953153b9b5a8ba43a48584b1b490b193b0838031b39885938193) = box27759_9_gram12_run0 :=
  box27759_9_gram12_run0_eq

def box27759_9_gram12 : Tree 12 := .close 13 0x953153b9b5a8ba43a48584b1b490b193b0838031b39885938193
private theorem box27759_9_gram12_checked : box27759_9_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27759_9_gram12_run (by decide +kernel)

def box27759_9_gram10 : Tree 12 := .split 6 0x534140318093439195419031 8 9 (95040150798000) box27759_9_gram11 box27759_9_gram12
private theorem box27759_9_gram10_checked : box27759_9_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box27759_9_gram10_run box27759_9_gram10_left_eq box27759_9_gram10_right_eq box27759_9_gram11_checked box27759_9_gram12_checked

private def box27759_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram9_right.bind (run row27759Orientation.signs 2 0x95419031))).map Grid.toRows)
private def box27759_9_gram13_run0 : Option (Grid 12) := box27759_9_gram13_run0Rows.map Grid.ofRows
private theorem box27759_9_gram13_run0_eq : (box27759_9_gram9_right.bind (run row27759Orientation.signs 2 0x95419031)) = box27759_9_gram13_run0 := by decide +kernel

private theorem box27759_9_gram13_run : box27759_9_gram9_right.bind (run row27759Orientation.signs 2 0x95419031) = box27759_9_gram13_run0 :=
  box27759_9_gram13_run0_eq

private def box27759_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram13_run0 0 0 8 9 (95040150798000) false).map Grid.toRows)
private def box27759_9_gram13_left : Option (Grid 12) := box27759_9_gram13_leftRows.map Grid.ofRows
private theorem box27759_9_gram13_left_eq : splitChild? row27759Orientation.signs box27759_9_gram13_run0 0 0 8 9 (95040150798000) false = box27759_9_gram13_left := by decide +kernel

private def box27759_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram13_run0 0 0 8 9 (95040150798000) true).map Grid.toRows)
private def box27759_9_gram13_right : Option (Grid 12) := box27759_9_gram13_rightRows.map Grid.ofRows
private theorem box27759_9_gram13_right_eq : splitChild? row27759Orientation.signs box27759_9_gram13_run0 0 0 8 9 (95040150798000) true = box27759_9_gram13_right := by decide +kernel

private def box27759_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram13_left.bind (run row27759Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27759_9_gram14_run0 : Option (Grid 12) := box27759_9_gram14_run0Rows.map Grid.ofRows
private theorem box27759_9_gram14_run0_eq : (box27759_9_gram13_left.bind (run row27759Orientation.signs 1 0xa983)) = box27759_9_gram14_run0 := by decide +kernel

private theorem box27759_9_gram14_run : box27759_9_gram13_left.bind (run row27759Orientation.signs 1 0xa983) = box27759_9_gram14_run0 :=
  box27759_9_gram14_run0_eq

private def box27759_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram14_run0 0 0 1 9 (191289069062819) false).map Grid.toRows)
private def box27759_9_gram14_left : Option (Grid 12) := box27759_9_gram14_leftRows.map Grid.ofRows
private theorem box27759_9_gram14_left_eq : splitChild? row27759Orientation.signs box27759_9_gram14_run0 0 0 1 9 (191289069062819) false = box27759_9_gram14_left := by decide +kernel

private def box27759_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram14_run0 0 0 1 9 (191289069062819) true).map Grid.toRows)
private def box27759_9_gram14_right : Option (Grid 12) := box27759_9_gram14_rightRows.map Grid.ofRows
private theorem box27759_9_gram14_right_eq : splitChild? row27759Orientation.signs box27759_9_gram14_run0 0 0 1 9 (191289069062819) true = box27759_9_gram14_right := by decide +kernel

private def box27759_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram14_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a953534143919541))).map Grid.toRows)
private def box27759_9_gram15_run0 : Option (Grid 12) := box27759_9_gram15_run0Rows.map Grid.ofRows
private theorem box27759_9_gram15_run0_eq : (box27759_9_gram14_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a953534143919541)) = box27759_9_gram15_run0 := by decide +kernel

private theorem box27759_9_gram15_run : box27759_9_gram14_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a953534143919541) = box27759_9_gram15_run0 :=
  box27759_9_gram15_run0_eq

def box27759_9_gram15 : Tree 12 := .close 7 0x41a5a495a195a953534143919541
private theorem box27759_9_gram15_checked : box27759_9_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27759_9_gram15_run (by decide +kernel)

private def box27759_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram14_right.bind (run row27759Orientation.signs 17 0x80a4a094a954a453a051534140314395a48585935341849080934391509195419031))).map Grid.toRows)
private def box27759_9_gram16_run0 : Option (Grid 12) := box27759_9_gram16_run0Rows.map Grid.ofRows
private theorem box27759_9_gram16_run0_eq : (box27759_9_gram14_right.bind (run row27759Orientation.signs 17 0x80a4a094a954a453a051534140314395a48585935341849080934391509195419031)) = box27759_9_gram16_run0 := by decide +kernel

private theorem box27759_9_gram16_run : box27759_9_gram14_right.bind (run row27759Orientation.signs 17 0x80a4a094a954a453a051534140314395a48585935341849080934391509195419031) = box27759_9_gram16_run0 :=
  box27759_9_gram16_run0_eq

def box27759_9_gram16 : Tree 12 := .close 17 0x80a4a094a954a453a051534140314395a48585935341849080934391509195419031
private theorem box27759_9_gram16_checked : box27759_9_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27759_9_gram16_run (by decide +kernel)

def box27759_9_gram14 : Tree 12 := .split 1 0xa983 1 9 (191289069062819) box27759_9_gram15 box27759_9_gram16
private theorem box27759_9_gram14_checked : box27759_9_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27759_9_gram14_run box27759_9_gram14_left_eq box27759_9_gram14_right_eq box27759_9_gram15_checked box27759_9_gram16_checked

private def box27759_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram13_right.bind (run row27759Orientation.signs 5 0xa4858490a9b885938093))).map Grid.toRows)
private def box27759_9_gram17_run0 : Option (Grid 12) := box27759_9_gram17_run0Rows.map Grid.ofRows
private theorem box27759_9_gram17_run0_eq : (box27759_9_gram13_right.bind (run row27759Orientation.signs 5 0xa4858490a9b885938093)) = box27759_9_gram17_run0 := by decide +kernel

private theorem box27759_9_gram17_run : box27759_9_gram13_right.bind (run row27759Orientation.signs 5 0xa4858490a9b885938093) = box27759_9_gram17_run0 :=
  box27759_9_gram17_run0_eq

private def box27759_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram17_run0 0 0 1 9 (191289069062819) false).map Grid.toRows)
private def box27759_9_gram17_left : Option (Grid 12) := box27759_9_gram17_leftRows.map Grid.ofRows
private theorem box27759_9_gram17_left_eq : splitChild? row27759Orientation.signs box27759_9_gram17_run0 0 0 1 9 (191289069062819) false = box27759_9_gram17_left := by decide +kernel

private def box27759_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram17_run0 0 0 1 9 (191289069062819) true).map Grid.toRows)
private def box27759_9_gram17_right : Option (Grid 12) := box27759_9_gram17_rightRows.map Grid.ofRows
private theorem box27759_9_gram17_right_eq : splitChild? row27759Orientation.signs box27759_9_gram17_run0 0 0 1 9 (191289069062819) true = box27759_9_gram17_right := by decide +kernel

private def box27759_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram17_left.bind (run row27759Orientation.signs 13 0x10a8a095a094a954a054a4535043539143915091409195419031))).map Grid.toRows)
private def box27759_9_gram18_run0 : Option (Grid 12) := box27759_9_gram18_run0Rows.map Grid.ofRows
private theorem box27759_9_gram18_run0_eq : (box27759_9_gram17_left.bind (run row27759Orientation.signs 13 0x10a8a095a094a954a054a4535043539143915091409195419031)) = box27759_9_gram18_run0 := by decide +kernel

private theorem box27759_9_gram18_run : box27759_9_gram17_left.bind (run row27759Orientation.signs 13 0x10a8a095a094a954a054a4535043539143915091409195419031) = box27759_9_gram18_run0 :=
  box27759_9_gram18_run0_eq

def box27759_9_gram18 : Tree 12 := .close 13 0x10a8a095a094a954a054a4535043539143915091409195419031
private theorem box27759_9_gram18_checked : box27759_9_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27759_9_gram18_run (by decide +kernel)

private def box27759_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram17_right.bind (run row27759Orientation.signs 9 0xa395a953a940a098a954a054a45343915091))).map Grid.toRows)
private def box27759_9_gram19_run0 : Option (Grid 12) := box27759_9_gram19_run0Rows.map Grid.ofRows
private theorem box27759_9_gram19_run0_eq : (box27759_9_gram17_right.bind (run row27759Orientation.signs 9 0xa395a953a940a098a954a054a45343915091)) = box27759_9_gram19_run0 := by decide +kernel

private theorem box27759_9_gram19_run : box27759_9_gram17_right.bind (run row27759Orientation.signs 9 0xa395a953a940a098a954a054a45343915091) = box27759_9_gram19_run0 :=
  box27759_9_gram19_run0_eq

def box27759_9_gram19 : Tree 12 := .close 9 0xa395a953a940a098a954a054a45343915091
private theorem box27759_9_gram19_checked : box27759_9_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27759_9_gram19_run (by decide +kernel)

def box27759_9_gram17 : Tree 12 := .split 5 0xa4858490a9b885938093 1 9 (191289069062819) box27759_9_gram18 box27759_9_gram19
private theorem box27759_9_gram17_checked : box27759_9_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box27759_9_gram17_run box27759_9_gram17_left_eq box27759_9_gram17_right_eq box27759_9_gram18_checked box27759_9_gram19_checked

def box27759_9_gram13 : Tree 12 := .split 2 0x95419031 8 9 (95040150798000) box27759_9_gram14 box27759_9_gram17
private theorem box27759_9_gram13_checked : box27759_9_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box27759_9_gram13_run box27759_9_gram13_left_eq box27759_9_gram13_right_eq box27759_9_gram14_checked box27759_9_gram17_checked

def box27759_9_gram9 : Tree 12 := .split 0 0x0 1 9 (175095895917797) box27759_9_gram10 box27759_9_gram13
private theorem box27759_9_gram9_checked : box27759_9_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27759_9_gram9_run box27759_9_gram9_left_eq box27759_9_gram9_right_eq box27759_9_gram10_checked box27759_9_gram13_checked

def box27759_9_gram7 : Tree 12 := .split 0 0x0 8 9 (72551732516032) box27759_9_gram8 box27759_9_gram9
private theorem box27759_9_gram7_checked : box27759_9_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_9_gram7_run box27759_9_gram7_left_eq box27759_9_gram7_right_eq box27759_9_gram8_checked box27759_9_gram9_checked

def box27759_9_gram1 : Tree 12 := .split 2 0xb3989183 1 9 (142709549627754) box27759_9_gram2 box27759_9_gram7
private theorem box27759_9_gram1_checked : box27759_9_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_9_gram1_run box27759_9_gram1_left_eq box27759_9_gram1_right_eq box27759_9_gram2_checked box27759_9_gram7_checked

private def box27759_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram0_right.bind (run row27759Orientation.signs 2 0x91848490))).map Grid.toRows)
private def box27759_9_gram20_run0 : Option (Grid 12) := box27759_9_gram20_run0Rows.map Grid.ofRows
private theorem box27759_9_gram20_run0_eq : (box27759_9_gram0_right.bind (run row27759Orientation.signs 2 0x91848490)) = box27759_9_gram20_run0 := by decide +kernel

private theorem box27759_9_gram20_run : box27759_9_gram0_right.bind (run row27759Orientation.signs 2 0x91848490) = box27759_9_gram20_run0 :=
  box27759_9_gram20_run0_eq

private def box27759_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram20_run0 0 0 1 9 (135416014472626) false).map Grid.toRows)
private def box27759_9_gram20_left : Option (Grid 12) := box27759_9_gram20_leftRows.map Grid.ofRows
private theorem box27759_9_gram20_left_eq : splitChild? row27759Orientation.signs box27759_9_gram20_run0 0 0 1 9 (135416014472626) false = box27759_9_gram20_left := by decide +kernel

private def box27759_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram20_run0 0 0 1 9 (135416014472626) true).map Grid.toRows)
private def box27759_9_gram20_right : Option (Grid 12) := box27759_9_gram20_rightRows.map Grid.ofRows
private theorem box27759_9_gram20_right_eq : splitChild? row27759Orientation.signs box27759_9_gram20_run0 0 0 1 9 (135416014472626) true = box27759_9_gram20_right := by decide +kernel

private def box27759_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram20_left.bind (run row27759Orientation.signs 11 0xb384b5934391b581b384918485938493b19343919841))).map Grid.toRows)
private def box27759_9_gram21_run0 : Option (Grid 12) := box27759_9_gram21_run0Rows.map Grid.ofRows
private theorem box27759_9_gram21_run0_eq : (box27759_9_gram20_left.bind (run row27759Orientation.signs 11 0xb384b5934391b581b384918485938493b19343919841)) = box27759_9_gram21_run0 := by decide +kernel

private theorem box27759_9_gram21_run : box27759_9_gram20_left.bind (run row27759Orientation.signs 11 0xb384b5934391b581b384918485938493b19343919841) = box27759_9_gram21_run0 :=
  box27759_9_gram21_run0_eq

private def box27759_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram21_run0 0 0 8 9 (151256125871433) false).map Grid.toRows)
private def box27759_9_gram21_left : Option (Grid 12) := box27759_9_gram21_leftRows.map Grid.ofRows
private theorem box27759_9_gram21_left_eq : splitChild? row27759Orientation.signs box27759_9_gram21_run0 0 0 8 9 (151256125871433) false = box27759_9_gram21_left := by decide +kernel

private def box27759_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram21_run0 0 0 8 9 (151256125871433) true).map Grid.toRows)
private def box27759_9_gram21_right : Option (Grid 12) := box27759_9_gram21_rightRows.map Grid.ofRows
private theorem box27759_9_gram21_right_eq : splitChild? row27759Orientation.signs box27759_9_gram21_run0 0 0 8 9 (151256125871433) true = box27759_9_gram21_right := by decide +kernel

private def box27759_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram21_left.bind (run row27759Orientation.signs 9 0xb5a885935341954043b85091b481b398b198))).map Grid.toRows)
private def box27759_9_gram22_run0 : Option (Grid 12) := box27759_9_gram22_run0Rows.map Grid.ofRows
private theorem box27759_9_gram22_run0_eq : (box27759_9_gram21_left.bind (run row27759Orientation.signs 9 0xb5a885935341954043b85091b481b398b198)) = box27759_9_gram22_run0 := by decide +kernel

private theorem box27759_9_gram22_run : box27759_9_gram21_left.bind (run row27759Orientation.signs 9 0xb5a885935341954043b85091b481b398b198) = box27759_9_gram22_run0 :=
  box27759_9_gram22_run0_eq

private def box27759_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram22_run0 0 0 1 9 (105743494963169) false).map Grid.toRows)
private def box27759_9_gram22_left : Option (Grid 12) := box27759_9_gram22_leftRows.map Grid.ofRows
private theorem box27759_9_gram22_left_eq : splitChild? row27759Orientation.signs box27759_9_gram22_run0 0 0 1 9 (105743494963169) false = box27759_9_gram22_left := by decide +kernel

private def box27759_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram22_run0 0 0 1 9 (105743494963169) true).map Grid.toRows)
private def box27759_9_gram22_right : Option (Grid 12) := box27759_9_gram22_rightRows.map Grid.ofRows
private theorem box27759_9_gram22_right_eq : splitChild? row27759Orientation.signs box27759_9_gram22_run0 0 0 1 9 (105743494963169) true = box27759_9_gram22_right := by decide +kernel

private def box27759_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram22_left.bind (run row27759Orientation.signs 5 0xb395b384b59343919541))).map Grid.toRows)
private def box27759_9_gram23_run0 : Option (Grid 12) := box27759_9_gram23_run0Rows.map Grid.ofRows
private theorem box27759_9_gram23_run0_eq : (box27759_9_gram22_left.bind (run row27759Orientation.signs 5 0xb395b384b59343919541)) = box27759_9_gram23_run0 := by decide +kernel

private theorem box27759_9_gram23_run : box27759_9_gram22_left.bind (run row27759Orientation.signs 5 0xb395b384b59343919541) = box27759_9_gram23_run0 :=
  box27759_9_gram23_run0_eq

def box27759_9_gram23 : Tree 12 := .close 5 0xb395b384b59343919541
private theorem box27759_9_gram23_checked : box27759_9_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box27759_9_gram23_run (by decide +kernel)

private def box27759_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram22_right.bind (run row27759Orientation.signs 3 0x93b8b3959541))).map Grid.toRows)
private def box27759_9_gram24_run0 : Option (Grid 12) := box27759_9_gram24_run0Rows.map Grid.ofRows
private theorem box27759_9_gram24_run0_eq : (box27759_9_gram22_right.bind (run row27759Orientation.signs 3 0x93b8b3959541)) = box27759_9_gram24_run0 := by decide +kernel

private theorem box27759_9_gram24_run : box27759_9_gram22_right.bind (run row27759Orientation.signs 3 0x93b8b3959541) = box27759_9_gram24_run0 :=
  box27759_9_gram24_run0_eq

def box27759_9_gram24 : Tree 12 := .close 3 0x93b8b3959541
private theorem box27759_9_gram24_checked : box27759_9_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box27759_9_gram24_run (by decide +kernel)

def box27759_9_gram22 : Tree 12 := .split 9 0xb5a885935341954043b85091b481b398b198 1 9 (105743494963169) box27759_9_gram23 box27759_9_gram24
private theorem box27759_9_gram22_checked : box27759_9_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box27759_9_gram22_run box27759_9_gram22_left_eq box27759_9_gram22_right_eq box27759_9_gram23_checked box27759_9_gram24_checked

private def box27759_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram21_right.bind (run row27759Orientation.signs 22 0xb5a3b593ba53ba434391b571b4719541534143b8b5a8b398b597b197b187a485719497847584918485938493))).map Grid.toRows)
private def box27759_9_gram25_run0 : Option (Grid 12) := box27759_9_gram25_run0Rows.map Grid.ofRows
private theorem box27759_9_gram25_run0_eq : (box27759_9_gram21_right.bind (run row27759Orientation.signs 22 0xb5a3b593ba53ba434391b571b4719541534143b8b5a8b398b597b197b187a485719497847584918485938493)) = box27759_9_gram25_run0 := by decide +kernel

private theorem box27759_9_gram25_run : box27759_9_gram21_right.bind (run row27759Orientation.signs 22 0xb5a3b593ba53ba434391b571b4719541534143b8b5a8b398b597b197b187a485719497847584918485938493) = box27759_9_gram25_run0 :=
  box27759_9_gram25_run0_eq

def box27759_9_gram25 : Tree 12 := .close 22 0xb5a3b593ba53ba434391b571b4719541534143b8b5a8b398b597b197b187a485719497847584918485938493
private theorem box27759_9_gram25_checked : box27759_9_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box27759_9_gram25_run (by decide +kernel)

def box27759_9_gram21 : Tree 12 := .split 11 0xb384b5934391b581b384918485938493b19343919841 8 9 (151256125871433) box27759_9_gram22 box27759_9_gram25
private theorem box27759_9_gram21_checked : box27759_9_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box27759_9_gram21_run box27759_9_gram21_left_eq box27759_9_gram21_right_eq box27759_9_gram22_checked box27759_9_gram25_checked

private theorem box27759_9_gram26_run : box27759_9_gram20_right.bind (run row27759Orientation.signs 0 0x0) = box27759_9_gram20_right :=
  run_from_zero row27759Orientation.signs 0 box27759_9_gram20_right

private def box27759_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram20_right 0 0 8 9 (162505405643904) false).map Grid.toRows)
private def box27759_9_gram26_left : Option (Grid 12) := box27759_9_gram26_leftRows.map Grid.ofRows
private theorem box27759_9_gram26_left_eq : splitChild? row27759Orientation.signs box27759_9_gram20_right 0 0 8 9 (162505405643904) false = box27759_9_gram26_left := by decide +kernel

private def box27759_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram20_right 0 0 8 9 (162505405643904) true).map Grid.toRows)
private def box27759_9_gram26_right : Option (Grid 12) := box27759_9_gram26_rightRows.map Grid.ofRows
private theorem box27759_9_gram26_right_eq : splitChild? row27759Orientation.signs box27759_9_gram20_right 0 0 8 9 (162505405643904) true = box27759_9_gram26_right := by decide +kernel

private def box27759_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram26_left.bind (run row27759Orientation.signs 7 0xa485b5838490a9b8b39885938093))).map Grid.toRows)
private def box27759_9_gram27_run0 : Option (Grid 12) := box27759_9_gram27_run0Rows.map Grid.ofRows
private theorem box27759_9_gram27_run0_eq : (box27759_9_gram26_left.bind (run row27759Orientation.signs 7 0xa485b5838490a9b8b39885938093)) = box27759_9_gram27_run0 := by decide +kernel

private theorem box27759_9_gram27_run : box27759_9_gram26_left.bind (run row27759Orientation.signs 7 0xa485b5838490a9b8b39885938093) = box27759_9_gram27_run0 :=
  box27759_9_gram27_run0_eq

private def box27759_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram27_run0 0 0 1 9 (171449128340233) false).map Grid.toRows)
private def box27759_9_gram27_left : Option (Grid 12) := box27759_9_gram27_leftRows.map Grid.ofRows
private theorem box27759_9_gram27_left_eq : splitChild? row27759Orientation.signs box27759_9_gram27_run0 0 0 1 9 (171449128340233) false = box27759_9_gram27_left := by decide +kernel

private def box27759_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram27_run0 0 0 1 9 (171449128340233) true).map Grid.toRows)
private def box27759_9_gram27_right : Option (Grid 12) := box27759_9_gram27_rightRows.map Grid.ofRows
private theorem box27759_9_gram27_right_eq : splitChild? row27759Orientation.signs box27759_9_gram27_run0 0 0 1 9 (171449128340233) true = box27759_9_gram27_right := by decide +kernel

private def box27759_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram27_left.bind (run row27759Orientation.signs 19 0xa953a94153b9a9b8b5a8ba71a954a154b593a4535341b198a48585938493b193819343919541))).map Grid.toRows)
private def box27759_9_gram28_run0 : Option (Grid 12) := box27759_9_gram28_run0Rows.map Grid.ofRows
private theorem box27759_9_gram28_run0_eq : (box27759_9_gram27_left.bind (run row27759Orientation.signs 19 0xa953a94153b9a9b8b5a8ba71a954a154b593a4535341b198a48585938493b193819343919541)) = box27759_9_gram28_run0 := by decide +kernel

private theorem box27759_9_gram28_run : box27759_9_gram27_left.bind (run row27759Orientation.signs 19 0xa953a94153b9a9b8b5a8ba71a954a154b593a4535341b198a48585938493b193819343919541) = box27759_9_gram28_run0 :=
  box27759_9_gram28_run0_eq

def box27759_9_gram28 : Tree 12 := .close 19 0xa953a94153b9a9b8b5a8ba71a954a154b593a4535341b198a48585938493b193819343919541
private theorem box27759_9_gram28_checked : box27759_9_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box27759_9_gram28_run (by decide +kernel)

private def box27759_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram27_right.bind (run row27759Orientation.signs 17 0xa9b8ba93a9b8ba93a940a043a051a193a941a954a154b593a4535043439195419031))).map Grid.toRows)
private def box27759_9_gram29_run0 : Option (Grid 12) := box27759_9_gram29_run0Rows.map Grid.ofRows
private theorem box27759_9_gram29_run0_eq : (box27759_9_gram27_right.bind (run row27759Orientation.signs 17 0xa9b8ba93a9b8ba93a940a043a051a193a941a954a154b593a4535043439195419031)) = box27759_9_gram29_run0 := by decide +kernel

private theorem box27759_9_gram29_run : box27759_9_gram27_right.bind (run row27759Orientation.signs 17 0xa9b8ba93a9b8ba93a940a043a051a193a941a954a154b593a4535043439195419031) = box27759_9_gram29_run0 :=
  box27759_9_gram29_run0_eq

private def box27759_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram29_run0 0 0 8 9 (140016987361936) false).map Grid.toRows)
private def box27759_9_gram29_left : Option (Grid 12) := box27759_9_gram29_leftRows.map Grid.ofRows
private theorem box27759_9_gram29_left_eq : splitChild? row27759Orientation.signs box27759_9_gram29_run0 0 0 8 9 (140016987361936) false = box27759_9_gram29_left := by decide +kernel

private def box27759_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram29_run0 0 0 8 9 (140016987361936) true).map Grid.toRows)
private def box27759_9_gram29_right : Option (Grid 12) := box27759_9_gram29_rightRows.map Grid.ofRows
private theorem box27759_9_gram29_right_eq : splitChild? row27759Orientation.signs box27759_9_gram29_run0 0 0 8 9 (140016987361936) true = box27759_9_gram29_right := by decide +kernel

private def box27759_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram29_left.bind (run row27759Orientation.signs 6 0xa395a953a940a9b8a0988093))).map Grid.toRows)
private def box27759_9_gram30_run0 : Option (Grid 12) := box27759_9_gram30_run0Rows.map Grid.ofRows
private theorem box27759_9_gram30_run0_eq : (box27759_9_gram29_left.bind (run row27759Orientation.signs 6 0xa395a953a940a9b8a0988093)) = box27759_9_gram30_run0 := by decide +kernel

private theorem box27759_9_gram30_run : box27759_9_gram29_left.bind (run row27759Orientation.signs 6 0xa395a953a940a9b8a0988093) = box27759_9_gram30_run0 :=
  box27759_9_gram30_run0_eq

def box27759_9_gram30 : Tree 12 := .close 6 0xa395a953a940a9b8a0988093
private theorem box27759_9_gram30_checked : box27759_9_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box27759_9_gram30_run (by decide +kernel)

private def box27759_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram29_right.bind (run row27759Orientation.signs 8 0xa395a95353b9a9b8b5a8b398ba938593))).map Grid.toRows)
private def box27759_9_gram31_run0 : Option (Grid 12) := box27759_9_gram31_run0Rows.map Grid.ofRows
private theorem box27759_9_gram31_run0_eq : (box27759_9_gram29_right.bind (run row27759Orientation.signs 8 0xa395a95353b9a9b8b5a8b398ba938593)) = box27759_9_gram31_run0 := by decide +kernel

private theorem box27759_9_gram31_run : box27759_9_gram29_right.bind (run row27759Orientation.signs 8 0xa395a95353b9a9b8b5a8b398ba938593) = box27759_9_gram31_run0 :=
  box27759_9_gram31_run0_eq

def box27759_9_gram31 : Tree 12 := .close 8 0xa395a95353b9a9b8b5a8b398ba938593
private theorem box27759_9_gram31_checked : box27759_9_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box27759_9_gram31_run (by decide +kernel)

def box27759_9_gram29 : Tree 12 := .split 17 0xa9b8ba93a9b8ba93a940a043a051a193a941a954a154b593a4535043439195419031 8 9 (140016987361936) box27759_9_gram30 box27759_9_gram31
private theorem box27759_9_gram29_checked : box27759_9_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box27759_9_gram29_run box27759_9_gram29_left_eq box27759_9_gram29_right_eq box27759_9_gram30_checked box27759_9_gram31_checked

def box27759_9_gram27 : Tree 12 := .split 7 0xa485b5838490a9b8b39885938093 1 9 (171449128340233) box27759_9_gram28 box27759_9_gram29
private theorem box27759_9_gram27_checked : box27759_9_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box27759_9_gram27_run box27759_9_gram27_left_eq box27759_9_gram27_right_eq box27759_9_gram28_checked box27759_9_gram29_checked

private def box27759_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram26_right.bind (run row27759Orientation.signs 22 0xa154a9b8b5a8a798a4859184a193ba73b5818541a9b88497b397b197a987b193ba7397b873b8b39873988593))).map Grid.toRows)
private def box27759_9_gram32_run0 : Option (Grid 12) := box27759_9_gram32_run0Rows.map Grid.ofRows
private theorem box27759_9_gram32_run0_eq : (box27759_9_gram26_right.bind (run row27759Orientation.signs 22 0xa154a9b8b5a8a798a4859184a193ba73b5818541a9b88497b397b197a987b193ba7397b873b8b39873988593)) = box27759_9_gram32_run0 := by decide +kernel

private theorem box27759_9_gram32_run : box27759_9_gram26_right.bind (run row27759Orientation.signs 22 0xa154a9b8b5a8a798a4859184a193ba73b5818541a9b88497b397b197a987b193ba7397b873b8b39873988593) = box27759_9_gram32_run0 :=
  box27759_9_gram32_run0_eq

private def box27759_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram32_run0 0 0 1 9 (172030530559038) false).map Grid.toRows)
private def box27759_9_gram32_left : Option (Grid 12) := box27759_9_gram32_leftRows.map Grid.ofRows
private theorem box27759_9_gram32_left_eq : splitChild? row27759Orientation.signs box27759_9_gram32_run0 0 0 1 9 (172030530559038) false = box27759_9_gram32_left := by decide +kernel

private def box27759_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_9_gram32_run0 0 0 1 9 (172030530559038) true).map Grid.toRows)
private def box27759_9_gram32_right : Option (Grid 12) := box27759_9_gram32_rightRows.map Grid.ofRows
private theorem box27759_9_gram32_right_eq : splitChild? row27759Orientation.signs box27759_9_gram32_run0 0 0 1 9 (172030530559038) true = box27759_9_gram32_right := by decide +kernel

private def box27759_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram32_left.bind (run row27759Orientation.signs 16 0x543153a943a9a9b843b8b4a8ba76a795b395a9757594a4534391a45198419541))).map Grid.toRows)
private def box27759_9_gram33_run0 : Option (Grid 12) := box27759_9_gram33_run0Rows.map Grid.ofRows
private theorem box27759_9_gram33_run0_eq : (box27759_9_gram32_left.bind (run row27759Orientation.signs 16 0x543153a943a9a9b843b8b4a8ba76a795b395a9757594a4534391a45198419541)) = box27759_9_gram33_run0 := by decide +kernel

private theorem box27759_9_gram33_run : box27759_9_gram32_left.bind (run row27759Orientation.signs 16 0x543153a943a9a9b843b8b4a8ba76a795b395a9757594a4534391a45198419541) = box27759_9_gram33_run0 :=
  box27759_9_gram33_run0_eq

def box27759_9_gram33 : Tree 12 := .close 16 0x543153a943a9a9b843b8b4a8ba76a795b395a9757594a4534391a45198419541
private theorem box27759_9_gram33_checked : box27759_9_gram33.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box27759_9_gram33_run (by decide +kernel)

private def box27759_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_9_gram32_right.bind (run row27759Orientation.signs 9 0x53a9a9b8ba93ba73b3a9a953a984a4534391))).map Grid.toRows)
private def box27759_9_gram34_run0 : Option (Grid 12) := box27759_9_gram34_run0Rows.map Grid.ofRows
private theorem box27759_9_gram34_run0_eq : (box27759_9_gram32_right.bind (run row27759Orientation.signs 9 0x53a9a9b8ba93ba73b3a9a953a984a4534391)) = box27759_9_gram34_run0 := by decide +kernel

private theorem box27759_9_gram34_run : box27759_9_gram32_right.bind (run row27759Orientation.signs 9 0x53a9a9b8ba93ba73b3a9a953a984a4534391) = box27759_9_gram34_run0 :=
  box27759_9_gram34_run0_eq

def box27759_9_gram34 : Tree 12 := .close 9 0x53a9a9b8ba93ba73b3a9a953a984a4534391
private theorem box27759_9_gram34_checked : box27759_9_gram34.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box27759_9_gram34_run (by decide +kernel)

def box27759_9_gram32 : Tree 12 := .split 22 0xa154a9b8b5a8a798a4859184a193ba73b5818541a9b88497b397b197a987b193ba7397b873b8b39873988593 1 9 (172030530559038) box27759_9_gram33 box27759_9_gram34
private theorem box27759_9_gram32_checked : box27759_9_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box27759_9_gram32_run box27759_9_gram32_left_eq box27759_9_gram32_right_eq box27759_9_gram33_checked box27759_9_gram34_checked

def box27759_9_gram26 : Tree 12 := .split 0 0x0 8 9 (162505405643904) box27759_9_gram27 box27759_9_gram32
private theorem box27759_9_gram26_checked : box27759_9_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27759_9_gram26_run box27759_9_gram26_left_eq box27759_9_gram26_right_eq box27759_9_gram27_checked box27759_9_gram32_checked

def box27759_9_gram20 : Tree 12 := .split 2 0x91848490 1 9 (135416014472626) box27759_9_gram21 box27759_9_gram26
private theorem box27759_9_gram20_checked : box27759_9_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_9_gram20_run box27759_9_gram20_left_eq box27759_9_gram20_right_eq box27759_9_gram21_checked box27759_9_gram26_checked

def box27759_9_gram0 : Tree 12 := .split 5 0xb38476b2ba8282714390 8 9 (117528569079968) box27759_9_gram1 box27759_9_gram20
private theorem box27759_9_gram0_checked : box27759_9_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_9_start = true :=
  Tree.checkToFrom_split_eq box27759_9_gram0_run box27759_9_gram0_left_eq box27759_9_gram0_right_eq box27759_9_gram1_checked box27759_9_gram20_checked

def box27759_9 : CoherenceTree 12 := .box box27759_9_gram0

theorem box27759_9_checked : box27759_9.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27759_9_gram0)
    box27759_9_start_eq box27759_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
