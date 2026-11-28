module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box10544_11_start : Option (Grid 12) := box10544_11_startRows.map Grid.ofRows
private theorem box10544_11_start_eq : (some (angleStart row10544Pattern row10544Cuts (207851678114774, 208221114021707))) = box10544_11_start := by decide +kernel

private def box10544_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_start.bind (run row10544Orientation.signs 20 0x21303210403121304310321021303210213032102130321090314031213085b682b6b26590834391))).map Grid.toRows)
private def box10544_11_gram0_run0 : Option (Grid 12) := box10544_11_gram0_run0Rows.map Grid.ofRows
private theorem box10544_11_gram0_run0_eq : (box10544_11_start.bind (run row10544Orientation.signs 20 0x21303210403121304310321021303210213032102130321090314031213085b682b6b26590834391)) = box10544_11_gram0_run0 := by decide +kernel

private theorem box10544_11_gram0_run : box10544_11_start.bind (run row10544Orientation.signs 20 0x21303210403121304310321021303210213032102130321090314031213085b682b6b26590834391) = box10544_11_gram0_run0 :=
  box10544_11_gram0_run0_eq

private def box10544_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram0_run0 0 0 7 8 (115297836797132) false).map Grid.toRows)
private def box10544_11_gram0_left : Option (Grid 12) := box10544_11_gram0_leftRows.map Grid.ofRows
private theorem box10544_11_gram0_left_eq : splitChild? row10544Orientation.signs box10544_11_gram0_run0 0 0 7 8 (115297836797132) false = box10544_11_gram0_left := by decide +kernel

private def box10544_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram0_run0 0 0 7 8 (115297836797132) true).map Grid.toRows)
private def box10544_11_gram0_right : Option (Grid 12) := box10544_11_gram0_rightRows.map Grid.ofRows
private theorem box10544_11_gram0_right_eq : splitChild? row10544Orientation.signs box10544_11_gram0_run0 0 0 7 8 (115297836797132) true = box10544_11_gram0_right := by decide +kernel

private def box10544_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram0_left.bind (run row10544Orientation.signs 16 0x64988143b043431086b94031431040314310b07340314310b387708340314310))).map Grid.toRows)
private def box10544_11_gram1_run0 : Option (Grid 12) := box10544_11_gram1_run0Rows.map Grid.ofRows
private theorem box10544_11_gram1_run0_eq : (box10544_11_gram0_left.bind (run row10544Orientation.signs 16 0x64988143b043431086b94031431040314310b07340314310b387708340314310)) = box10544_11_gram1_run0 := by decide +kernel

private theorem box10544_11_gram1_run : box10544_11_gram0_left.bind (run row10544Orientation.signs 16 0x64988143b043431086b94031431040314310b07340314310b387708340314310) = box10544_11_gram1_run0 :=
  box10544_11_gram1_run0_eq

private def box10544_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram1_run0 0 0 4 7 (-99065154681647) false).map Grid.toRows)
private def box10544_11_gram1_left : Option (Grid 12) := box10544_11_gram1_leftRows.map Grid.ofRows
private theorem box10544_11_gram1_left_eq : splitChild? row10544Orientation.signs box10544_11_gram1_run0 0 0 4 7 (-99065154681647) false = box10544_11_gram1_left := by decide +kernel

private def box10544_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram1_run0 0 0 4 7 (-99065154681647) true).map Grid.toRows)
private def box10544_11_gram1_right : Option (Grid 12) := box10544_11_gram1_rightRows.map Grid.ofRows
private theorem box10544_11_gram1_right_eq : splitChild? row10544Orientation.signs box10544_11_gram1_run0 0 0 4 7 (-99065154681647) true = box10544_11_gram1_right := by decide +kernel

private def box10544_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram1_left.bind (run row10544Orientation.signs 2 0x74b1b183))).map Grid.toRows)
private def box10544_11_gram2_run0 : Option (Grid 12) := box10544_11_gram2_run0Rows.map Grid.ofRows
private theorem box10544_11_gram2_run0_eq : (box10544_11_gram1_left.bind (run row10544Orientation.signs 2 0x74b1b183)) = box10544_11_gram2_run0 := by decide +kernel

private theorem box10544_11_gram2_run : box10544_11_gram1_left.bind (run row10544Orientation.signs 2 0x74b1b183) = box10544_11_gram2_run0 :=
  box10544_11_gram2_run0_eq

private def box10544_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram2_run0 0 0 7 8 (72460962859947) false).map Grid.toRows)
private def box10544_11_gram2_left : Option (Grid 12) := box10544_11_gram2_leftRows.map Grid.ofRows
private theorem box10544_11_gram2_left_eq : splitChild? row10544Orientation.signs box10544_11_gram2_run0 0 0 7 8 (72460962859947) false = box10544_11_gram2_left := by decide +kernel

private def box10544_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram2_run0 0 0 7 8 (72460962859947) true).map Grid.toRows)
private def box10544_11_gram2_right : Option (Grid 12) := box10544_11_gram2_rightRows.map Grid.ofRows
private theorem box10544_11_gram2_right_eq : splitChild? row10544Orientation.signs box10544_11_gram2_run0 0 0 7 8 (72460962859947) true = box10544_11_gram2_right := by decide +kernel

private def box10544_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram2_left.bind (run row10544Orientation.signs 32 0x807670b460b48694b064b07364b140b1b67161b0b4806498b687b387618760878694618487b3b183b07340b164b061b0b4806498b38760b48694817487b3b183b07374b140b164b0b4806498b38760b48694b17487b3b183b07364b0b387b07470838173))).map Grid.toRows)
private def box10544_11_gram3_run0 : Option (Grid 12) := box10544_11_gram3_run0Rows.map Grid.ofRows
private theorem box10544_11_gram3_run0_eq : (box10544_11_gram2_left.bind (run row10544Orientation.signs 32 0x807670b460b48694b064b07364b140b1b67161b0b4806498b687b387618760878694618487b3b183b07340b164b061b0b4806498b38760b48694817487b3b183b07374b140b164b0b4806498b38760b48694b17487b3b183b07364b0b387b07470838173)) = box10544_11_gram3_run0 := by decide +kernel

private def box10544_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram3_run0.bind (run row10544Orientation.signs 18 0x807670b460b48694b064b07364b140b1b67161b0b4806498b687b3876187608786946184))).map Grid.toRows)
private def box10544_11_gram3_run32 : Option (Grid 12) := box10544_11_gram3_run32Rows.map Grid.ofRows
private theorem box10544_11_gram3_run32_eq : (box10544_11_gram3_run0.bind (run row10544Orientation.signs 18 0x807670b460b48694b064b07364b140b1b67161b0b4806498b687b3876187608786946184)) = box10544_11_gram3_run32 := by decide +kernel

private theorem box10544_11_gram3_run : box10544_11_gram2_left.bind (run row10544Orientation.signs 50 0x807670b460b48694b064b07364b140b1b67161b0b4806498b687b387618760878694618487b3b183b07340b164b061b0b4806498b38760b48694817487b3b183b07374b140b164b0b4806498b38760b48694b17487b3b183b07364b0b387b07470838173) = box10544_11_gram3_run32 :=
  run_from_eq row10544Orientation.signs 32 18 0x807670b460b48694b064b07364b140b1b67161b0b4806498b687b387618760878694618487b3b183b07340b164b061b0b4806498b38760b48694817487b3b183b07374b140b164b0b4806498b38760b48694b17487b3b183b07364b0b387b07470838173 box10544_11_gram3_run0_eq (box10544_11_gram3_run32_eq)

def box10544_11_gram3 : Tree 12 := .close 50 0x807670b460b48694b064b07364b140b1b67161b0b4806498b687b387618760878694618487b3b183b07340b164b061b0b4806498b38760b48694817487b3b183b07374b140b164b0b4806498b38760b48694b17487b3b183b07364b0b387b07470838173
private theorem box10544_11_gram3_checked : box10544_11_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_11_gram3_run (by decide +kernel)

private def box10544_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram2_right.bind (run row10544Orientation.signs 2 0x42b66487))).map Grid.toRows)
private def box10544_11_gram4_run0 : Option (Grid 12) := box10544_11_gram4_run0Rows.map Grid.ofRows
private theorem box10544_11_gram4_run0_eq : (box10544_11_gram2_right.bind (run row10544Orientation.signs 2 0x42b66487)) = box10544_11_gram4_run0 := by decide +kernel

private theorem box10544_11_gram4_run : box10544_11_gram2_right.bind (run row10544Orientation.signs 2 0x42b66487) = box10544_11_gram4_run0 :=
  box10544_11_gram4_run0_eq

private def box10544_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram4_run0 0 0 4 7 (-126994872490455) false).map Grid.toRows)
private def box10544_11_gram4_left : Option (Grid 12) := box10544_11_gram4_leftRows.map Grid.ofRows
private theorem box10544_11_gram4_left_eq : splitChild? row10544Orientation.signs box10544_11_gram4_run0 0 0 4 7 (-126994872490455) false = box10544_11_gram4_left := by decide +kernel

private def box10544_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram4_run0 0 0 4 7 (-126994872490455) true).map Grid.toRows)
private def box10544_11_gram4_right : Option (Grid 12) := box10544_11_gram4_rightRows.map Grid.ofRows
private theorem box10544_11_gram4_right_eq : splitChild? row10544Orientation.signs box10544_11_gram4_run0 0 0 4 7 (-126994872490455) true = box10544_11_gram4_right := by decide +kernel

private def box10544_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram4_left.bind (run row10544Orientation.signs 1 0x8174))).map Grid.toRows)
private def box10544_11_gram5_run0 : Option (Grid 12) := box10544_11_gram5_run0Rows.map Grid.ofRows
private theorem box10544_11_gram5_run0_eq : (box10544_11_gram4_left.bind (run row10544Orientation.signs 1 0x8174)) = box10544_11_gram5_run0 := by decide +kernel

private theorem box10544_11_gram5_run : box10544_11_gram4_left.bind (run row10544Orientation.signs 1 0x8174) = box10544_11_gram5_run0 :=
  box10544_11_gram5_run0_eq

def box10544_11_gram5 : Tree 12 := .close 1 0x8174
private theorem box10544_11_gram5_checked : box10544_11_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_11_gram5_run (by decide +kernel)

private def box10544_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram4_right.bind (run row10544Orientation.signs 31 0x6498869460846498869464988694403143106498869440314310649886944031649886946498869464988694a094a9747183439164988694978491848174))).map Grid.toRows)
private def box10544_11_gram6_run0 : Option (Grid 12) := box10544_11_gram6_run0Rows.map Grid.ofRows
private theorem box10544_11_gram6_run0_eq : (box10544_11_gram4_right.bind (run row10544Orientation.signs 31 0x6498869460846498869464988694403143106498869440314310649886944031649886946498869464988694a094a9747183439164988694978491848174)) = box10544_11_gram6_run0 := by decide +kernel

private theorem box10544_11_gram6_run : box10544_11_gram4_right.bind (run row10544Orientation.signs 31 0x6498869460846498869464988694403143106498869440314310649886944031649886946498869464988694a094a9747183439164988694978491848174) = box10544_11_gram6_run0 :=
  box10544_11_gram6_run0_eq

private def box10544_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram6_run0 0 0 7 8 (93879399828539) false).map Grid.toRows)
private def box10544_11_gram6_left : Option (Grid 12) := box10544_11_gram6_leftRows.map Grid.ofRows
private theorem box10544_11_gram6_left_eq : splitChild? row10544Orientation.signs box10544_11_gram6_run0 0 0 7 8 (93879399828539) false = box10544_11_gram6_left := by decide +kernel

private def box10544_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram6_run0 0 0 7 8 (93879399828539) true).map Grid.toRows)
private def box10544_11_gram6_right : Option (Grid 12) := box10544_11_gram6_rightRows.map Grid.ofRows
private theorem box10544_11_gram6_right_eq : splitChild? row10544Orientation.signs box10544_11_gram6_run0 0 0 7 8 (93879399828539) true = box10544_11_gram6_right := by decide +kernel

private def box10544_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram6_left.bind (run row10544Orientation.signs 32 0x4310409880949062927172616130213072b46184608480a3324064984296a08686949231324021306498429686949271976132406130213064986387429686946084a6749271976140313260613063b872a86498a687b387638743878694618460846130))).map Grid.toRows)
private def box10544_11_gram7_run0 : Option (Grid 12) := box10544_11_gram7_run0Rows.map Grid.ofRows
private theorem box10544_11_gram7_run0_eq : (box10544_11_gram6_left.bind (run row10544Orientation.signs 32 0x4310409880949062927172616130213072b46184608480a3324064984296a08686949231324021306498429686949271976132406130213064986387429686946084a6749271976140313260613063b872a86498a687b387638743878694618460846130)) = box10544_11_gram7_run0 := by decide +kernel

private def box10544_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram7_run0.bind (run row10544Orientation.signs 18 0x4310409880949062927172616130213072b46184608480a3324064984296a08686949231))).map Grid.toRows)
private def box10544_11_gram7_run32 : Option (Grid 12) := box10544_11_gram7_run32Rows.map Grid.ofRows
private theorem box10544_11_gram7_run32_eq : (box10544_11_gram7_run0.bind (run row10544Orientation.signs 18 0x4310409880949062927172616130213072b46184608480a3324064984296a08686949231)) = box10544_11_gram7_run32 := by decide +kernel

private theorem box10544_11_gram7_run : box10544_11_gram6_left.bind (run row10544Orientation.signs 50 0x4310409880949062927172616130213072b46184608480a3324064984296a08686949231324021306498429686949271976132406130213064986387429686946084a6749271976140313260613063b872a86498a687b387638743878694618460846130) = box10544_11_gram7_run32 :=
  run_from_eq row10544Orientation.signs 32 18 0x4310409880949062927172616130213072b46184608480a3324064984296a08686949231324021306498429686949271976132406130213064986387429686946084a6749271976140313260613063b872a86498a687b387638743878694618460846130 box10544_11_gram7_run0_eq (box10544_11_gram7_run32_eq)

def box10544_11_gram7 : Tree 12 := .close 50 0x4310409880949062927172616130213072b46184608480a3324064984296a08686949231324021306498429686949271976132406130213064986387429686946084a6749271976140313260613063b872a86498a687b387638743878694618460846130
private theorem box10544_11_gram7_checked : box10544_11_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box10544_11_gram7_run (by decide +kernel)

private def box10544_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674))).map Grid.toRows)
private def box10544_11_gram8_run0 : Option (Grid 12) := box10544_11_gram8_run0Rows.map Grid.ofRows
private theorem box10544_11_gram8_run0_eq : (box10544_11_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674)) = box10544_11_gram8_run0 := by decide +kernel

private theorem box10544_11_gram8_run : box10544_11_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674) = box10544_11_gram8_run0 :=
  box10544_11_gram8_run0_eq

def box10544_11_gram8 : Tree 12 := .close 3 0x649864878674
private theorem box10544_11_gram8_checked : box10544_11_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_11_gram8_run (by decide +kernel)

def box10544_11_gram6 : Tree 12 := .split 31 0x6498869460846498869464988694403143106498869440314310649886944031649886946498869464988694a094a9747183439164988694978491848174 7 8 (93879399828539) box10544_11_gram7 box10544_11_gram8
private theorem box10544_11_gram6_checked : box10544_11_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_11_gram6_run box10544_11_gram6_left_eq box10544_11_gram6_right_eq box10544_11_gram7_checked box10544_11_gram8_checked

def box10544_11_gram4 : Tree 12 := .split 2 0x42b66487 4 7 (-126994872490455) box10544_11_gram5 box10544_11_gram6
private theorem box10544_11_gram4_checked : box10544_11_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_11_gram4_run box10544_11_gram4_left_eq box10544_11_gram4_right_eq box10544_11_gram5_checked box10544_11_gram6_checked

def box10544_11_gram2 : Tree 12 := .split 2 0x74b1b183 7 8 (72460962859947) box10544_11_gram3 box10544_11_gram4
private theorem box10544_11_gram2_checked : box10544_11_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_11_gram2_run box10544_11_gram2_left_eq box10544_11_gram2_right_eq box10544_11_gram3_checked box10544_11_gram4_checked

private theorem box10544_11_gram9_run : box10544_11_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_11_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_11_gram1_right

private def box10544_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram1_right 0 0 7 8 (72460962859947) false).map Grid.toRows)
private def box10544_11_gram9_left : Option (Grid 12) := box10544_11_gram9_leftRows.map Grid.ofRows
private theorem box10544_11_gram9_left_eq : splitChild? row10544Orientation.signs box10544_11_gram1_right 0 0 7 8 (72460962859947) false = box10544_11_gram9_left := by decide +kernel

private def box10544_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram1_right 0 0 7 8 (72460962859947) true).map Grid.toRows)
private def box10544_11_gram9_right : Option (Grid 12) := box10544_11_gram9_rightRows.map Grid.ofRows
private theorem box10544_11_gram9_right_eq : splitChild? row10544Orientation.signs box10544_11_gram1_right 0 0 7 8 (72460962859947) true = box10544_11_gram9_right := by decide +kernel

private def box10544_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram9_left.bind (run row10544Orientation.signs 32 0x708660b4869464b1b67161b0b480649861b460b48694b183b07340b164b061b0b4806498b387869487b3b183b07340b164b0b38760b487b3b183b073b38770838173))).map Grid.toRows)
private def box10544_11_gram10_run0 : Option (Grid 12) := box10544_11_gram10_run0Rows.map Grid.ofRows
private theorem box10544_11_gram10_run0_eq : (box10544_11_gram9_left.bind (run row10544Orientation.signs 32 0x708660b4869464b1b67161b0b480649861b460b48694b183b07340b164b061b0b4806498b387869487b3b183b07340b164b0b38760b487b3b183b073b38770838173)) = box10544_11_gram10_run0 := by decide +kernel

private def box10544_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram10_run0.bind (run row10544Orientation.signs 1 0x7086))).map Grid.toRows)
private def box10544_11_gram10_run32 : Option (Grid 12) := box10544_11_gram10_run32Rows.map Grid.ofRows
private theorem box10544_11_gram10_run32_eq : (box10544_11_gram10_run0.bind (run row10544Orientation.signs 1 0x7086)) = box10544_11_gram10_run32 := by decide +kernel

private theorem box10544_11_gram10_run : box10544_11_gram9_left.bind (run row10544Orientation.signs 33 0x708660b4869464b1b67161b0b480649861b460b48694b183b07340b164b061b0b4806498b387869487b3b183b07340b164b0b38760b487b3b183b073b38770838173) = box10544_11_gram10_run32 :=
  run_from_eq row10544Orientation.signs 32 1 0x708660b4869464b1b67161b0b480649861b460b48694b183b07340b164b061b0b4806498b387869487b3b183b07340b164b0b38760b487b3b183b073b38770838173 box10544_11_gram10_run0_eq (box10544_11_gram10_run32_eq)

def box10544_11_gram10 : Tree 12 := .close 33 0x708660b4869464b1b67161b0b480649861b460b48694b183b07340b164b061b0b4806498b387869487b3b183b07340b164b0b38760b487b3b183b073b38770838173
private theorem box10544_11_gram10_checked : box10544_11_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box10544_11_gram10_run (by decide +kernel)

private def box10544_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram9_right.bind (run row10544Orientation.signs 2 0x72a8b387))).map Grid.toRows)
private def box10544_11_gram11_run0 : Option (Grid 12) := box10544_11_gram11_run0Rows.map Grid.ofRows
private theorem box10544_11_gram11_run0_eq : (box10544_11_gram9_right.bind (run row10544Orientation.signs 2 0x72a8b387)) = box10544_11_gram11_run0 := by decide +kernel

private theorem box10544_11_gram11_run : box10544_11_gram9_right.bind (run row10544Orientation.signs 2 0x72a8b387) = box10544_11_gram11_run0 :=
  box10544_11_gram11_run0_eq

private def box10544_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram11_run0 0 0 4 7 (-62280562543373) false).map Grid.toRows)
private def box10544_11_gram11_left : Option (Grid 12) := box10544_11_gram11_leftRows.map Grid.ofRows
private theorem box10544_11_gram11_left_eq : splitChild? row10544Orientation.signs box10544_11_gram11_run0 0 0 4 7 (-62280562543373) false = box10544_11_gram11_left := by decide +kernel

private def box10544_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram11_run0 0 0 4 7 (-62280562543373) true).map Grid.toRows)
private def box10544_11_gram11_right : Option (Grid 12) := box10544_11_gram11_rightRows.map Grid.ofRows
private theorem box10544_11_gram11_right_eq : splitChild? row10544Orientation.signs box10544_11_gram11_run0 0 0 4 7 (-62280562543373) true = box10544_11_gram11_right := by decide +kernel

private theorem box10544_11_gram12_run : box10544_11_gram11_left.bind (run row10544Orientation.signs 0 0x0) = box10544_11_gram11_left :=
  run_from_zero row10544Orientation.signs 0 box10544_11_gram11_left

private def box10544_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram11_left 0 0 7 8 (93879399828539) false).map Grid.toRows)
private def box10544_11_gram12_left : Option (Grid 12) := box10544_11_gram12_leftRows.map Grid.ofRows
private theorem box10544_11_gram12_left_eq : splitChild? row10544Orientation.signs box10544_11_gram11_left 0 0 7 8 (93879399828539) false = box10544_11_gram12_left := by decide +kernel

private def box10544_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram11_left 0 0 7 8 (93879399828539) true).map Grid.toRows)
private def box10544_11_gram12_right : Option (Grid 12) := box10544_11_gram12_rightRows.map Grid.ofRows
private theorem box10544_11_gram12_right_eq : splitChild? row10544Orientation.signs box10544_11_gram11_left 0 0 7 8 (93879399828539) true = box10544_11_gram12_right := by decide +kernel

private def box10544_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram12_left.bind (run row10544Orientation.signs 4 0xb073b38770838173))).map Grid.toRows)
private def box10544_11_gram13_run0 : Option (Grid 12) := box10544_11_gram13_run0Rows.map Grid.ofRows
private theorem box10544_11_gram13_run0_eq : (box10544_11_gram12_left.bind (run row10544Orientation.signs 4 0xb073b38770838173)) = box10544_11_gram13_run0 := by decide +kernel

private theorem box10544_11_gram13_run : box10544_11_gram12_left.bind (run row10544Orientation.signs 4 0xb073b38770838173) = box10544_11_gram13_run0 :=
  box10544_11_gram13_run0_eq

private def box10544_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram13_run0 0 0 4 7 (-80672858612510) false).map Grid.toRows)
private def box10544_11_gram13_left : Option (Grid 12) := box10544_11_gram13_leftRows.map Grid.ofRows
private theorem box10544_11_gram13_left_eq : splitChild? row10544Orientation.signs box10544_11_gram13_run0 0 0 4 7 (-80672858612510) false = box10544_11_gram13_left := by decide +kernel

private def box10544_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram13_run0 0 0 4 7 (-80672858612510) true).map Grid.toRows)
private def box10544_11_gram13_right : Option (Grid 12) := box10544_11_gram13_rightRows.map Grid.ofRows
private theorem box10544_11_gram13_right_eq : splitChild? row10544Orientation.signs box10544_11_gram13_run0 0 0 4 7 (-80672858612510) true = box10544_11_gram13_right := by decide +kernel

private def box10544_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram13_left.bind (run row10544Orientation.signs 4 0xba8392719784a874))).map Grid.toRows)
private def box10544_11_gram14_run0 : Option (Grid 12) := box10544_11_gram14_run0Rows.map Grid.ofRows
private theorem box10544_11_gram14_run0_eq : (box10544_11_gram13_left.bind (run row10544Orientation.signs 4 0xba8392719784a874)) = box10544_11_gram14_run0 := by decide +kernel

private theorem box10544_11_gram14_run : box10544_11_gram13_left.bind (run row10544Orientation.signs 4 0xba8392719784a874) = box10544_11_gram14_run0 :=
  box10544_11_gram14_run0_eq

private def box10544_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram14_run0 0 0 7 8 (83170181344243) false).map Grid.toRows)
private def box10544_11_gram14_left : Option (Grid 12) := box10544_11_gram14_leftRows.map Grid.ofRows
private theorem box10544_11_gram14_left_eq : splitChild? row10544Orientation.signs box10544_11_gram14_run0 0 0 7 8 (83170181344243) false = box10544_11_gram14_left := by decide +kernel

private def box10544_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram14_run0 0 0 7 8 (83170181344243) true).map Grid.toRows)
private def box10544_11_gram14_right : Option (Grid 12) := box10544_11_gram14_rightRows.map Grid.ofRows
private theorem box10544_11_gram14_right_eq : splitChild? row10544Orientation.signs box10544_11_gram14_run0 0 0 7 8 (83170181344243) true = box10544_11_gram14_right := by decide +kernel

private def box10544_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram14_left.bind (run row10544Orientation.signs 29 0x90629271976161b072907230713072967096907661b460b461a49084a174b183b0739271403164b06497a687b487b3874387a187729697847083))).map Grid.toRows)
private def box10544_11_gram15_run0 : Option (Grid 12) := box10544_11_gram15_run0Rows.map Grid.ofRows
private theorem box10544_11_gram15_run0_eq : (box10544_11_gram14_left.bind (run row10544Orientation.signs 29 0x90629271976161b072907230713072967096907661b460b461a49084a174b183b0739271403164b06497a687b487b3874387a187729697847083)) = box10544_11_gram15_run0 := by decide +kernel

private theorem box10544_11_gram15_run : box10544_11_gram14_left.bind (run row10544Orientation.signs 29 0x90629271976161b072907230713072967096907661b460b461a49084a174b183b0739271403164b06497a687b487b3874387a187729697847083) = box10544_11_gram15_run0 :=
  box10544_11_gram15_run0_eq

def box10544_11_gram15 : Tree 12 := .close 29 0x90629271976161b072907230713072967096907661b460b461a49084a174b183b0739271403164b06497a687b487b3874387a187729697847083
private theorem box10544_11_gram15_checked : box10544_11_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box10544_11_gram15_run (by decide +kernel)

private def box10544_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram14_right.bind (run row10544Orientation.signs 32 0x64988694649886946498869464988694649886946498869464988694649886946498869464b064988694927140316498869472a3b1837183b0734391a3b7b6a7ba87a687b4876487b387438797849184a8748174))).map Grid.toRows)
private def box10544_11_gram16_run0 : Option (Grid 12) := box10544_11_gram16_run0Rows.map Grid.ofRows
private theorem box10544_11_gram16_run0_eq : (box10544_11_gram14_right.bind (run row10544Orientation.signs 32 0x64988694649886946498869464988694649886946498869464988694649886946498869464b064988694927140316498869472a3b1837183b0734391a3b7b6a7ba87a687b4876487b387438797849184a8748174)) = box10544_11_gram16_run0 := by decide +kernel

private def box10544_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram16_run0.bind (run row10544Orientation.signs 10 0x6498869464988694649886946498869464988694))).map Grid.toRows)
private def box10544_11_gram16_run32 : Option (Grid 12) := box10544_11_gram16_run32Rows.map Grid.ofRows
private theorem box10544_11_gram16_run32_eq : (box10544_11_gram16_run0.bind (run row10544Orientation.signs 10 0x6498869464988694649886946498869464988694)) = box10544_11_gram16_run32 := by decide +kernel

private theorem box10544_11_gram16_run : box10544_11_gram14_right.bind (run row10544Orientation.signs 42 0x64988694649886946498869464988694649886946498869464988694649886946498869464b064988694927140316498869472a3b1837183b0734391a3b7b6a7ba87a687b4876487b387438797849184a8748174) = box10544_11_gram16_run32 :=
  run_from_eq row10544Orientation.signs 32 10 0x64988694649886946498869464988694649886946498869464988694649886946498869464b064988694927140316498869472a3b1837183b0734391a3b7b6a7ba87a687b4876487b387438797849184a8748174 box10544_11_gram16_run0_eq (box10544_11_gram16_run32_eq)

private def box10544_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram16_run32 0 0 4 7 (-89869006647079) false).map Grid.toRows)
private def box10544_11_gram16_left : Option (Grid 12) := box10544_11_gram16_leftRows.map Grid.ofRows
private theorem box10544_11_gram16_left_eq : splitChild? row10544Orientation.signs box10544_11_gram16_run32 0 0 4 7 (-89869006647079) false = box10544_11_gram16_left := by decide +kernel

private def box10544_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram16_run32 0 0 4 7 (-89869006647079) true).map Grid.toRows)
private def box10544_11_gram16_right : Option (Grid 12) := box10544_11_gram16_rightRows.map Grid.ofRows
private theorem box10544_11_gram16_right_eq : splitChild? row10544Orientation.signs box10544_11_gram16_run32 0 0 4 7 (-89869006647079) true = box10544_11_gram16_right := by decide +kernel

private def box10544_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram16_left.bind (run row10544Orientation.signs 25 0x209660b4b0949084b043906292717261403161b06498b6a7ba87b48743877296b98661b460b49784a874a6748674b1746174))).map Grid.toRows)
private def box10544_11_gram17_run0 : Option (Grid 12) := box10544_11_gram17_run0Rows.map Grid.ofRows
private theorem box10544_11_gram17_run0_eq : (box10544_11_gram16_left.bind (run row10544Orientation.signs 25 0x209660b4b0949084b043906292717261403161b06498b6a7ba87b48743877296b98661b460b49784a874a6748674b1746174)) = box10544_11_gram17_run0 := by decide +kernel

private theorem box10544_11_gram17_run : box10544_11_gram16_left.bind (run row10544Orientation.signs 25 0x209660b4b0949084b043906292717261403161b06498b6a7ba87b48743877296b98661b460b49784a874a6748674b1746174) = box10544_11_gram17_run0 :=
  box10544_11_gram17_run0_eq

def box10544_11_gram17 : Tree 12 := .close 25 0x209660b4b0949084b043906292717261403161b06498b6a7ba87b48743877296b98661b460b49784a874a6748674b1746174
private theorem box10544_11_gram17_checked : box10544_11_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box10544_11_gram17_run (by decide +kernel)

private def box10544_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram16_right.bind (run row10544Orientation.signs 11 0x90849062927140312130321021974387729660b49784))).map Grid.toRows)
private def box10544_11_gram18_run0 : Option (Grid 12) := box10544_11_gram18_run0Rows.map Grid.ofRows
private theorem box10544_11_gram18_run0_eq : (box10544_11_gram16_right.bind (run row10544Orientation.signs 11 0x90849062927140312130321021974387729660b49784)) = box10544_11_gram18_run0 := by decide +kernel

private theorem box10544_11_gram18_run : box10544_11_gram16_right.bind (run row10544Orientation.signs 11 0x90849062927140312130321021974387729660b49784) = box10544_11_gram18_run0 :=
  box10544_11_gram18_run0_eq

def box10544_11_gram18 : Tree 12 := .close 11 0x90849062927140312130321021974387729660b49784
private theorem box10544_11_gram18_checked : box10544_11_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box10544_11_gram18_run (by decide +kernel)

def box10544_11_gram16 : Tree 12 := .split 42 0x64988694649886946498869464988694649886946498869464988694649886946498869464b064988694927140316498869472a3b1837183b0734391a3b7b6a7ba87a687b4876487b387438797849184a8748174 4 7 (-89869006647079) box10544_11_gram17 box10544_11_gram18
private theorem box10544_11_gram16_checked : box10544_11_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box10544_11_gram16_run box10544_11_gram16_left_eq box10544_11_gram16_right_eq box10544_11_gram17_checked box10544_11_gram18_checked

def box10544_11_gram14 : Tree 12 := .split 4 0xba8392719784a874 7 8 (83170181344243) box10544_11_gram15 box10544_11_gram16
private theorem box10544_11_gram14_checked : box10544_11_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box10544_11_gram14_run box10544_11_gram14_left_eq box10544_11_gram14_right_eq box10544_11_gram15_checked box10544_11_gram16_checked

private def box10544_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram13_right.bind (run row10544Orientation.signs 20 0x31909384918481439062927143104387729660b49271403172a843b76497b48797849184a8748174))).map Grid.toRows)
private def box10544_11_gram19_run0 : Option (Grid 12) := box10544_11_gram19_run0Rows.map Grid.ofRows
private theorem box10544_11_gram19_run0_eq : (box10544_11_gram13_right.bind (run row10544Orientation.signs 20 0x31909384918481439062927143104387729660b49271403172a843b76497b48797849184a8748174)) = box10544_11_gram19_run0 := by decide +kernel

private theorem box10544_11_gram19_run : box10544_11_gram13_right.bind (run row10544Orientation.signs 20 0x31909384918481439062927143104387729660b49271403172a843b76497b48797849184a8748174) = box10544_11_gram19_run0 :=
  box10544_11_gram19_run0_eq

def box10544_11_gram19 : Tree 12 := .close 20 0x31909384918481439062927143104387729660b49271403172a843b76497b48797849184a8748174
private theorem box10544_11_gram19_checked : box10544_11_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box10544_11_gram19_run (by decide +kernel)

def box10544_11_gram13 : Tree 12 := .split 4 0xb073b38770838173 4 7 (-80672858612510) box10544_11_gram14 box10544_11_gram19
private theorem box10544_11_gram13_checked : box10544_11_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box10544_11_gram13_run box10544_11_gram13_left_eq box10544_11_gram13_right_eq box10544_11_gram14_checked box10544_11_gram19_checked

private def box10544_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram12_right.bind (run row10544Orientation.signs 19 0x64988694649886946498869464988694649886946498869464988694b18372a8a6876487b387))).map Grid.toRows)
private def box10544_11_gram20_run0 : Option (Grid 12) := box10544_11_gram20_run0Rows.map Grid.ofRows
private theorem box10544_11_gram20_run0_eq : (box10544_11_gram12_right.bind (run row10544Orientation.signs 19 0x64988694649886946498869464988694649886946498869464988694b18372a8a6876487b387)) = box10544_11_gram20_run0 := by decide +kernel

private theorem box10544_11_gram20_run : box10544_11_gram12_right.bind (run row10544Orientation.signs 19 0x64988694649886946498869464988694649886946498869464988694b18372a8a6876487b387) = box10544_11_gram20_run0 :=
  box10544_11_gram20_run0_eq

private def box10544_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram20_run0 0 0 4 7 (-80672858612510) false).map Grid.toRows)
private def box10544_11_gram20_left : Option (Grid 12) := box10544_11_gram20_leftRows.map Grid.ofRows
private theorem box10544_11_gram20_left_eq : splitChild? row10544Orientation.signs box10544_11_gram20_run0 0 0 4 7 (-80672858612510) false = box10544_11_gram20_left := by decide +kernel

private def box10544_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram20_run0 0 0 4 7 (-80672858612510) true).map Grid.toRows)
private def box10544_11_gram20_right : Option (Grid 12) := box10544_11_gram20_rightRows.map Grid.ofRows
private theorem box10544_11_gram20_right_eq : splitChild? row10544Orientation.signs box10544_11_gram20_run0 0 0 4 7 (-80672858612510) true = box10544_11_gram20_right := by decide +kernel

private def box10544_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram20_left.bind (run row10544Orientation.signs 32 0x40988094906292717261403161302130431043b96387b98686946184608440313240431063b86498429661a48694b97192714031649842b686947183439164986487978491848674b1748174))).map Grid.toRows)
private def box10544_11_gram21_run0 : Option (Grid 12) := box10544_11_gram21_run0Rows.map Grid.ofRows
private theorem box10544_11_gram21_run0_eq : (box10544_11_gram20_left.bind (run row10544Orientation.signs 32 0x40988094906292717261403161302130431043b96387b98686946184608440313240431063b86498429661a48694b97192714031649842b686947183439164986487978491848674b1748174)) = box10544_11_gram21_run0 := by decide +kernel

private def box10544_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram21_run0.bind (run row10544Orientation.signs 6 0x409880949062927172614031))).map Grid.toRows)
private def box10544_11_gram21_run32 : Option (Grid 12) := box10544_11_gram21_run32Rows.map Grid.ofRows
private theorem box10544_11_gram21_run32_eq : (box10544_11_gram21_run0.bind (run row10544Orientation.signs 6 0x409880949062927172614031)) = box10544_11_gram21_run32 := by decide +kernel

private theorem box10544_11_gram21_run : box10544_11_gram20_left.bind (run row10544Orientation.signs 38 0x40988094906292717261403161302130431043b96387b98686946184608440313240431063b86498429661a48694b97192714031649842b686947183439164986487978491848674b1748174) = box10544_11_gram21_run32 :=
  run_from_eq row10544Orientation.signs 32 6 0x40988094906292717261403161302130431043b96387b98686946184608440313240431063b86498429661a48694b97192714031649842b686947183439164986487978491848674b1748174 box10544_11_gram21_run0_eq (box10544_11_gram21_run32_eq)

def box10544_11_gram21 : Tree 12 := .close 38 0x40988094906292717261403161302130431043b96387b98686946184608440313240431063b86498429661a48694b97192714031649842b686947183439164986487978491848674b1748174
private theorem box10544_11_gram21_checked : box10544_11_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box10544_11_gram21_run (by decide +kernel)

private def box10544_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram20_right.bind (run row10544Orientation.signs 3 0x61a4a1748174))).map Grid.toRows)
private def box10544_11_gram22_run0 : Option (Grid 12) := box10544_11_gram22_run0Rows.map Grid.ofRows
private theorem box10544_11_gram22_run0_eq : (box10544_11_gram20_right.bind (run row10544Orientation.signs 3 0x61a4a1748174)) = box10544_11_gram22_run0 := by decide +kernel

private theorem box10544_11_gram22_run : box10544_11_gram20_right.bind (run row10544Orientation.signs 3 0x61a4a1748174) = box10544_11_gram22_run0 :=
  box10544_11_gram22_run0_eq

private def box10544_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram22_run0 0 0 7 8 (104588618312835) false).map Grid.toRows)
private def box10544_11_gram22_left : Option (Grid 12) := box10544_11_gram22_leftRows.map Grid.ofRows
private theorem box10544_11_gram22_left_eq : splitChild? row10544Orientation.signs box10544_11_gram22_run0 0 0 7 8 (104588618312835) false = box10544_11_gram22_left := by decide +kernel

private def box10544_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram22_run0 0 0 7 8 (104588618312835) true).map Grid.toRows)
private def box10544_11_gram22_right : Option (Grid 12) := box10544_11_gram22_rightRows.map Grid.ofRows
private theorem box10544_11_gram22_right_eq : splitChild? row10544Orientation.signs box10544_11_gram22_run0 0 0 7 8 (104588618312835) true = box10544_11_gram22_right := by decide +kernel

private def box10544_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram22_left.bind (run row10544Orientation.signs 32 0x30877096809470946094908470a3a04390629271a041403164b04310a3b7b6a7ba874387729660b491848174ba83a1837183b073b0439271403172a843b7b487b387a38797849184a87481747083))).map Grid.toRows)
private def box10544_11_gram23_run0 : Option (Grid 12) := box10544_11_gram23_run0Rows.map Grid.ofRows
private theorem box10544_11_gram23_run0_eq : (box10544_11_gram22_left.bind (run row10544Orientation.signs 32 0x30877096809470946094908470a3a04390629271a041403164b04310a3b7b6a7ba874387729660b491848174ba83a1837183b073b0439271403172a843b7b487b387a38797849184a87481747083)) = box10544_11_gram23_run0 := by decide +kernel

private def box10544_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram23_run0.bind (run row10544Orientation.signs 7 0x30877096809470946094908470a3))).map Grid.toRows)
private def box10544_11_gram23_run32 : Option (Grid 12) := box10544_11_gram23_run32Rows.map Grid.ofRows
private theorem box10544_11_gram23_run32_eq : (box10544_11_gram23_run0.bind (run row10544Orientation.signs 7 0x30877096809470946094908470a3)) = box10544_11_gram23_run32 := by decide +kernel

private theorem box10544_11_gram23_run : box10544_11_gram22_left.bind (run row10544Orientation.signs 39 0x30877096809470946094908470a3a04390629271a041403164b04310a3b7b6a7ba874387729660b491848174ba83a1837183b073b0439271403172a843b7b487b387a38797849184a87481747083) = box10544_11_gram23_run32 :=
  run_from_eq row10544Orientation.signs 32 7 0x30877096809470946094908470a3a04390629271a041403164b04310a3b7b6a7ba874387729660b491848174ba83a1837183b073b0439271403172a843b7b487b387a38797849184a87481747083 box10544_11_gram23_run0_eq (box10544_11_gram23_run32_eq)

def box10544_11_gram23 : Tree 12 := .close 39 0x30877096809470946094908470a3a04390629271a041403164b04310a3b7b6a7ba874387729660b491848174ba83a1837183b073b0439271403172a843b7b487b387a38797849184a87481747083
private theorem box10544_11_gram23_checked : box10544_11_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_11_gram23_run (by decide +kernel)

private def box10544_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram22_right.bind (run row10544Orientation.signs 32 0x4098809490629271726140316130431072a8638782b663b4608461744031b2404310649842b6429661b48694b1837183b073b0439271403172a8649843b7b4876487b3879784867481747183))).map Grid.toRows)
private def box10544_11_gram24_run0 : Option (Grid 12) := box10544_11_gram24_run0Rows.map Grid.ofRows
private theorem box10544_11_gram24_run0_eq : (box10544_11_gram22_right.bind (run row10544Orientation.signs 32 0x4098809490629271726140316130431072a8638782b663b4608461744031b2404310649842b6429661b48694b1837183b073b0439271403172a8649843b7b4876487b3879784867481747183)) = box10544_11_gram24_run0 := by decide +kernel

private def box10544_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram24_run0.bind (run row10544Orientation.signs 6 0x409880949062927172614031))).map Grid.toRows)
private def box10544_11_gram24_run32 : Option (Grid 12) := box10544_11_gram24_run32Rows.map Grid.ofRows
private theorem box10544_11_gram24_run32_eq : (box10544_11_gram24_run0.bind (run row10544Orientation.signs 6 0x409880949062927172614031)) = box10544_11_gram24_run32 := by decide +kernel

private theorem box10544_11_gram24_run : box10544_11_gram22_right.bind (run row10544Orientation.signs 38 0x4098809490629271726140316130431072a8638782b663b4608461744031b2404310649842b6429661b48694b1837183b073b0439271403172a8649843b7b4876487b3879784867481747183) = box10544_11_gram24_run32 :=
  run_from_eq row10544Orientation.signs 32 6 0x4098809490629271726140316130431072a8638782b663b4608461744031b2404310649842b6429661b48694b1837183b073b0439271403172a8649843b7b4876487b3879784867481747183 box10544_11_gram24_run0_eq (box10544_11_gram24_run32_eq)

def box10544_11_gram24 : Tree 12 := .close 38 0x4098809490629271726140316130431072a8638782b663b4608461744031b2404310649842b6429661b48694b1837183b073b0439271403172a8649843b7b4876487b3879784867481747183
private theorem box10544_11_gram24_checked : box10544_11_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box10544_11_gram24_run (by decide +kernel)

def box10544_11_gram22 : Tree 12 := .split 3 0x61a4a1748174 7 8 (104588618312835) box10544_11_gram23 box10544_11_gram24
private theorem box10544_11_gram22_checked : box10544_11_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box10544_11_gram22_run box10544_11_gram22_left_eq box10544_11_gram22_right_eq box10544_11_gram23_checked box10544_11_gram24_checked

def box10544_11_gram20 : Tree 12 := .split 19 0x64988694649886946498869464988694649886946498869464988694b18372a8a6876487b387 4 7 (-80672858612510) box10544_11_gram21 box10544_11_gram22
private theorem box10544_11_gram20_checked : box10544_11_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box10544_11_gram20_run box10544_11_gram20_left_eq box10544_11_gram20_right_eq box10544_11_gram21_checked box10544_11_gram22_checked

def box10544_11_gram12 : Tree 12 := .split 0 0x0 7 8 (93879399828539) box10544_11_gram13 box10544_11_gram20
private theorem box10544_11_gram12_checked : box10544_11_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box10544_11_gram12_run box10544_11_gram12_left_eq box10544_11_gram12_right_eq box10544_11_gram13_checked box10544_11_gram20_checked

private def box10544_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram11_right.bind (run row10544Orientation.signs 32 0x706272b1729192702170b240973071304210b0879784918490847084b07480746074748380738143704392b1439140314310649860b491847084b183814343914031431086b992b6918481434391b971403143109184b183b94381434391403143b742a7978491848174))).map Grid.toRows)
private def box10544_11_gram25_run0 : Option (Grid 12) := box10544_11_gram25_run0Rows.map Grid.ofRows
private theorem box10544_11_gram25_run0_eq : (box10544_11_gram11_right.bind (run row10544Orientation.signs 32 0x706272b1729192702170b240973071304210b0879784918490847084b07480746074748380738143704392b1439140314310649860b491847084b183814343914031431086b992b6918481434391b971403143109184b183b94381434391403143b742a7978491848174)) = box10544_11_gram25_run0 := by decide +kernel

private def box10544_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram25_run0.bind (run row10544Orientation.signs 21 0x706272b1729192702170b240973071304210b0879784918490847084b074807460747483807381437043))).map Grid.toRows)
private def box10544_11_gram25_run32 : Option (Grid 12) := box10544_11_gram25_run32Rows.map Grid.ofRows
private theorem box10544_11_gram25_run32_eq : (box10544_11_gram25_run0.bind (run row10544Orientation.signs 21 0x706272b1729192702170b240973071304210b0879784918490847084b074807460747483807381437043)) = box10544_11_gram25_run32 := by decide +kernel

private theorem box10544_11_gram25_run : box10544_11_gram11_right.bind (run row10544Orientation.signs 53 0x706272b1729192702170b240973071304210b0879784918490847084b07480746074748380738143704392b1439140314310649860b491847084b183814343914031431086b992b6918481434391b971403143109184b183b94381434391403143b742a7978491848174) = box10544_11_gram25_run32 :=
  run_from_eq row10544Orientation.signs 32 21 0x706272b1729192702170b240973071304210b0879784918490847084b07480746074748380738143704392b1439140314310649860b491847084b183814343914031431086b992b6918481434391b971403143109184b183b94381434391403143b742a7978491848174 box10544_11_gram25_run0_eq (box10544_11_gram25_run32_eq)

def box10544_11_gram25 : Tree 12 := .close 53 0x706272b1729192702170b240973071304210b0879784918490847084b07480746074748380738143704392b1439140314310649860b491847084b183814343914031431086b992b6918481434391b971403143109184b183b94381434391403143b742a7978491848174
private theorem box10544_11_gram25_checked : box10544_11_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box10544_11_gram25_run (by decide +kernel)

def box10544_11_gram11 : Tree 12 := .split 2 0x72a8b387 4 7 (-62280562543373) box10544_11_gram12 box10544_11_gram25
private theorem box10544_11_gram11_checked : box10544_11_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box10544_11_gram11_run box10544_11_gram11_left_eq box10544_11_gram11_right_eq box10544_11_gram12_checked box10544_11_gram25_checked

def box10544_11_gram9 : Tree 12 := .split 0 0x0 7 8 (72460962859947) box10544_11_gram10 box10544_11_gram11
private theorem box10544_11_gram9_checked : box10544_11_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_11_gram9_run box10544_11_gram9_left_eq box10544_11_gram9_right_eq box10544_11_gram10_checked box10544_11_gram11_checked

def box10544_11_gram1 : Tree 12 := .split 16 0x64988143b043431086b94031431040314310b07340314310b387708340314310 4 7 (-99065154681647) box10544_11_gram2 box10544_11_gram9
private theorem box10544_11_gram1_checked : box10544_11_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_11_gram1_run box10544_11_gram1_left_eq box10544_11_gram1_right_eq box10544_11_gram2_checked box10544_11_gram9_checked

private def box10544_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram0_right.bind (run row10544Orientation.signs 14 0x7183814340314310403143104031431075a864878794403174804310))).map Grid.toRows)
private def box10544_11_gram26_run0 : Option (Grid 12) := box10544_11_gram26_run0Rows.map Grid.ofRows
private theorem box10544_11_gram26_run0_eq : (box10544_11_gram0_right.bind (run row10544Orientation.signs 14 0x7183814340314310403143104031431075a864878794403174804310)) = box10544_11_gram26_run0 := by decide +kernel

private theorem box10544_11_gram26_run : box10544_11_gram0_right.bind (run row10544Orientation.signs 14 0x7183814340314310403143104031431075a864878794403174804310) = box10544_11_gram26_run0 :=
  box10544_11_gram26_run0_eq

private def box10544_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram26_run0 0 0 4 7 (-80012799042871) false).map Grid.toRows)
private def box10544_11_gram26_left : Option (Grid 12) := box10544_11_gram26_leftRows.map Grid.ofRows
private theorem box10544_11_gram26_left_eq : splitChild? row10544Orientation.signs box10544_11_gram26_run0 0 0 4 7 (-80012799042871) false = box10544_11_gram26_left := by decide +kernel

private def box10544_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram26_run0 0 0 4 7 (-80012799042871) true).map Grid.toRows)
private def box10544_11_gram26_right : Option (Grid 12) := box10544_11_gram26_rightRows.map Grid.ofRows
private theorem box10544_11_gram26_right_eq : splitChild? row10544Orientation.signs box10544_11_gram26_run0 0 0 4 7 (-80012799042871) true = box10544_11_gram26_right := by decide +kernel

private def box10544_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram26_left.bind (run row10544Orientation.signs 5 0x84968694649864878674))).map Grid.toRows)
private def box10544_11_gram27_run0 : Option (Grid 12) := box10544_11_gram27_run0Rows.map Grid.ofRows
private theorem box10544_11_gram27_run0_eq : (box10544_11_gram26_left.bind (run row10544Orientation.signs 5 0x84968694649864878674)) = box10544_11_gram27_run0 := by decide +kernel

private theorem box10544_11_gram27_run : box10544_11_gram26_left.bind (run row10544Orientation.signs 5 0x84968694649864878674) = box10544_11_gram27_run0 :=
  box10544_11_gram27_run0_eq

def box10544_11_gram27 : Tree 12 := .close 5 0x84968694649864878674
private theorem box10544_11_gram27_checked : box10544_11_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box10544_11_gram27_run (by decide +kernel)

private def box10544_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram26_right.bind (run row10544Orientation.signs 3 0x649886a78794))).map Grid.toRows)
private def box10544_11_gram28_run0 : Option (Grid 12) := box10544_11_gram28_run0Rows.map Grid.ofRows
private theorem box10544_11_gram28_run0_eq : (box10544_11_gram26_right.bind (run row10544Orientation.signs 3 0x649886a78794)) = box10544_11_gram28_run0 := by decide +kernel

private theorem box10544_11_gram28_run : box10544_11_gram26_right.bind (run row10544Orientation.signs 3 0x649886a78794) = box10544_11_gram28_run0 :=
  box10544_11_gram28_run0_eq

private def box10544_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram28_run0 0 0 4 7 (-52754384723985) false).map Grid.toRows)
private def box10544_11_gram28_left : Option (Grid 12) := box10544_11_gram28_leftRows.map Grid.ofRows
private theorem box10544_11_gram28_left_eq : splitChild? row10544Orientation.signs box10544_11_gram28_run0 0 0 4 7 (-52754384723985) false = box10544_11_gram28_left := by decide +kernel

private def box10544_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_11_gram28_run0 0 0 4 7 (-52754384723985) true).map Grid.toRows)
private def box10544_11_gram28_right : Option (Grid 12) := box10544_11_gram28_rightRows.map Grid.ofRows
private theorem box10544_11_gram28_right_eq : splitChild? row10544Orientation.signs box10544_11_gram28_run0 0 0 4 7 (-52754384723985) true = box10544_11_gram28_right := by decide +kernel

private def box10544_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram28_left.bind (run row10544Orientation.signs 32 0x304143b94098b986869480948073906270919271403143b972a86498b6a78296b98686946084a674906292716498b6a7a6b5ba658694608471837083b94372a8649865a7ba87a6876487b3878794978486748174))).map Grid.toRows)
private def box10544_11_gram29_run0 : Option (Grid 12) := box10544_11_gram29_run0Rows.map Grid.ofRows
private theorem box10544_11_gram29_run0_eq : (box10544_11_gram28_left.bind (run row10544Orientation.signs 32 0x304143b94098b986869480948073906270919271403143b972a86498b6a78296b98686946084a674906292716498b6a7a6b5ba658694608471837083b94372a8649865a7ba87a6876487b3878794978486748174)) = box10544_11_gram29_run0 := by decide +kernel

private def box10544_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram29_run0.bind (run row10544Orientation.signs 10 0x304143b94098b986869480948073906270919271))).map Grid.toRows)
private def box10544_11_gram29_run32 : Option (Grid 12) := box10544_11_gram29_run32Rows.map Grid.ofRows
private theorem box10544_11_gram29_run32_eq : (box10544_11_gram29_run0.bind (run row10544Orientation.signs 10 0x304143b94098b986869480948073906270919271)) = box10544_11_gram29_run32 := by decide +kernel

private theorem box10544_11_gram29_run : box10544_11_gram28_left.bind (run row10544Orientation.signs 42 0x304143b94098b986869480948073906270919271403143b972a86498b6a78296b98686946084a674906292716498b6a7a6b5ba658694608471837083b94372a8649865a7ba87a6876487b3878794978486748174) = box10544_11_gram29_run32 :=
  run_from_eq row10544Orientation.signs 32 10 0x304143b94098b986869480948073906270919271403143b972a86498b6a78296b98686946084a674906292716498b6a7a6b5ba658694608471837083b94372a8649865a7ba87a6876487b3878794978486748174 box10544_11_gram29_run0_eq (box10544_11_gram29_run32_eq)

def box10544_11_gram29 : Tree 12 := .close 42 0x304143b94098b986869480948073906270919271403143b972a86498b6a78296b98686946084a674906292716498b6a7a6b5ba658694608471837083b94372a8649865a7ba87a6876487b3878794978486748174
private theorem box10544_11_gram29_checked : box10544_11_gram29.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box10544_11_gram29_run (by decide +kernel)

private def box10544_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram28_right.bind (run row10544Orientation.signs 32 0x97212170974072a87094718382738143704390624391927170314031324021304310421072a842a781946084917471838273814343914031324021304310421072a881949174718382738143403132404310421042a78194403172a843919174649886a787949784))).map Grid.toRows)
private def box10544_11_gram30_run0 : Option (Grid 12) := box10544_11_gram30_run0Rows.map Grid.ofRows
private theorem box10544_11_gram30_run0_eq : (box10544_11_gram28_right.bind (run row10544Orientation.signs 32 0x97212170974072a87094718382738143704390624391927170314031324021304310421072a842a781946084917471838273814343914031324021304310421072a881949174718382738143403132404310421042a78194403172a843919174649886a787949784)) = box10544_11_gram30_run0 := by decide +kernel

private def box10544_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_11_gram30_run0.bind (run row10544Orientation.signs 20 0x97212170974072a87094718382738143704390624391927170314031324021304310421072a842a7))).map Grid.toRows)
private def box10544_11_gram30_run32 : Option (Grid 12) := box10544_11_gram30_run32Rows.map Grid.ofRows
private theorem box10544_11_gram30_run32_eq : (box10544_11_gram30_run0.bind (run row10544Orientation.signs 20 0x97212170974072a87094718382738143704390624391927170314031324021304310421072a842a7)) = box10544_11_gram30_run32 := by decide +kernel

private theorem box10544_11_gram30_run : box10544_11_gram28_right.bind (run row10544Orientation.signs 52 0x97212170974072a87094718382738143704390624391927170314031324021304310421072a842a781946084917471838273814343914031324021304310421072a881949174718382738143403132404310421042a78194403172a843919174649886a787949784) = box10544_11_gram30_run32 :=
  run_from_eq row10544Orientation.signs 32 20 0x97212170974072a87094718382738143704390624391927170314031324021304310421072a842a781946084917471838273814343914031324021304310421072a881949174718382738143403132404310421042a78194403172a843919174649886a787949784 box10544_11_gram30_run0_eq (box10544_11_gram30_run32_eq)

def box10544_11_gram30 : Tree 12 := .close 52 0x97212170974072a87094718382738143704390624391927170314031324021304310421072a842a781946084917471838273814343914031324021304310421072a881949174718382738143403132404310421042a78194403172a843919174649886a787949784
private theorem box10544_11_gram30_checked : box10544_11_gram30.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box10544_11_gram30_run (by decide +kernel)

def box10544_11_gram28 : Tree 12 := .split 3 0x649886a78794 4 7 (-52754384723985) box10544_11_gram29 box10544_11_gram30
private theorem box10544_11_gram28_checked : box10544_11_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box10544_11_gram28_run box10544_11_gram28_left_eq box10544_11_gram28_right_eq box10544_11_gram29_checked box10544_11_gram30_checked

def box10544_11_gram26 : Tree 12 := .split 14 0x7183814340314310403143104031431075a864878794403174804310 4 7 (-80012799042871) box10544_11_gram27 box10544_11_gram28
private theorem box10544_11_gram26_checked : box10544_11_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_11_gram26_run box10544_11_gram26_left_eq box10544_11_gram26_right_eq box10544_11_gram27_checked box10544_11_gram28_checked

def box10544_11_gram0 : Tree 12 := .split 20 0x21303210403121304310321021303210213032102130321090314031213085b682b6b26590834391 7 8 (115297836797132) box10544_11_gram1 box10544_11_gram26
private theorem box10544_11_gram0_checked : box10544_11_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_11_start = true :=
  Tree.checkToFrom_split_eq box10544_11_gram0_run box10544_11_gram0_left_eq box10544_11_gram0_right_eq box10544_11_gram1_checked box10544_11_gram26_checked

def box10544_11 : CoherenceTree 12 := .box box10544_11_gram0

theorem box10544_11_checked : box10544_11.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box10544_11_gram0)
    box10544_11_start_eq box10544_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
