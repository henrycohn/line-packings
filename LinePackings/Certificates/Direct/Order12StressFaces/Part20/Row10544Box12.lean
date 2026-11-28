module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box10544_12_start : Option (Grid 12) := box10544_12_startRows.map Grid.ofRows
private theorem box10544_12_start_eq : (some (angleStart row10544Pattern row10544Cuts (208221114021707, 208590549928640))) = box10544_12_start := by decide +kernel

private def box10544_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_start.bind (run row10544Orientation.signs 20 0x403121304310321040312130431032104031213043103210709390314031213085b682b690834391))).map Grid.toRows)
private def box10544_12_gram0_run0 : Option (Grid 12) := box10544_12_gram0_run0Rows.map Grid.ofRows
private theorem box10544_12_gram0_run0_eq : (box10544_12_start.bind (run row10544Orientation.signs 20 0x403121304310321040312130431032104031213043103210709390314031213085b682b690834391)) = box10544_12_gram0_run0 := by decide +kernel

private theorem box10544_12_gram0_run : box10544_12_start.bind (run row10544Orientation.signs 20 0x403121304310321040312130431032104031213043103210709390314031213085b682b690834391) = box10544_12_gram0_run0 :=
  box10544_12_gram0_run0_eq

private def box10544_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram0_run0 0 0 7 8 (114848950878295) false).map Grid.toRows)
private def box10544_12_gram0_left : Option (Grid 12) := box10544_12_gram0_leftRows.map Grid.ofRows
private theorem box10544_12_gram0_left_eq : splitChild? row10544Orientation.signs box10544_12_gram0_run0 0 0 7 8 (114848950878295) false = box10544_12_gram0_left := by decide +kernel

private def box10544_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram0_run0 0 0 7 8 (114848950878295) true).map Grid.toRows)
private def box10544_12_gram0_right : Option (Grid 12) := box10544_12_gram0_rightRows.map Grid.ofRows
private theorem box10544_12_gram0_right_eq : splitChild? row10544Orientation.signs box10544_12_gram0_run0 0 0 7 8 (114848950878295) true = box10544_12_gram0_right := by decide +kernel

private def box10544_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram0_left.bind (run row10544Orientation.signs 4 0x64988143431086b9))).map Grid.toRows)
private def box10544_12_gram1_run0 : Option (Grid 12) := box10544_12_gram1_run0Rows.map Grid.ofRows
private theorem box10544_12_gram1_run0_eq : (box10544_12_gram0_left.bind (run row10544Orientation.signs 4 0x64988143431086b9)) = box10544_12_gram1_run0 := by decide +kernel

private theorem box10544_12_gram1_run : box10544_12_gram0_left.bind (run row10544Orientation.signs 4 0x64988143431086b9) = box10544_12_gram1_run0 :=
  box10544_12_gram1_run0_eq

private def box10544_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram1_run0 0 0 4 7 (-98706708897924) false).map Grid.toRows)
private def box10544_12_gram1_left : Option (Grid 12) := box10544_12_gram1_leftRows.map Grid.ofRows
private theorem box10544_12_gram1_left_eq : splitChild? row10544Orientation.signs box10544_12_gram1_run0 0 0 4 7 (-98706708897924) false = box10544_12_gram1_left := by decide +kernel

private def box10544_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram1_run0 0 0 4 7 (-98706708897924) true).map Grid.toRows)
private def box10544_12_gram1_right : Option (Grid 12) := box10544_12_gram1_rightRows.map Grid.ofRows
private theorem box10544_12_gram1_right_eq : splitChild? row10544Orientation.signs box10544_12_gram1_run0 0 0 4 7 (-98706708897924) true = box10544_12_gram1_right := by decide +kernel

private theorem box10544_12_gram2_run : box10544_12_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_12_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_12_gram1_left

private def box10544_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram1_left 0 0 7 8 (72750784192031) false).map Grid.toRows)
private def box10544_12_gram2_left : Option (Grid 12) := box10544_12_gram2_leftRows.map Grid.ofRows
private theorem box10544_12_gram2_left_eq : splitChild? row10544Orientation.signs box10544_12_gram1_left 0 0 7 8 (72750784192031) false = box10544_12_gram2_left := by decide +kernel

private def box10544_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram1_left 0 0 7 8 (72750784192031) true).map Grid.toRows)
private def box10544_12_gram2_right : Option (Grid 12) := box10544_12_gram2_rightRows.map Grid.ofRows
private theorem box10544_12_gram2_right_eq : splitChild? row10544Orientation.signs box10544_12_gram1_left 0 0 7 8 (72750784192031) true = box10544_12_gram2_right := by decide +kernel

private def box10544_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram2_left.bind (run row10544Orientation.signs 32 0x708660b4869464b1b67161b0b4806498b687618761b460b4869487b3b183b07340b164b061b0b4806498b38760b48694817487b3b183b07374b140b164b0b480b38760b487b3b183b073b38770838173))).map Grid.toRows)
private def box10544_12_gram3_run0 : Option (Grid 12) := box10544_12_gram3_run0Rows.map Grid.ofRows
private theorem box10544_12_gram3_run0_eq : (box10544_12_gram2_left.bind (run row10544Orientation.signs 32 0x708660b4869464b1b67161b0b4806498b687618761b460b4869487b3b183b07340b164b061b0b4806498b38760b48694817487b3b183b07374b140b164b0b480b38760b487b3b183b073b38770838173)) = box10544_12_gram3_run0 := by decide +kernel

private def box10544_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram3_run0.bind (run row10544Orientation.signs 8 0x708660b4869464b1b67161b0b4806498))).map Grid.toRows)
private def box10544_12_gram3_run32 : Option (Grid 12) := box10544_12_gram3_run32Rows.map Grid.ofRows
private theorem box10544_12_gram3_run32_eq : (box10544_12_gram3_run0.bind (run row10544Orientation.signs 8 0x708660b4869464b1b67161b0b4806498)) = box10544_12_gram3_run32 := by decide +kernel

private theorem box10544_12_gram3_run : box10544_12_gram2_left.bind (run row10544Orientation.signs 40 0x708660b4869464b1b67161b0b4806498b687618761b460b4869487b3b183b07340b164b061b0b4806498b38760b48694817487b3b183b07374b140b164b0b480b38760b487b3b183b073b38770838173) = box10544_12_gram3_run32 :=
  run_from_eq row10544Orientation.signs 32 8 0x708660b4869464b1b67161b0b4806498b687618761b460b4869487b3b183b07340b164b061b0b4806498b38760b48694817487b3b183b07374b140b164b0b480b38760b487b3b183b073b38770838173 box10544_12_gram3_run0_eq (box10544_12_gram3_run32_eq)

def box10544_12_gram3 : Tree 12 := .close 40 0x708660b4869464b1b67161b0b4806498b687618761b460b4869487b3b183b07340b164b061b0b4806498b38760b48694817487b3b183b07374b140b164b0b480b38760b487b3b183b073b38770838173
private theorem box10544_12_gram3_checked : box10544_12_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_12_gram3_run (by decide +kernel)

private def box10544_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram2_right.bind (run row10544Orientation.signs 1 0x6487))).map Grid.toRows)
private def box10544_12_gram4_run0 : Option (Grid 12) := box10544_12_gram4_run0Rows.map Grid.ofRows
private theorem box10544_12_gram4_run0_eq : (box10544_12_gram2_right.bind (run row10544Orientation.signs 1 0x6487)) = box10544_12_gram4_run0 := by decide +kernel

private theorem box10544_12_gram4_run : box10544_12_gram2_right.bind (run row10544Orientation.signs 1 0x6487) = box10544_12_gram4_run0 :=
  box10544_12_gram4_run0_eq

private def box10544_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram4_run0 0 0 4 7 (-125021265741926) false).map Grid.toRows)
private def box10544_12_gram4_left : Option (Grid 12) := box10544_12_gram4_leftRows.map Grid.ofRows
private theorem box10544_12_gram4_left_eq : splitChild? row10544Orientation.signs box10544_12_gram4_run0 0 0 4 7 (-125021265741926) false = box10544_12_gram4_left := by decide +kernel

private def box10544_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram4_run0 0 0 4 7 (-125021265741926) true).map Grid.toRows)
private def box10544_12_gram4_right : Option (Grid 12) := box10544_12_gram4_rightRows.map Grid.ofRows
private theorem box10544_12_gram4_right_eq : splitChild? row10544Orientation.signs box10544_12_gram4_run0 0 0 4 7 (-125021265741926) true = box10544_12_gram4_right := by decide +kernel

private def box10544_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram4_left.bind (run row10544Orientation.signs 1 0x8174))).map Grid.toRows)
private def box10544_12_gram5_run0 : Option (Grid 12) := box10544_12_gram5_run0Rows.map Grid.ofRows
private theorem box10544_12_gram5_run0_eq : (box10544_12_gram4_left.bind (run row10544Orientation.signs 1 0x8174)) = box10544_12_gram5_run0 := by decide +kernel

private theorem box10544_12_gram5_run : box10544_12_gram4_left.bind (run row10544Orientation.signs 1 0x8174) = box10544_12_gram5_run0 :=
  box10544_12_gram5_run0_eq

def box10544_12_gram5 : Tree 12 := .close 1 0x8174
private theorem box10544_12_gram5_checked : box10544_12_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_12_gram5_run (by decide +kernel)

private def box10544_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram4_right.bind (run row10544Orientation.signs 32 0x649886946498869464988694403143106498869440314310649886944031431064988694403164988694649886946498869464988694718343916498869491848174))).map Grid.toRows)
private def box10544_12_gram6_run0 : Option (Grid 12) := box10544_12_gram6_run0Rows.map Grid.ofRows
private theorem box10544_12_gram6_run0_eq : (box10544_12_gram4_right.bind (run row10544Orientation.signs 32 0x649886946498869464988694403143106498869440314310649886944031431064988694403164988694649886946498869464988694718343916498869491848174)) = box10544_12_gram6_run0 := by decide +kernel

private def box10544_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram6_run0.bind (run row10544Orientation.signs 1 0x6498))).map Grid.toRows)
private def box10544_12_gram6_run32 : Option (Grid 12) := box10544_12_gram6_run32Rows.map Grid.ofRows
private theorem box10544_12_gram6_run32_eq : (box10544_12_gram6_run0.bind (run row10544Orientation.signs 1 0x6498)) = box10544_12_gram6_run32 := by decide +kernel

private theorem box10544_12_gram6_run : box10544_12_gram4_right.bind (run row10544Orientation.signs 33 0x649886946498869464988694403143106498869440314310649886944031431064988694403164988694649886946498869464988694718343916498869491848174) = box10544_12_gram6_run32 :=
  run_from_eq row10544Orientation.signs 32 1 0x649886946498869464988694403143106498869440314310649886944031431064988694403164988694649886946498869464988694718343916498869491848174 box10544_12_gram6_run0_eq (box10544_12_gram6_run32_eq)

private def box10544_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram6_run32 0 0 7 8 (93799867535163) false).map Grid.toRows)
private def box10544_12_gram6_left : Option (Grid 12) := box10544_12_gram6_leftRows.map Grid.ofRows
private theorem box10544_12_gram6_left_eq : splitChild? row10544Orientation.signs box10544_12_gram6_run32 0 0 7 8 (93799867535163) false = box10544_12_gram6_left := by decide +kernel

private def box10544_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram6_run32 0 0 7 8 (93799867535163) true).map Grid.toRows)
private def box10544_12_gram6_right : Option (Grid 12) := box10544_12_gram6_rightRows.map Grid.ofRows
private theorem box10544_12_gram6_right_eq : splitChild? row10544Orientation.signs box10544_12_gram6_run32 0 0 7 8 (93799867535163) true = box10544_12_gram6_right := by decide +kernel

private def box10544_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram6_left.bind (run row10544Orientation.signs 25 0x843043104098809490629271976172616130213063876184608440313260613063b872a86498b38763874387869460849764))).map Grid.toRows)
private def box10544_12_gram7_run0 : Option (Grid 12) := box10544_12_gram7_run0Rows.map Grid.ofRows
private theorem box10544_12_gram7_run0_eq : (box10544_12_gram6_left.bind (run row10544Orientation.signs 25 0x843043104098809490629271976172616130213063876184608440313260613063b872a86498b38763874387869460849764)) = box10544_12_gram7_run0 := by decide +kernel

private theorem box10544_12_gram7_run : box10544_12_gram6_left.bind (run row10544Orientation.signs 25 0x843043104098809490629271976172616130213063876184608440313260613063b872a86498b38763874387869460849764) = box10544_12_gram7_run0 :=
  box10544_12_gram7_run0_eq

def box10544_12_gram7 : Tree 12 := .close 25 0x843043104098809490629271976172616130213063876184608440313260613063b872a86498b38763874387869460849764
private theorem box10544_12_gram7_checked : box10544_12_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box10544_12_gram7_run (by decide +kernel)

private def box10544_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674))).map Grid.toRows)
private def box10544_12_gram8_run0 : Option (Grid 12) := box10544_12_gram8_run0Rows.map Grid.ofRows
private theorem box10544_12_gram8_run0_eq : (box10544_12_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674)) = box10544_12_gram8_run0 := by decide +kernel

private theorem box10544_12_gram8_run : box10544_12_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674) = box10544_12_gram8_run0 :=
  box10544_12_gram8_run0_eq

def box10544_12_gram8 : Tree 12 := .close 3 0x649864878674
private theorem box10544_12_gram8_checked : box10544_12_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_12_gram8_run (by decide +kernel)

def box10544_12_gram6 : Tree 12 := .split 33 0x649886946498869464988694403143106498869440314310649886944031431064988694403164988694649886946498869464988694718343916498869491848174 7 8 (93799867535163) box10544_12_gram7 box10544_12_gram8
private theorem box10544_12_gram6_checked : box10544_12_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_12_gram6_run box10544_12_gram6_left_eq box10544_12_gram6_right_eq box10544_12_gram7_checked box10544_12_gram8_checked

def box10544_12_gram4 : Tree 12 := .split 1 0x6487 4 7 (-125021265741926) box10544_12_gram5 box10544_12_gram6
private theorem box10544_12_gram4_checked : box10544_12_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_12_gram4_run box10544_12_gram4_left_eq box10544_12_gram4_right_eq box10544_12_gram5_checked box10544_12_gram6_checked

def box10544_12_gram2 : Tree 12 := .split 0 0x0 7 8 (72750784192031) box10544_12_gram3 box10544_12_gram4
private theorem box10544_12_gram2_checked : box10544_12_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_12_gram2_run box10544_12_gram2_left_eq box10544_12_gram2_right_eq box10544_12_gram3_checked box10544_12_gram4_checked

private theorem box10544_12_gram9_run : box10544_12_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_12_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_12_gram1_right

private def box10544_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram1_right 0 0 7 8 (72750784192031) false).map Grid.toRows)
private def box10544_12_gram9_left : Option (Grid 12) := box10544_12_gram9_leftRows.map Grid.ofRows
private theorem box10544_12_gram9_left_eq : splitChild? row10544Orientation.signs box10544_12_gram1_right 0 0 7 8 (72750784192031) false = box10544_12_gram9_left := by decide +kernel

private def box10544_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram1_right 0 0 7 8 (72750784192031) true).map Grid.toRows)
private def box10544_12_gram9_right : Option (Grid 12) := box10544_12_gram9_rightRows.map Grid.ofRows
private theorem box10544_12_gram9_right_eq : splitChild? row10544Orientation.signs box10544_12_gram1_right 0 0 7 8 (72750784192031) true = box10544_12_gram9_right := by decide +kernel

private def box10544_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram9_left.bind (run row10544Orientation.signs 32 0x70967086807660b4869497849084748364b140b161b0b48043106498b6878694618487b3b183b07340b164b061b0b4806498b38760b4869487b3b183b07340b164b0b480b38787b3b183b0734391b387918470838173))).map Grid.toRows)
private def box10544_12_gram10_run0 : Option (Grid 12) := box10544_12_gram10_run0Rows.map Grid.ofRows
private theorem box10544_12_gram10_run0_eq : (box10544_12_gram9_left.bind (run row10544Orientation.signs 32 0x70967086807660b4869497849084748364b140b161b0b48043106498b6878694618487b3b183b07340b164b061b0b4806498b38760b4869487b3b183b07340b164b0b480b38787b3b183b0734391b387918470838173)) = box10544_12_gram10_run0 := by decide +kernel

private def box10544_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram10_run0.bind (run row10544Orientation.signs 11 0x70967086807660b4869497849084748364b140b161b0))).map Grid.toRows)
private def box10544_12_gram10_run32 : Option (Grid 12) := box10544_12_gram10_run32Rows.map Grid.ofRows
private theorem box10544_12_gram10_run32_eq : (box10544_12_gram10_run0.bind (run row10544Orientation.signs 11 0x70967086807660b4869497849084748364b140b161b0)) = box10544_12_gram10_run32 := by decide +kernel

private theorem box10544_12_gram10_run : box10544_12_gram9_left.bind (run row10544Orientation.signs 43 0x70967086807660b4869497849084748364b140b161b0b48043106498b6878694618487b3b183b07340b164b061b0b4806498b38760b4869487b3b183b07340b164b0b480b38787b3b183b0734391b387918470838173) = box10544_12_gram10_run32 :=
  run_from_eq row10544Orientation.signs 32 11 0x70967086807660b4869497849084748364b140b161b0b48043106498b6878694618487b3b183b07340b164b061b0b4806498b38760b4869487b3b183b07340b164b0b480b38787b3b183b0734391b387918470838173 box10544_12_gram10_run0_eq (box10544_12_gram10_run32_eq)

def box10544_12_gram10 : Tree 12 := .close 43 0x70967086807660b4869497849084748364b140b161b0b48043106498b6878694618487b3b183b07340b164b061b0b4806498b38760b4869487b3b183b07340b164b0b480b38787b3b183b0734391b387918470838173
private theorem box10544_12_gram10_checked : box10544_12_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box10544_12_gram10_run (by decide +kernel)

private def box10544_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram9_right.bind (run row10544Orientation.signs 1 0xb387))).map Grid.toRows)
private def box10544_12_gram11_run0 : Option (Grid 12) := box10544_12_gram11_run0Rows.map Grid.ofRows
private theorem box10544_12_gram11_run0_eq : (box10544_12_gram9_right.bind (run row10544Orientation.signs 1 0xb387)) = box10544_12_gram11_run0 := by decide +kernel

private theorem box10544_12_gram11_run : box10544_12_gram9_right.bind (run row10544Orientation.signs 1 0xb387) = box10544_12_gram11_run0 :=
  box10544_12_gram11_run0_eq

private def box10544_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram11_run0 0 0 4 7 (-62647435191191) false).map Grid.toRows)
private def box10544_12_gram11_left : Option (Grid 12) := box10544_12_gram11_leftRows.map Grid.ofRows
private theorem box10544_12_gram11_left_eq : splitChild? row10544Orientation.signs box10544_12_gram11_run0 0 0 4 7 (-62647435191191) false = box10544_12_gram11_left := by decide +kernel

private def box10544_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram11_run0 0 0 4 7 (-62647435191191) true).map Grid.toRows)
private def box10544_12_gram11_right : Option (Grid 12) := box10544_12_gram11_rightRows.map Grid.ofRows
private theorem box10544_12_gram11_right_eq : splitChild? row10544Orientation.signs box10544_12_gram11_run0 0 0 4 7 (-62647435191191) true = box10544_12_gram11_right := by decide +kernel

private theorem box10544_12_gram12_run : box10544_12_gram11_left.bind (run row10544Orientation.signs 0 0x0) = box10544_12_gram11_left :=
  run_from_zero row10544Orientation.signs 0 box10544_12_gram11_left

private def box10544_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram11_left 0 0 7 8 (93799867535163) false).map Grid.toRows)
private def box10544_12_gram12_left : Option (Grid 12) := box10544_12_gram12_leftRows.map Grid.ofRows
private theorem box10544_12_gram12_left_eq : splitChild? row10544Orientation.signs box10544_12_gram11_left 0 0 7 8 (93799867535163) false = box10544_12_gram12_left := by decide +kernel

private def box10544_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram11_left 0 0 7 8 (93799867535163) true).map Grid.toRows)
private def box10544_12_gram12_right : Option (Grid 12) := box10544_12_gram12_rightRows.map Grid.ofRows
private theorem box10544_12_gram12_right_eq : splitChild? row10544Orientation.signs box10544_12_gram11_left 0 0 7 8 (93799867535163) true = box10544_12_gram12_right := by decide +kernel

private def box10544_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram12_left.bind (run row10544Orientation.signs 2 0xb3878173))).map Grid.toRows)
private def box10544_12_gram13_run0 : Option (Grid 12) := box10544_12_gram13_run0Rows.map Grid.ofRows
private theorem box10544_12_gram13_run0_eq : (box10544_12_gram12_left.bind (run row10544Orientation.signs 2 0xb3878173)) = box10544_12_gram13_run0 := by decide +kernel

private theorem box10544_12_gram13_run : box10544_12_gram12_left.bind (run row10544Orientation.signs 2 0xb3878173) = box10544_12_gram13_run0 :=
  box10544_12_gram13_run0_eq

private def box10544_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram13_run0 0 0 4 7 (-80677072044558) false).map Grid.toRows)
private def box10544_12_gram13_left : Option (Grid 12) := box10544_12_gram13_leftRows.map Grid.ofRows
private theorem box10544_12_gram13_left_eq : splitChild? row10544Orientation.signs box10544_12_gram13_run0 0 0 4 7 (-80677072044558) false = box10544_12_gram13_left := by decide +kernel

private def box10544_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram13_run0 0 0 4 7 (-80677072044558) true).map Grid.toRows)
private def box10544_12_gram13_right : Option (Grid 12) := box10544_12_gram13_rightRows.map Grid.ofRows
private theorem box10544_12_gram13_right_eq : splitChild? row10544Orientation.signs box10544_12_gram13_run0 0 0 4 7 (-80677072044558) true = box10544_12_gram13_right := by decide +kernel

private def box10544_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram13_left.bind (run row10544Orientation.signs 3 0xba8372a8a874))).map Grid.toRows)
private def box10544_12_gram14_run0 : Option (Grid 12) := box10544_12_gram14_run0Rows.map Grid.ofRows
private theorem box10544_12_gram14_run0_eq : (box10544_12_gram13_left.bind (run row10544Orientation.signs 3 0xba8372a8a874)) = box10544_12_gram14_run0 := by decide +kernel

private theorem box10544_12_gram14_run : box10544_12_gram13_left.bind (run row10544Orientation.signs 3 0xba8372a8a874) = box10544_12_gram14_run0 :=
  box10544_12_gram14_run0_eq

private def box10544_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram14_run0 0 0 7 8 (83275325863597) false).map Grid.toRows)
private def box10544_12_gram14_left : Option (Grid 12) := box10544_12_gram14_leftRows.map Grid.ofRows
private theorem box10544_12_gram14_left_eq : splitChild? row10544Orientation.signs box10544_12_gram14_run0 0 0 7 8 (83275325863597) false = box10544_12_gram14_left := by decide +kernel

private def box10544_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram14_run0 0 0 7 8 (83275325863597) true).map Grid.toRows)
private def box10544_12_gram14_right : Option (Grid 12) := box10544_12_gram14_rightRows.map Grid.ofRows
private theorem box10544_12_gram14_right_eq : splitChild? row10544Orientation.signs box10544_12_gram14_run0 0 0 7 8 (83275325863597) true = box10544_12_gram14_right := by decide +kernel

private def box10544_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram14_left.bind (run row10544Orientation.signs 20 0x90848073906292717290723072967096907660b49084b073927140316497b487b387438797847083))).map Grid.toRows)
private def box10544_12_gram15_run0 : Option (Grid 12) := box10544_12_gram15_run0Rows.map Grid.ofRows
private theorem box10544_12_gram15_run0_eq : (box10544_12_gram14_left.bind (run row10544Orientation.signs 20 0x90848073906292717290723072967096907660b49084b073927140316497b487b387438797847083)) = box10544_12_gram15_run0 := by decide +kernel

private theorem box10544_12_gram15_run : box10544_12_gram14_left.bind (run row10544Orientation.signs 20 0x90848073906292717290723072967096907660b49084b073927140316497b487b387438797847083) = box10544_12_gram15_run0 :=
  box10544_12_gram15_run0_eq

def box10544_12_gram15 : Tree 12 := .close 20 0x90848073906292717290723072967096907660b49084b073927140316497b487b387438797847083
private theorem box10544_12_gram15_checked : box10544_12_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box10544_12_gram15_run (by decide +kernel)

private def box10544_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram14_right.bind (run row10544Orientation.signs 20 0x6498869464988694649886946498869464988694b183b073927172a8a6876487b387a3879784a874))).map Grid.toRows)
private def box10544_12_gram16_run0 : Option (Grid 12) := box10544_12_gram16_run0Rows.map Grid.ofRows
private theorem box10544_12_gram16_run0_eq : (box10544_12_gram14_right.bind (run row10544Orientation.signs 20 0x6498869464988694649886946498869464988694b183b073927172a8a6876487b387a3879784a874)) = box10544_12_gram16_run0 := by decide +kernel

private theorem box10544_12_gram16_run : box10544_12_gram14_right.bind (run row10544Orientation.signs 20 0x6498869464988694649886946498869464988694b183b073927172a8a6876487b387a3879784a874) = box10544_12_gram16_run0 :=
  box10544_12_gram16_run0_eq

private def box10544_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram16_run0 0 0 4 7 (-89691890471241) false).map Grid.toRows)
private def box10544_12_gram16_left : Option (Grid 12) := box10544_12_gram16_leftRows.map Grid.ofRows
private theorem box10544_12_gram16_left_eq : splitChild? row10544Orientation.signs box10544_12_gram16_run0 0 0 4 7 (-89691890471241) false = box10544_12_gram16_left := by decide +kernel

private def box10544_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram16_run0 0 0 4 7 (-89691890471241) true).map Grid.toRows)
private def box10544_12_gram16_right : Option (Grid 12) := box10544_12_gram16_rightRows.map Grid.ofRows
private theorem box10544_12_gram16_right_eq : splitChild? row10544Orientation.signs box10544_12_gram16_run0 0 0 4 7 (-89691890471241) true = box10544_12_gram16_right := by decide +kernel

private def box10544_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram16_left.bind (run row10544Orientation.signs 32 0x90629261923132406130431093a8638742b6429661b460b486949084a974b043927140316498a3b7b6a763a7ba87b48764874387729697849184a874a6748674b17481746174))).map Grid.toRows)
private def box10544_12_gram17_run0 : Option (Grid 12) := box10544_12_gram17_run0Rows.map Grid.ofRows
private theorem box10544_12_gram17_run0_eq : (box10544_12_gram16_left.bind (run row10544Orientation.signs 32 0x90629261923132406130431093a8638742b6429661b460b486949084a974b043927140316498a3b7b6a763a7ba87b48764874387729697849184a874a6748674b17481746174)) = box10544_12_gram17_run0 := by decide +kernel

private def box10544_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram17_run0.bind (run row10544Orientation.signs 3 0x906292619231))).map Grid.toRows)
private def box10544_12_gram17_run32 : Option (Grid 12) := box10544_12_gram17_run32Rows.map Grid.ofRows
private theorem box10544_12_gram17_run32_eq : (box10544_12_gram17_run0.bind (run row10544Orientation.signs 3 0x906292619231)) = box10544_12_gram17_run32 := by decide +kernel

private theorem box10544_12_gram17_run : box10544_12_gram16_left.bind (run row10544Orientation.signs 35 0x90629261923132406130431093a8638742b6429661b460b486949084a974b043927140316498a3b7b6a763a7ba87b48764874387729697849184a874a6748674b17481746174) = box10544_12_gram17_run32 :=
  run_from_eq row10544Orientation.signs 32 3 0x90629261923132406130431093a8638742b6429661b460b486949084a974b043927140316498a3b7b6a763a7ba87b48764874387729697849184a874a6748674b17481746174 box10544_12_gram17_run0_eq (box10544_12_gram17_run32_eq)

def box10544_12_gram17 : Tree 12 := .close 35 0x90629261923132406130431093a8638742b6429661b460b486949084a974b043927140316498a3b7b6a763a7ba87b48764874387729697849184a874a6748674b17481746174
private theorem box10544_12_gram17_checked : box10544_12_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box10544_12_gram17_run (by decide +kernel)

private def box10544_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram16_right.bind (run row10544Orientation.signs 19 0x907660b4b09470949084b043906292714031b9a7b6a7ba87b4874387729660b49784a974a874))).map Grid.toRows)
private def box10544_12_gram18_run0 : Option (Grid 12) := box10544_12_gram18_run0Rows.map Grid.ofRows
private theorem box10544_12_gram18_run0_eq : (box10544_12_gram16_right.bind (run row10544Orientation.signs 19 0x907660b4b09470949084b043906292714031b9a7b6a7ba87b4874387729660b49784a974a874)) = box10544_12_gram18_run0 := by decide +kernel

private theorem box10544_12_gram18_run : box10544_12_gram16_right.bind (run row10544Orientation.signs 19 0x907660b4b09470949084b043906292714031b9a7b6a7ba87b4874387729660b49784a974a874) = box10544_12_gram18_run0 :=
  box10544_12_gram18_run0_eq

def box10544_12_gram18 : Tree 12 := .close 19 0x907660b4b09470949084b043906292714031b9a7b6a7ba87b4874387729660b49784a974a874
private theorem box10544_12_gram18_checked : box10544_12_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box10544_12_gram18_run (by decide +kernel)

def box10544_12_gram16 : Tree 12 := .split 20 0x6498869464988694649886946498869464988694b183b073927172a8a6876487b387a3879784a874 4 7 (-89691890471241) box10544_12_gram17 box10544_12_gram18
private theorem box10544_12_gram16_checked : box10544_12_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box10544_12_gram16_run box10544_12_gram16_left_eq box10544_12_gram16_right_eq box10544_12_gram17_checked box10544_12_gram18_checked

def box10544_12_gram14 : Tree 12 := .split 3 0xba8372a8a874 7 8 (83275325863597) box10544_12_gram15 box10544_12_gram16
private theorem box10544_12_gram14_checked : box10544_12_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box10544_12_gram14_run box10544_12_gram14_left_eq box10544_12_gram14_right_eq box10544_12_gram15_checked box10544_12_gram16_checked

private def box10544_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram13_right.bind (run row10544Orientation.signs 25 0x90629271213032102197729660b4918490848143b043927140314310438772969271403172a843b7b48797849184a8748174))).map Grid.toRows)
private def box10544_12_gram19_run0 : Option (Grid 12) := box10544_12_gram19_run0Rows.map Grid.ofRows
private theorem box10544_12_gram19_run0_eq : (box10544_12_gram13_right.bind (run row10544Orientation.signs 25 0x90629271213032102197729660b4918490848143b043927140314310438772969271403172a843b7b48797849184a8748174)) = box10544_12_gram19_run0 := by decide +kernel

private theorem box10544_12_gram19_run : box10544_12_gram13_right.bind (run row10544Orientation.signs 25 0x90629271213032102197729660b4918490848143b043927140314310438772969271403172a843b7b48797849184a8748174) = box10544_12_gram19_run0 :=
  box10544_12_gram19_run0_eq

def box10544_12_gram19 : Tree 12 := .close 25 0x90629271213032102197729660b4918490848143b043927140314310438772969271403172a843b7b48797849184a8748174
private theorem box10544_12_gram19_checked : box10544_12_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box10544_12_gram19_run (by decide +kernel)

def box10544_12_gram13 : Tree 12 := .split 2 0xb3878173 4 7 (-80677072044558) box10544_12_gram14 box10544_12_gram19
private theorem box10544_12_gram13_checked : box10544_12_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box10544_12_gram13_run box10544_12_gram13_left_eq box10544_12_gram13_right_eq box10544_12_gram14_checked box10544_12_gram19_checked

private def box10544_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram12_right.bind (run row10544Orientation.signs 14 0x649886946498b2658694649865a78694b18375a872a8a6876487b387))).map Grid.toRows)
private def box10544_12_gram20_run0 : Option (Grid 12) := box10544_12_gram20_run0Rows.map Grid.ofRows
private theorem box10544_12_gram20_run0_eq : (box10544_12_gram12_right.bind (run row10544Orientation.signs 14 0x649886946498b2658694649865a78694b18375a872a8a6876487b387)) = box10544_12_gram20_run0 := by decide +kernel

private theorem box10544_12_gram20_run : box10544_12_gram12_right.bind (run row10544Orientation.signs 14 0x649886946498b2658694649865a78694b18375a872a8a6876487b387) = box10544_12_gram20_run0 :=
  box10544_12_gram20_run0_eq

private def box10544_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram20_run0 0 0 4 7 (-80677072044558) false).map Grid.toRows)
private def box10544_12_gram20_left : Option (Grid 12) := box10544_12_gram20_leftRows.map Grid.ofRows
private theorem box10544_12_gram20_left_eq : splitChild? row10544Orientation.signs box10544_12_gram20_run0 0 0 4 7 (-80677072044558) false = box10544_12_gram20_left := by decide +kernel

private def box10544_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram20_run0 0 0 4 7 (-80677072044558) true).map Grid.toRows)
private def box10544_12_gram20_right : Option (Grid 12) := box10544_12_gram20_rightRows.map Grid.ofRows
private theorem box10544_12_gram20_right_eq : splitChild? row10544Orientation.signs box10544_12_gram20_run0 0 0 4 7 (-80677072044558) true = box10544_12_gram20_right := by decide +kernel

private def box10544_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram20_left.bind (run row10544Orientation.signs 32 0x409880949062927172614031613021304310321043b96387b98621b4869461846084b193403163b8b4986498b6874296b9868694b9719271649842b661a486947183439164986487978491848674b1748174))).map Grid.toRows)
private def box10544_12_gram21_run0 : Option (Grid 12) := box10544_12_gram21_run0Rows.map Grid.ofRows
private theorem box10544_12_gram21_run0_eq : (box10544_12_gram20_left.bind (run row10544Orientation.signs 32 0x409880949062927172614031613021304310321043b96387b98621b4869461846084b193403163b8b4986498b6874296b9868694b9719271649842b661a486947183439164986487978491848674b1748174)) = box10544_12_gram21_run0 := by decide +kernel

private def box10544_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram21_run0.bind (run row10544Orientation.signs 9 0x409880949062927172614031613021304310))).map Grid.toRows)
private def box10544_12_gram21_run32 : Option (Grid 12) := box10544_12_gram21_run32Rows.map Grid.ofRows
private theorem box10544_12_gram21_run32_eq : (box10544_12_gram21_run0.bind (run row10544Orientation.signs 9 0x409880949062927172614031613021304310)) = box10544_12_gram21_run32 := by decide +kernel

private theorem box10544_12_gram21_run : box10544_12_gram20_left.bind (run row10544Orientation.signs 41 0x409880949062927172614031613021304310321043b96387b98621b4869461846084b193403163b8b4986498b6874296b9868694b9719271649842b661a486947183439164986487978491848674b1748174) = box10544_12_gram21_run32 :=
  run_from_eq row10544Orientation.signs 32 9 0x409880949062927172614031613021304310321043b96387b98621b4869461846084b193403163b8b4986498b6874296b9868694b9719271649842b661a486947183439164986487978491848674b1748174 box10544_12_gram21_run0_eq (box10544_12_gram21_run32_eq)

def box10544_12_gram21 : Tree 12 := .close 41 0x409880949062927172614031613021304310321043b96387b98621b4869461846084b193403163b8b4986498b6874296b9868694b9719271649842b661a486947183439164986487978491848674b1748174
private theorem box10544_12_gram21_checked : box10544_12_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box10544_12_gram21_run (by decide +kernel)

private def box10544_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram20_right.bind (run row10544Orientation.signs 9 0x6498869464988694649861a48694a1748174))).map Grid.toRows)
private def box10544_12_gram22_run0 : Option (Grid 12) := box10544_12_gram22_run0Rows.map Grid.ofRows
private theorem box10544_12_gram22_run0_eq : (box10544_12_gram20_right.bind (run row10544Orientation.signs 9 0x6498869464988694649861a48694a1748174)) = box10544_12_gram22_run0 := by decide +kernel

private theorem box10544_12_gram22_run : box10544_12_gram20_right.bind (run row10544Orientation.signs 9 0x6498869464988694649861a48694a1748174) = box10544_12_gram22_run0 :=
  box10544_12_gram22_run0_eq

private def box10544_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram22_run0 0 0 7 8 (104324409206729) false).map Grid.toRows)
private def box10544_12_gram22_left : Option (Grid 12) := box10544_12_gram22_leftRows.map Grid.ofRows
private theorem box10544_12_gram22_left_eq : splitChild? row10544Orientation.signs box10544_12_gram22_run0 0 0 7 8 (104324409206729) false = box10544_12_gram22_left := by decide +kernel

private def box10544_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram22_run0 0 0 7 8 (104324409206729) true).map Grid.toRows)
private def box10544_12_gram22_right : Option (Grid 12) := box10544_12_gram22_rightRows.map Grid.ofRows
private theorem box10544_12_gram22_right_eq : splitChild? row10544Orientation.signs box10544_12_gram22_run0 0 0 7 8 (104324409206729) true = box10544_12_gram22_right := by decide +kernel

private def box10544_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram22_left.bind (run row10544Orientation.signs 18 0x90629231324043104210938491849084817442a34031431043876084403143b7b487b387))).map Grid.toRows)
private def box10544_12_gram23_run0 : Option (Grid 12) := box10544_12_gram23_run0Rows.map Grid.ofRows
private theorem box10544_12_gram23_run0_eq : (box10544_12_gram22_left.bind (run row10544Orientation.signs 18 0x90629231324043104210938491849084817442a34031431043876084403143b7b487b387)) = box10544_12_gram23_run0 := by decide +kernel

private theorem box10544_12_gram23_run : box10544_12_gram22_left.bind (run row10544Orientation.signs 18 0x90629231324043104210938491849084817442a34031431043876084403143b7b487b387) = box10544_12_gram23_run0 :=
  box10544_12_gram23_run0_eq

def box10544_12_gram23 : Tree 12 := .close 18 0x90629231324043104210938491849084817442a34031431043876084403143b7b487b387
private theorem box10544_12_gram23_checked : box10544_12_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_12_gram23_run (by decide +kernel)

private def box10544_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram22_right.bind (run row10544Orientation.signs 32 0x4098809490629271726140316130213063b46084617432404310649842b6429661b48694b18371839271403172a8649843b7b4876487b38763879784867481747183))).map Grid.toRows)
private def box10544_12_gram24_run0 : Option (Grid 12) := box10544_12_gram24_run0Rows.map Grid.ofRows
private theorem box10544_12_gram24_run0_eq : (box10544_12_gram22_right.bind (run row10544Orientation.signs 32 0x4098809490629271726140316130213063b46084617432404310649842b6429661b48694b18371839271403172a8649843b7b4876487b38763879784867481747183)) = box10544_12_gram24_run0 := by decide +kernel

private def box10544_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram24_run0.bind (run row10544Orientation.signs 1 0x4098))).map Grid.toRows)
private def box10544_12_gram24_run32 : Option (Grid 12) := box10544_12_gram24_run32Rows.map Grid.ofRows
private theorem box10544_12_gram24_run32_eq : (box10544_12_gram24_run0.bind (run row10544Orientation.signs 1 0x4098)) = box10544_12_gram24_run32 := by decide +kernel

private theorem box10544_12_gram24_run : box10544_12_gram22_right.bind (run row10544Orientation.signs 33 0x4098809490629271726140316130213063b46084617432404310649842b6429661b48694b18371839271403172a8649843b7b4876487b38763879784867481747183) = box10544_12_gram24_run32 :=
  run_from_eq row10544Orientation.signs 32 1 0x4098809490629271726140316130213063b46084617432404310649842b6429661b48694b18371839271403172a8649843b7b4876487b38763879784867481747183 box10544_12_gram24_run0_eq (box10544_12_gram24_run32_eq)

def box10544_12_gram24 : Tree 12 := .close 33 0x4098809490629271726140316130213063b46084617432404310649842b6429661b48694b18371839271403172a8649843b7b4876487b38763879784867481747183
private theorem box10544_12_gram24_checked : box10544_12_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box10544_12_gram24_run (by decide +kernel)

def box10544_12_gram22 : Tree 12 := .split 9 0x6498869464988694649861a48694a1748174 7 8 (104324409206729) box10544_12_gram23 box10544_12_gram24
private theorem box10544_12_gram22_checked : box10544_12_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box10544_12_gram22_run box10544_12_gram22_left_eq box10544_12_gram22_right_eq box10544_12_gram23_checked box10544_12_gram24_checked

def box10544_12_gram20 : Tree 12 := .split 14 0x649886946498b2658694649865a78694b18375a872a8a6876487b387 4 7 (-80677072044558) box10544_12_gram21 box10544_12_gram22
private theorem box10544_12_gram20_checked : box10544_12_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box10544_12_gram20_run box10544_12_gram20_left_eq box10544_12_gram20_right_eq box10544_12_gram21_checked box10544_12_gram22_checked

def box10544_12_gram12 : Tree 12 := .split 0 0x0 7 8 (93799867535163) box10544_12_gram13 box10544_12_gram20
private theorem box10544_12_gram12_checked : box10544_12_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box10544_12_gram12_run box10544_12_gram12_left_eq box10544_12_gram12_right_eq box10544_12_gram13_checked box10544_12_gram20_checked

private def box10544_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram11_right.bind (run row10544Orientation.signs 32 0x908480748073704390629231403132404310421060b49384b073b043439140314310649891847084b073814343914031431086b99184b94381434391b971403143109184b18381434391403143b742a791848174))).map Grid.toRows)
private def box10544_12_gram25_run0 : Option (Grid 12) := box10544_12_gram25_run0Rows.map Grid.ofRows
private theorem box10544_12_gram25_run0_eq : (box10544_12_gram11_right.bind (run row10544Orientation.signs 32 0x908480748073704390629231403132404310421060b49384b073b043439140314310649891847084b073814343914031431086b99184b94381434391b971403143109184b18381434391403143b742a791848174)) = box10544_12_gram25_run0 := by decide +kernel

private def box10544_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram25_run0.bind (run row10544Orientation.signs 10 0x9084807480737043906292314031324043104210))).map Grid.toRows)
private def box10544_12_gram25_run32 : Option (Grid 12) := box10544_12_gram25_run32Rows.map Grid.ofRows
private theorem box10544_12_gram25_run32_eq : (box10544_12_gram25_run0.bind (run row10544Orientation.signs 10 0x9084807480737043906292314031324043104210)) = box10544_12_gram25_run32 := by decide +kernel

private theorem box10544_12_gram25_run : box10544_12_gram11_right.bind (run row10544Orientation.signs 42 0x908480748073704390629231403132404310421060b49384b073b043439140314310649891847084b073814343914031431086b99184b94381434391b971403143109184b18381434391403143b742a791848174) = box10544_12_gram25_run32 :=
  run_from_eq row10544Orientation.signs 32 10 0x908480748073704390629231403132404310421060b49384b073b043439140314310649891847084b073814343914031431086b99184b94381434391b971403143109184b18381434391403143b742a791848174 box10544_12_gram25_run0_eq (box10544_12_gram25_run32_eq)

def box10544_12_gram25 : Tree 12 := .close 42 0x908480748073704390629231403132404310421060b49384b073b043439140314310649891847084b073814343914031431086b99184b94381434391b971403143109184b18381434391403143b742a791848174
private theorem box10544_12_gram25_checked : box10544_12_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box10544_12_gram25_run (by decide +kernel)

def box10544_12_gram11 : Tree 12 := .split 1 0xb387 4 7 (-62647435191191) box10544_12_gram12 box10544_12_gram25
private theorem box10544_12_gram11_checked : box10544_12_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box10544_12_gram11_run box10544_12_gram11_left_eq box10544_12_gram11_right_eq box10544_12_gram12_checked box10544_12_gram25_checked

def box10544_12_gram9 : Tree 12 := .split 0 0x0 7 8 (72750784192031) box10544_12_gram10 box10544_12_gram11
private theorem box10544_12_gram9_checked : box10544_12_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_12_gram9_run box10544_12_gram9_left_eq box10544_12_gram9_right_eq box10544_12_gram10_checked box10544_12_gram11_checked

def box10544_12_gram1 : Tree 12 := .split 4 0x64988143431086b9 4 7 (-98706708897924) box10544_12_gram2 box10544_12_gram9
private theorem box10544_12_gram1_checked : box10544_12_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_12_gram1_run box10544_12_gram1_left_eq box10544_12_gram1_right_eq box10544_12_gram2_checked box10544_12_gram9_checked

private def box10544_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram0_right.bind (run row10544Orientation.signs 17 0x71838143431040314310403143104031431075a8649886a764878794403174804310))).map Grid.toRows)
private def box10544_12_gram26_run0 : Option (Grid 12) := box10544_12_gram26_run0Rows.map Grid.ofRows
private theorem box10544_12_gram26_run0_eq : (box10544_12_gram0_right.bind (run row10544Orientation.signs 17 0x71838143431040314310403143104031431075a8649886a764878794403174804310)) = box10544_12_gram26_run0 := by decide +kernel

private theorem box10544_12_gram26_run : box10544_12_gram0_right.bind (run row10544Orientation.signs 17 0x71838143431040314310403143104031431075a8649886a764878794403174804310) = box10544_12_gram26_run0 :=
  box10544_12_gram26_run0_eq

private def box10544_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram26_run0 0 0 4 7 (-80771851497331) false).map Grid.toRows)
private def box10544_12_gram26_left : Option (Grid 12) := box10544_12_gram26_leftRows.map Grid.ofRows
private theorem box10544_12_gram26_left_eq : splitChild? row10544Orientation.signs box10544_12_gram26_run0 0 0 4 7 (-80771851497331) false = box10544_12_gram26_left := by decide +kernel

private def box10544_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram26_run0 0 0 4 7 (-80771851497331) true).map Grid.toRows)
private def box10544_12_gram26_right : Option (Grid 12) := box10544_12_gram26_rightRows.map Grid.ofRows
private theorem box10544_12_gram26_right_eq : splitChild? row10544Orientation.signs box10544_12_gram26_run0 0 0 4 7 (-80771851497331) true = box10544_12_gram26_right := by decide +kernel

private def box10544_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram26_left.bind (run row10544Orientation.signs 5 0x74868694649864878674))).map Grid.toRows)
private def box10544_12_gram27_run0 : Option (Grid 12) := box10544_12_gram27_run0Rows.map Grid.ofRows
private theorem box10544_12_gram27_run0_eq : (box10544_12_gram26_left.bind (run row10544Orientation.signs 5 0x74868694649864878674)) = box10544_12_gram27_run0 := by decide +kernel

private theorem box10544_12_gram27_run : box10544_12_gram26_left.bind (run row10544Orientation.signs 5 0x74868694649864878674) = box10544_12_gram27_run0 :=
  box10544_12_gram27_run0_eq

def box10544_12_gram27 : Tree 12 := .close 5 0x74868694649864878674
private theorem box10544_12_gram27_checked : box10544_12_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box10544_12_gram27_run (by decide +kernel)

private def box10544_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram26_right.bind (run row10544Orientation.signs 6 0xba65649886a765a7a6878794))).map Grid.toRows)
private def box10544_12_gram28_run0 : Option (Grid 12) := box10544_12_gram28_run0Rows.map Grid.ofRows
private theorem box10544_12_gram28_run0_eq : (box10544_12_gram26_right.bind (run row10544Orientation.signs 6 0xba65649886a765a7a6878794)) = box10544_12_gram28_run0 := by decide +kernel

private theorem box10544_12_gram28_run : box10544_12_gram26_right.bind (run row10544Orientation.signs 6 0xba65649886a765a7a6878794) = box10544_12_gram28_run0 :=
  box10544_12_gram28_run0_eq

private def box10544_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram28_run0 0 0 4 7 (-53680006490895) false).map Grid.toRows)
private def box10544_12_gram28_left : Option (Grid 12) := box10544_12_gram28_leftRows.map Grid.ofRows
private theorem box10544_12_gram28_left_eq : splitChild? row10544Orientation.signs box10544_12_gram28_run0 0 0 4 7 (-53680006490895) false = box10544_12_gram28_left := by decide +kernel

private def box10544_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_12_gram28_run0 0 0 4 7 (-53680006490895) true).map Grid.toRows)
private def box10544_12_gram28_right : Option (Grid 12) := box10544_12_gram28_rightRows.map Grid.ofRows
private theorem box10544_12_gram28_right_eq : splitChild? row10544Orientation.signs box10544_12_gram28_run0 0 0 4 7 (-53680006490895) true = box10544_12_gram28_right := by decide +kernel

private def box10544_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram28_left.bind (run row10544Orientation.signs 32 0x431043b94098b986869480948073b9439062709192714031431043b972a86498b6a78296b98686946084a674b94390629271403143b972a86498b6a782b6b986a6b5ba65869460847183b9436498b6a765a7ba87a6876487b3878794978486748174))).map Grid.toRows)
private def box10544_12_gram29_run0 : Option (Grid 12) := box10544_12_gram29_run0Rows.map Grid.ofRows
private theorem box10544_12_gram29_run0_eq : (box10544_12_gram28_left.bind (run row10544Orientation.signs 32 0x431043b94098b986869480948073b9439062709192714031431043b972a86498b6a78296b98686946084a674b94390629271403143b972a86498b6a782b6b986a6b5ba65869460847183b9436498b6a765a7ba87a6876487b3878794978486748174)) = box10544_12_gram29_run0 := by decide +kernel

private def box10544_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram29_run0.bind (run row10544Orientation.signs 17 0x431043b94098b986869480948073b9439062709192714031431043b972a86498b6a7))).map Grid.toRows)
private def box10544_12_gram29_run32 : Option (Grid 12) := box10544_12_gram29_run32Rows.map Grid.ofRows
private theorem box10544_12_gram29_run32_eq : (box10544_12_gram29_run0.bind (run row10544Orientation.signs 17 0x431043b94098b986869480948073b9439062709192714031431043b972a86498b6a7)) = box10544_12_gram29_run32 := by decide +kernel

private theorem box10544_12_gram29_run : box10544_12_gram28_left.bind (run row10544Orientation.signs 49 0x431043b94098b986869480948073b9439062709192714031431043b972a86498b6a78296b98686946084a674b94390629271403143b972a86498b6a782b6b986a6b5ba65869460847183b9436498b6a765a7ba87a6876487b3878794978486748174) = box10544_12_gram29_run32 :=
  run_from_eq row10544Orientation.signs 32 17 0x431043b94098b986869480948073b9439062709192714031431043b972a86498b6a78296b98686946084a674b94390629271403143b972a86498b6a782b6b986a6b5ba65869460847183b9436498b6a765a7ba87a6876487b3878794978486748174 box10544_12_gram29_run0_eq (box10544_12_gram29_run32_eq)

def box10544_12_gram29 : Tree 12 := .close 49 0x431043b94098b986869480948073b9439062709192714031431043b972a86498b6a78296b98686946084a674b94390629271403143b972a86498b6a782b6b986a6b5ba65869460847183b9436498b6a765a7ba87a6876487b3878794978486748174
private theorem box10544_12_gram29_checked : box10544_12_gram29.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box10544_12_gram29_run (by decide +kernel)

private def box10544_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram28_right.bind (run row10544Orientation.signs 32 0x4310409880948073906243917091927190314031213072a8608491747183827381439062439192714031324021304310421072a8649886a7a6b58194608491747183827381434031324043106498b6a786a742a742b6a6b54391403172a8b6a791747183814343919174a6b587949784ba74))).map Grid.toRows)
private def box10544_12_gram30_run0 : Option (Grid 12) := box10544_12_gram30_run0Rows.map Grid.ofRows
private theorem box10544_12_gram30_run0_eq : (box10544_12_gram28_right.bind (run row10544Orientation.signs 32 0x4310409880948073906243917091927190314031213072a8608491747183827381439062439192714031324021304310421072a8649886a7a6b58194608491747183827381434031324043106498b6a786a742a742b6a6b54391403172a8b6a791747183814343919174a6b587949784ba74)) = box10544_12_gram30_run0 := by decide +kernel

private def box10544_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_12_gram30_run0.bind (run row10544Orientation.signs 25 0x4310409880948073906243917091927190314031213072a86084917471838273814390624391927140313240213043104210))).map Grid.toRows)
private def box10544_12_gram30_run32 : Option (Grid 12) := box10544_12_gram30_run32Rows.map Grid.ofRows
private theorem box10544_12_gram30_run32_eq : (box10544_12_gram30_run0.bind (run row10544Orientation.signs 25 0x4310409880948073906243917091927190314031213072a86084917471838273814390624391927140313240213043104210)) = box10544_12_gram30_run32 := by decide +kernel

private theorem box10544_12_gram30_run : box10544_12_gram28_right.bind (run row10544Orientation.signs 57 0x4310409880948073906243917091927190314031213072a8608491747183827381439062439192714031324021304310421072a8649886a7a6b58194608491747183827381434031324043106498b6a786a742a742b6a6b54391403172a8b6a791747183814343919174a6b587949784ba74) = box10544_12_gram30_run32 :=
  run_from_eq row10544Orientation.signs 32 25 0x4310409880948073906243917091927190314031213072a8608491747183827381439062439192714031324021304310421072a8649886a7a6b58194608491747183827381434031324043106498b6a786a742a742b6a6b54391403172a8b6a791747183814343919174a6b587949784ba74 box10544_12_gram30_run0_eq (box10544_12_gram30_run32_eq)

def box10544_12_gram30 : Tree 12 := .close 57 0x4310409880948073906243917091927190314031213072a8608491747183827381439062439192714031324021304310421072a8649886a7a6b58194608491747183827381434031324043106498b6a786a742a742b6a6b54391403172a8b6a791747183814343919174a6b587949784ba74
private theorem box10544_12_gram30_checked : box10544_12_gram30.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box10544_12_gram30_run (by decide +kernel)

def box10544_12_gram28 : Tree 12 := .split 6 0xba65649886a765a7a6878794 4 7 (-53680006490895) box10544_12_gram29 box10544_12_gram30
private theorem box10544_12_gram28_checked : box10544_12_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box10544_12_gram28_run box10544_12_gram28_left_eq box10544_12_gram28_right_eq box10544_12_gram29_checked box10544_12_gram30_checked

def box10544_12_gram26 : Tree 12 := .split 17 0x71838143431040314310403143104031431075a8649886a764878794403174804310 4 7 (-80771851497331) box10544_12_gram27 box10544_12_gram28
private theorem box10544_12_gram26_checked : box10544_12_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_12_gram26_run box10544_12_gram26_left_eq box10544_12_gram26_right_eq box10544_12_gram27_checked box10544_12_gram28_checked

def box10544_12_gram0 : Tree 12 := .split 20 0x403121304310321040312130431032104031213043103210709390314031213085b682b690834391 7 8 (114848950878295) box10544_12_gram1 box10544_12_gram26
private theorem box10544_12_gram0_checked : box10544_12_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_12_start = true :=
  Tree.checkToFrom_split_eq box10544_12_gram0_run box10544_12_gram0_left_eq box10544_12_gram0_right_eq box10544_12_gram1_checked box10544_12_gram26_checked

def box10544_12 : CoherenceTree 12 := .box box10544_12_gram0

theorem box10544_12_checked : box10544_12.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10544_12_gram0)
    box10544_12_start_eq box10544_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
