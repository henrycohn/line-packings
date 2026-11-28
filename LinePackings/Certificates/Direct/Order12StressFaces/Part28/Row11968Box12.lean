module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11968_12_start : Option (Grid 12) := box11968_12_startRows.map Grid.ofRows
private theorem box11968_12_start_eq : (some (angleStart row11968Pattern row11968Cuts (208221114021707, 208590549928640))) = box11968_12_start := by decide +kernel

private def box11968_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_start.bind (run row11968Orientation.signs 16 0xb592b372617021303276b2637263b37276327032603232766173b26376323270))).map Grid.toRows)
private def box11968_12_gram0_run0 : Option (Grid 12) := box11968_12_gram0_run0Rows.map Grid.ofRows
private theorem box11968_12_gram0_run0_eq : (box11968_12_start.bind (run row11968Orientation.signs 16 0xb592b372617021303276b2637263b37276327032603232766173b26376323270)) = box11968_12_gram0_run0 := by decide +kernel

private theorem box11968_12_gram0_run : box11968_12_start.bind (run row11968Orientation.signs 16 0xb592b372617021303276b2637263b37276327032603232766173b26376323270) = box11968_12_gram0_run0 :=
  box11968_12_gram0_run0_eq

private def box11968_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram0_run0 0 0 5 11 (-104167891657318) false).map Grid.toRows)
private def box11968_12_gram0_left : Option (Grid 12) := box11968_12_gram0_leftRows.map Grid.ofRows
private theorem box11968_12_gram0_left_eq : splitChild? row11968Orientation.signs box11968_12_gram0_run0 0 0 5 11 (-104167891657318) false = box11968_12_gram0_left := by decide +kernel

private def box11968_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram0_run0 0 0 5 11 (-104167891657318) true).map Grid.toRows)
private def box11968_12_gram0_right : Option (Grid 12) := box11968_12_gram0_rightRows.map Grid.ofRows
private theorem box11968_12_gram0_right_eq : splitChild? row11968Orientation.signs box11968_12_gram0_run0 0 0 5 11 (-104167891657318) true = box11968_12_gram0_right := by decide +kernel

private def box11968_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram0_left.bind (run row11968Orientation.signs 10 0x7285a37587636372a7b88753653253b853b782b5))).map Grid.toRows)
private def box11968_12_gram1_run0 : Option (Grid 12) := box11968_12_gram1_run0Rows.map Grid.ofRows
private theorem box11968_12_gram1_run0_eq : (box11968_12_gram0_left.bind (run row11968Orientation.signs 10 0x7285a37587636372a7b88753653253b853b782b5)) = box11968_12_gram1_run0 := by decide +kernel

private theorem box11968_12_gram1_run : box11968_12_gram0_left.bind (run row11968Orientation.signs 10 0x7285a37587636372a7b88753653253b853b782b5) = box11968_12_gram1_run0 :=
  box11968_12_gram1_run0_eq

private def box11968_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram1_run0 0 0 5 6 (105561405771651) false).map Grid.toRows)
private def box11968_12_gram1_left : Option (Grid 12) := box11968_12_gram1_leftRows.map Grid.ofRows
private theorem box11968_12_gram1_left_eq : splitChild? row11968Orientation.signs box11968_12_gram1_run0 0 0 5 6 (105561405771651) false = box11968_12_gram1_left := by decide +kernel

private def box11968_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram1_run0 0 0 5 6 (105561405771651) true).map Grid.toRows)
private def box11968_12_gram1_right : Option (Grid 12) := box11968_12_gram1_rightRows.map Grid.ofRows
private theorem box11968_12_gram1_right_eq : splitChild? row11968Orientation.signs box11968_12_gram1_run0 0 0 5 6 (105561405771651) true = box11968_12_gram1_right := by decide +kernel

private def box11968_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram1_left.bind (run row11968Orientation.signs 32 0x91a49172a132713297212130a3b821979286a2b572853285a97597658265978382738763b263a253637291729732763265326398b596958672853285936582659783827387636372))).map Grid.toRows)
private def box11968_12_gram2_run0 : Option (Grid 12) := box11968_12_gram2_run0Rows.map Grid.ofRows
private theorem box11968_12_gram2_run0_eq : (box11968_12_gram1_left.bind (run row11968Orientation.signs 32 0x91a49172a132713297212130a3b821979286a2b572853285a97597658265978382738763b263a253637291729732763265326398b596958672853285936582659783827387636372)) = box11968_12_gram2_run0 := by decide +kernel

private def box11968_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram2_run0.bind (run row11968Orientation.signs 4 0x91a49172a1327132))).map Grid.toRows)
private def box11968_12_gram2_run32 : Option (Grid 12) := box11968_12_gram2_run32Rows.map Grid.ofRows
private theorem box11968_12_gram2_run32_eq : (box11968_12_gram2_run0.bind (run row11968Orientation.signs 4 0x91a49172a1327132)) = box11968_12_gram2_run32 := by decide +kernel

private theorem box11968_12_gram2_run : box11968_12_gram1_left.bind (run row11968Orientation.signs 36 0x91a49172a132713297212130a3b821979286a2b572853285a97597658265978382738763b263a253637291729732763265326398b596958672853285936582659783827387636372) = box11968_12_gram2_run32 :=
  run_from_eq row11968Orientation.signs 32 4 0x91a49172a132713297212130a3b821979286a2b572853285a97597658265978382738763b263a253637291729732763265326398b596958672853285936582659783827387636372 box11968_12_gram2_run0_eq (box11968_12_gram2_run32_eq)

def box11968_12_gram2 : Tree 12 := .close 36 0x91a49172a132713297212130a3b821979286a2b572853285a97597658265978382738763b263a253637291729732763265326398b596958672853285936582659783827387636372
private theorem box11968_12_gram2_checked : box11968_12_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box11968_12_gram2_run (by decide +kernel)

private def box11968_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram1_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_12_gram3_run0 : Option (Grid 12) := box11968_12_gram3_run0Rows.map Grid.ofRows
private theorem box11968_12_gram3_run0_eq : (box11968_12_gram1_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_12_gram3_run0 := by decide +kernel

private theorem box11968_12_gram3_run : box11968_12_gram1_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_12_gram3_run0 :=
  box11968_12_gram3_run0_eq

def box11968_12_gram3 : Tree 12 := .close 1 0xb065
private theorem box11968_12_gram3_checked : box11968_12_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box11968_12_gram3_run (by decide +kernel)

def box11968_12_gram1 : Tree 12 := .split 10 0x7285a37587636372a7b88753653253b853b782b5 5 6 (105561405771651) box11968_12_gram2 box11968_12_gram3
private theorem box11968_12_gram1_checked : box11968_12_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_12_gram1_run box11968_12_gram1_left_eq box11968_12_gram1_right_eq box11968_12_gram2_checked box11968_12_gram3_checked

private theorem box11968_12_gram4_run : box11968_12_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_12_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_12_gram0_right

private def box11968_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram0_right 0 0 5 6 (127666609660591) false).map Grid.toRows)
private def box11968_12_gram4_left : Option (Grid 12) := box11968_12_gram4_leftRows.map Grid.ofRows
private theorem box11968_12_gram4_left_eq : splitChild? row11968Orientation.signs box11968_12_gram0_right 0 0 5 6 (127666609660591) false = box11968_12_gram4_left := by decide +kernel

private def box11968_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram0_right 0 0 5 6 (127666609660591) true).map Grid.toRows)
private def box11968_12_gram4_right : Option (Grid 12) := box11968_12_gram4_rightRows.map Grid.ofRows
private theorem box11968_12_gram4_right_eq : splitChild? row11968Orientation.signs box11968_12_gram0_right 0 0 5 6 (127666609660591) true = box11968_12_gram4_right := by decide +kernel

private def box11968_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram4_left.bind (run row11968Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11968_12_gram5_run0 : Option (Grid 12) := box11968_12_gram5_run0Rows.map Grid.ofRows
private theorem box11968_12_gram5_run0_eq : (box11968_12_gram4_left.bind (run row11968Orientation.signs 1 0x5362)) = box11968_12_gram5_run0 := by decide +kernel

private theorem box11968_12_gram5_run : box11968_12_gram4_left.bind (run row11968Orientation.signs 1 0x5362) = box11968_12_gram5_run0 :=
  box11968_12_gram5_run0_eq

private def box11968_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram5_run0 0 0 5 11 (-65378026570888) false).map Grid.toRows)
private def box11968_12_gram5_left : Option (Grid 12) := box11968_12_gram5_leftRows.map Grid.ofRows
private theorem box11968_12_gram5_left_eq : splitChild? row11968Orientation.signs box11968_12_gram5_run0 0 0 5 11 (-65378026570888) false = box11968_12_gram5_left := by decide +kernel

private def box11968_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram5_run0 0 0 5 11 (-65378026570888) true).map Grid.toRows)
private def box11968_12_gram5_right : Option (Grid 12) := box11968_12_gram5_rightRows.map Grid.ofRows
private theorem box11968_12_gram5_right_eq : splitChild? row11968Orientation.signs box11968_12_gram5_run0 0 0 5 11 (-65378026570888) true = box11968_12_gram5_right := by decide +kernel

private theorem box11968_12_gram6_run : box11968_12_gram5_left.bind (run row11968Orientation.signs 0 0x0) = box11968_12_gram5_left :=
  run_from_zero row11968Orientation.signs 0 box11968_12_gram5_left

private def box11968_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram5_left 0 0 5 6 (91457941989264) false).map Grid.toRows)
private def box11968_12_gram6_left : Option (Grid 12) := box11968_12_gram6_leftRows.map Grid.ofRows
private theorem box11968_12_gram6_left_eq : splitChild? row11968Orientation.signs box11968_12_gram5_left 0 0 5 6 (91457941989264) false = box11968_12_gram6_left := by decide +kernel

private def box11968_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram5_left 0 0 5 6 (91457941989264) true).map Grid.toRows)
private def box11968_12_gram6_right : Option (Grid 12) := box11968_12_gram6_rightRows.map Grid.ofRows
private theorem box11968_12_gram6_right_eq : splitChild? row11968Orientation.signs box11968_12_gram5_left 0 0 5 6 (91457941989264) true = box11968_12_gram6_right := by decide +kernel

private def box11968_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram6_left.bind (run row11968Orientation.signs 4 0x8120826565835362))).map Grid.toRows)
private def box11968_12_gram7_run0 : Option (Grid 12) := box11968_12_gram7_run0Rows.map Grid.ofRows
private theorem box11968_12_gram7_run0_eq : (box11968_12_gram6_left.bind (run row11968Orientation.signs 4 0x8120826565835362)) = box11968_12_gram7_run0 := by decide +kernel

private theorem box11968_12_gram7_run : box11968_12_gram6_left.bind (run row11968Orientation.signs 4 0x8120826565835362) = box11968_12_gram7_run0 :=
  box11968_12_gram7_run0_eq

def box11968_12_gram7 : Tree 12 := .close 4 0x8120826565835362
private theorem box11968_12_gram7_checked : box11968_12_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box11968_12_gram7_run (by decide +kernel)

private def box11968_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram6_right.bind (run row11968Orientation.signs 5 0x93658732958653768265))).map Grid.toRows)
private def box11968_12_gram8_run0 : Option (Grid 12) := box11968_12_gram8_run0Rows.map Grid.ofRows
private theorem box11968_12_gram8_run0_eq : (box11968_12_gram6_right.bind (run row11968Orientation.signs 5 0x93658732958653768265)) = box11968_12_gram8_run0 := by decide +kernel

private theorem box11968_12_gram8_run : box11968_12_gram6_right.bind (run row11968Orientation.signs 5 0x93658732958653768265) = box11968_12_gram8_run0 :=
  box11968_12_gram8_run0_eq

private def box11968_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram8_run0 0 0 5 11 (-84772959114103) false).map Grid.toRows)
private def box11968_12_gram8_left : Option (Grid 12) := box11968_12_gram8_leftRows.map Grid.ofRows
private theorem box11968_12_gram8_left_eq : splitChild? row11968Orientation.signs box11968_12_gram8_run0 0 0 5 11 (-84772959114103) false = box11968_12_gram8_left := by decide +kernel

private def box11968_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram8_run0 0 0 5 11 (-84772959114103) true).map Grid.toRows)
private def box11968_12_gram8_right : Option (Grid 12) := box11968_12_gram8_rightRows.map Grid.ofRows
private theorem box11968_12_gram8_right_eq : splitChild? row11968Orientation.signs box11968_12_gram8_run0 0 0 5 11 (-84772959114103) true = box11968_12_gram8_right := by decide +kernel

private def box11968_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram8_left.bind (run row11968Orientation.signs 27 0x91a4a18381639172a952a271a32161a7a194a9759721976297326132928682736372917292867285a37597838273a7b587b5a6b5a2b5))).map Grid.toRows)
private def box11968_12_gram9_run0 : Option (Grid 12) := box11968_12_gram9_run0Rows.map Grid.ofRows
private theorem box11968_12_gram9_run0_eq : (box11968_12_gram8_left.bind (run row11968Orientation.signs 27 0x91a4a18381639172a952a271a32161a7a194a9759721976297326132928682736372917292867285a37597838273a7b587b5a6b5a2b5)) = box11968_12_gram9_run0 := by decide +kernel

private theorem box11968_12_gram9_run : box11968_12_gram8_left.bind (run row11968Orientation.signs 27 0x91a4a18381639172a952a271a32161a7a194a9759721976297326132928682736372917292867285a37597838273a7b587b5a6b5a2b5) = box11968_12_gram9_run0 :=
  box11968_12_gram9_run0_eq

def box11968_12_gram9 : Tree 12 := .close 27 0x91a4a18381639172a952a271a32161a7a194a9759721976297326132928682736372917292867285a37597838273a7b587b5a6b5a2b5
private theorem box11968_12_gram9_checked : box11968_12_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box11968_12_gram9_run (by decide +kernel)

private def box11968_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram8_right.bind (run row11968Orientation.signs 29 0x312021a7219771a691a4a194a172a952a6326132a271a321a1946372a97597329721a3b792867285827391726172728597838273a7b587b5a2b5))).map Grid.toRows)
private def box11968_12_gram10_run0 : Option (Grid 12) := box11968_12_gram10_run0Rows.map Grid.ofRows
private theorem box11968_12_gram10_run0_eq : (box11968_12_gram8_right.bind (run row11968Orientation.signs 29 0x312021a7219771a691a4a194a172a952a6326132a271a321a1946372a97597329721a3b792867285827391726172728597838273a7b587b5a2b5)) = box11968_12_gram10_run0 := by decide +kernel

private theorem box11968_12_gram10_run : box11968_12_gram8_right.bind (run row11968Orientation.signs 29 0x312021a7219771a691a4a194a172a952a6326132a271a321a1946372a97597329721a3b792867285827391726172728597838273a7b587b5a2b5) = box11968_12_gram10_run0 :=
  box11968_12_gram10_run0_eq

def box11968_12_gram10 : Tree 12 := .close 29 0x312021a7219771a691a4a194a172a952a6326132a271a321a1946372a97597329721a3b792867285827391726172728597838273a7b587b5a2b5
private theorem box11968_12_gram10_checked : box11968_12_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box11968_12_gram10_run (by decide +kernel)

def box11968_12_gram8 : Tree 12 := .split 5 0x93658732958653768265 5 11 (-84772959114103) box11968_12_gram9 box11968_12_gram10
private theorem box11968_12_gram8_checked : box11968_12_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box11968_12_gram8_run box11968_12_gram8_left_eq box11968_12_gram8_right_eq box11968_12_gram9_checked box11968_12_gram10_checked

def box11968_12_gram6 : Tree 12 := .split 0 0x0 5 6 (91457941989264) box11968_12_gram7 box11968_12_gram8
private theorem box11968_12_gram6_checked : box11968_12_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box11968_12_gram6_run box11968_12_gram6_left_eq box11968_12_gram6_right_eq box11968_12_gram7_checked box11968_12_gram8_checked

private def box11968_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram5_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_12_gram11_run0 : Option (Grid 12) := box11968_12_gram11_run0Rows.map Grid.ofRows
private theorem box11968_12_gram11_run0_eq : (box11968_12_gram5_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_12_gram11_run0 := by decide +kernel

private theorem box11968_12_gram11_run : box11968_12_gram5_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_12_gram11_run0 :=
  box11968_12_gram11_run0_eq

def box11968_12_gram11 : Tree 12 := .close 1 0xa7b5
private theorem box11968_12_gram11_checked : box11968_12_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_12_gram11_run (by decide +kernel)

def box11968_12_gram5 : Tree 12 := .split 1 0x5362 5 11 (-65378026570888) box11968_12_gram6 box11968_12_gram11
private theorem box11968_12_gram5_checked : box11968_12_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11968_12_gram5_run box11968_12_gram5_left_eq box11968_12_gram5_right_eq box11968_12_gram6_checked box11968_12_gram11_checked

private def box11968_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram4_right.bind (run row11968Orientation.signs 2 0x5376a765))).map Grid.toRows)
private def box11968_12_gram12_run0 : Option (Grid 12) := box11968_12_gram12_run0Rows.map Grid.ofRows
private theorem box11968_12_gram12_run0_eq : (box11968_12_gram4_right.bind (run row11968Orientation.signs 2 0x5376a765)) = box11968_12_gram12_run0 := by decide +kernel

private theorem box11968_12_gram12_run : box11968_12_gram4_right.bind (run row11968Orientation.signs 2 0x5376a765) = box11968_12_gram12_run0 :=
  box11968_12_gram12_run0_eq

private def box11968_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram12_run0 0 0 5 11 (-65378026570888) false).map Grid.toRows)
private def box11968_12_gram12_left : Option (Grid 12) := box11968_12_gram12_leftRows.map Grid.ofRows
private theorem box11968_12_gram12_left_eq : splitChild? row11968Orientation.signs box11968_12_gram12_run0 0 0 5 11 (-65378026570888) false = box11968_12_gram12_left := by decide +kernel

private def box11968_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram12_run0 0 0 5 11 (-65378026570888) true).map Grid.toRows)
private def box11968_12_gram12_right : Option (Grid 12) := box11968_12_gram12_rightRows.map Grid.ofRows
private theorem box11968_12_gram12_right_eq : splitChild? row11968Orientation.signs box11968_12_gram12_run0 0 0 5 11 (-65378026570888) true = box11968_12_gram12_right := by decide +kernel

private theorem box11968_12_gram13_run : box11968_12_gram12_left.bind (run row11968Orientation.signs 0 0x0) = box11968_12_gram12_left :=
  run_from_zero row11968Orientation.signs 0 box11968_12_gram12_left

private def box11968_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram12_left 0 0 5 6 (151284987394906) false).map Grid.toRows)
private def box11968_12_gram13_left : Option (Grid 12) := box11968_12_gram13_leftRows.map Grid.ofRows
private theorem box11968_12_gram13_left_eq : splitChild? row11968Orientation.signs box11968_12_gram12_left 0 0 5 6 (151284987394906) false = box11968_12_gram13_left := by decide +kernel

private def box11968_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram12_left 0 0 5 6 (151284987394906) true).map Grid.toRows)
private def box11968_12_gram13_right : Option (Grid 12) := box11968_12_gram13_rightRows.map Grid.ofRows
private theorem box11968_12_gram13_right_eq : splitChild? row11968Orientation.signs box11968_12_gram12_left 0 0 5 6 (151284987394906) true = box11968_12_gram13_right := by decide +kernel

private def box11968_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram13_left.bind (run row11968Orientation.signs 10 0xa875a952873295869286a2859765876582655362))).map Grid.toRows)
private def box11968_12_gram14_run0 : Option (Grid 12) := box11968_12_gram14_run0Rows.map Grid.ofRows
private theorem box11968_12_gram14_run0_eq : (box11968_12_gram13_left.bind (run row11968Orientation.signs 10 0xa875a952873295869286a2859765876582655362)) = box11968_12_gram14_run0 := by decide +kernel

private theorem box11968_12_gram14_run : box11968_12_gram13_left.bind (run row11968Orientation.signs 10 0xa875a952873295869286a2859765876582655362) = box11968_12_gram14_run0 :=
  box11968_12_gram14_run0_eq

private def box11968_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram14_run0 0 0 5 11 (-84772959114103) false).map Grid.toRows)
private def box11968_12_gram14_left : Option (Grid 12) := box11968_12_gram14_leftRows.map Grid.ofRows
private theorem box11968_12_gram14_left_eq : splitChild? row11968Orientation.signs box11968_12_gram14_run0 0 0 5 11 (-84772959114103) false = box11968_12_gram14_left := by decide +kernel

private def box11968_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_12_gram14_run0 0 0 5 11 (-84772959114103) true).map Grid.toRows)
private def box11968_12_gram14_right : Option (Grid 12) := box11968_12_gram14_rightRows.map Grid.ofRows
private theorem box11968_12_gram14_right_eq : splitChild? row11968Orientation.signs box11968_12_gram14_run0 0 0 5 11 (-84772959114103) true = box11968_12_gram14_right := by decide +kernel

private def box11968_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram14_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_12_gram15_run0 : Option (Grid 12) := box11968_12_gram15_run0Rows.map Grid.ofRows
private theorem box11968_12_gram15_run0_eq : (box11968_12_gram14_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_12_gram15_run0 := by decide +kernel

private theorem box11968_12_gram15_run : box11968_12_gram14_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_12_gram15_run0 :=
  box11968_12_gram15_run0_eq

def box11968_12_gram15 : Tree 12 := .close 1 0xb065
private theorem box11968_12_gram15_checked : box11968_12_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box11968_12_gram15_run (by decide +kernel)

private def box11968_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram14_right.bind (run row11968Orientation.signs 26 0x917691a461a461a3a18381636372a952a271a32164a961a7a9869785a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5))).map Grid.toRows)
private def box11968_12_gram16_run0 : Option (Grid 12) := box11968_12_gram16_run0Rows.map Grid.ofRows
private theorem box11968_12_gram16_run0_eq : (box11968_12_gram14_right.bind (run row11968Orientation.signs 26 0x917691a461a461a3a18381636372a952a271a32164a961a7a9869785a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5)) = box11968_12_gram16_run0 := by decide +kernel

private theorem box11968_12_gram16_run : box11968_12_gram14_right.bind (run row11968Orientation.signs 26 0x917691a461a461a3a18381636372a952a271a32164a961a7a9869785a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5) = box11968_12_gram16_run0 :=
  box11968_12_gram16_run0_eq

def box11968_12_gram16 : Tree 12 := .close 26 0x917691a461a461a3a18381636372a952a271a32164a961a7a9869785a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5
private theorem box11968_12_gram16_checked : box11968_12_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box11968_12_gram16_run (by decide +kernel)

def box11968_12_gram14 : Tree 12 := .split 10 0xa875a952873295869286a2859765876582655362 5 11 (-84772959114103) box11968_12_gram15 box11968_12_gram16
private theorem box11968_12_gram14_checked : box11968_12_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box11968_12_gram14_run box11968_12_gram14_left_eq box11968_12_gram14_right_eq box11968_12_gram15_checked box11968_12_gram16_checked

private def box11968_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram13_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_12_gram17_run0 : Option (Grid 12) := box11968_12_gram17_run0Rows.map Grid.ofRows
private theorem box11968_12_gram17_run0_eq : (box11968_12_gram13_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_12_gram17_run0 := by decide +kernel

private theorem box11968_12_gram17_run : box11968_12_gram13_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_12_gram17_run0 :=
  box11968_12_gram17_run0_eq

def box11968_12_gram17 : Tree 12 := .close 1 0xb065
private theorem box11968_12_gram17_checked : box11968_12_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box11968_12_gram17_run (by decide +kernel)

def box11968_12_gram13 : Tree 12 := .split 0 0x0 5 6 (151284987394906) box11968_12_gram14 box11968_12_gram17
private theorem box11968_12_gram13_checked : box11968_12_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box11968_12_gram13_run box11968_12_gram13_left_eq box11968_12_gram13_right_eq box11968_12_gram14_checked box11968_12_gram17_checked

private def box11968_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_12_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_12_gram18_run0 : Option (Grid 12) := box11968_12_gram18_run0Rows.map Grid.ofRows
private theorem box11968_12_gram18_run0_eq : (box11968_12_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_12_gram18_run0 := by decide +kernel

private theorem box11968_12_gram18_run : box11968_12_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_12_gram18_run0 :=
  box11968_12_gram18_run0_eq

def box11968_12_gram18 : Tree 12 := .close 1 0xa7b5
private theorem box11968_12_gram18_checked : box11968_12_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box11968_12_gram18_run (by decide +kernel)

def box11968_12_gram12 : Tree 12 := .split 2 0x5376a765 5 11 (-65378026570888) box11968_12_gram13 box11968_12_gram18
private theorem box11968_12_gram12_checked : box11968_12_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box11968_12_gram12_run box11968_12_gram12_left_eq box11968_12_gram12_right_eq box11968_12_gram13_checked box11968_12_gram18_checked

def box11968_12_gram4 : Tree 12 := .split 0 0x0 5 6 (127666609660591) box11968_12_gram5 box11968_12_gram12
private theorem box11968_12_gram4_checked : box11968_12_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_12_gram4_run box11968_12_gram4_left_eq box11968_12_gram4_right_eq box11968_12_gram5_checked box11968_12_gram12_checked

def box11968_12_gram0 : Tree 12 := .split 16 0xb592b372617021303276b2637263b37276327032603232766173b26376323270 5 11 (-104167891657318) box11968_12_gram1 box11968_12_gram4
private theorem box11968_12_gram0_checked : box11968_12_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_12_start = true :=
  Tree.checkToFrom_split_eq box11968_12_gram0_run box11968_12_gram0_left_eq box11968_12_gram0_right_eq box11968_12_gram1_checked box11968_12_gram4_checked

def box11968_12 : CoherenceTree 12 := .box box11968_12_gram0

theorem box11968_12_checked : box11968_12.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11968_12_gram0)
    box11968_12_start_eq box11968_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
