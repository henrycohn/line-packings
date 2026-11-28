module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11104_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11104_2_start : Option (Grid 12) := box11104_2_startRows.map Grid.ofRows
private theorem box11104_2_start_eq : (some (angleStart row11104Pattern row11104Cuts (204526754952379, 204896190859312))) = box11104_2_start := by decide +kernel

private def box11104_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_start.bind (run row11104Orientation.signs 5 0x321051a4a1972140a7b9))).map Grid.toRows)
private def box11104_2_gram0_run0 : Option (Grid 12) := box11104_2_gram0_run0Rows.map Grid.ofRows
private theorem box11104_2_gram0_run0_eq : (box11104_2_start.bind (run row11104Orientation.signs 5 0x321051a4a1972140a7b9)) = box11104_2_gram0_run0 := by decide +kernel

private theorem box11104_2_gram0_run : box11104_2_start.bind (run row11104Orientation.signs 5 0x321051a4a1972140a7b9) = box11104_2_gram0_run0 :=
  box11104_2_gram0_run0_eq

private def box11104_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram0_run0 0 0 3 6 (110324860391599) false).map Grid.toRows)
private def box11104_2_gram0_left : Option (Grid 12) := box11104_2_gram0_leftRows.map Grid.ofRows
private theorem box11104_2_gram0_left_eq : splitChild? row11104Orientation.signs box11104_2_gram0_run0 0 0 3 6 (110324860391599) false = box11104_2_gram0_left := by decide +kernel

private def box11104_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram0_run0 0 0 3 6 (110324860391599) true).map Grid.toRows)
private def box11104_2_gram0_right : Option (Grid 12) := box11104_2_gram0_rightRows.map Grid.ofRows
private theorem box11104_2_gram0_right_eq : splitChild? row11104Orientation.signs box11104_2_gram0_run0 0 0 3 6 (110324860391599) true = box11104_2_gram0_right := by decide +kernel

private theorem box11104_2_gram1_run : box11104_2_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_2_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_2_gram0_left

private def box11104_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram0_left 0 0 3 4 (99661251729819) false).map Grid.toRows)
private def box11104_2_gram1_left : Option (Grid 12) := box11104_2_gram1_leftRows.map Grid.ofRows
private theorem box11104_2_gram1_left_eq : splitChild? row11104Orientation.signs box11104_2_gram0_left 0 0 3 4 (99661251729819) false = box11104_2_gram1_left := by decide +kernel

private def box11104_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram0_left 0 0 3 4 (99661251729819) true).map Grid.toRows)
private def box11104_2_gram1_right : Option (Grid 12) := box11104_2_gram1_rightRows.map Grid.ofRows
private theorem box11104_2_gram1_right_eq : splitChild? row11104Orientation.signs box11104_2_gram0_left 0 0 3 4 (99661251729819) true = box11104_2_gram1_right := by decide +kernel

private theorem box11104_2_gram2_run : box11104_2_gram1_left.bind (run row11104Orientation.signs 0 0x0) = box11104_2_gram1_left :=
  run_from_zero row11104Orientation.signs 0 box11104_2_gram1_left

private def box11104_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram1_left 0 0 3 6 (63039195157742) false).map Grid.toRows)
private def box11104_2_gram2_left : Option (Grid 12) := box11104_2_gram2_leftRows.map Grid.ofRows
private theorem box11104_2_gram2_left_eq : splitChild? row11104Orientation.signs box11104_2_gram1_left 0 0 3 6 (63039195157742) false = box11104_2_gram2_left := by decide +kernel

private def box11104_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram1_left 0 0 3 6 (63039195157742) true).map Grid.toRows)
private def box11104_2_gram2_right : Option (Grid 12) := box11104_2_gram2_rightRows.map Grid.ofRows
private theorem box11104_2_gram2_right_eq : splitChild? row11104Orientation.signs box11104_2_gram1_left 0 0 3 6 (63039195157742) true = box11104_2_gram2_right := by decide +kernel

private theorem box11104_2_gram3_run : box11104_2_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_2_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_2_gram2_left

private def box11104_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram2_left 0 0 3 4 (57707390826852) false).map Grid.toRows)
private def box11104_2_gram3_left : Option (Grid 12) := box11104_2_gram3_leftRows.map Grid.ofRows
private theorem box11104_2_gram3_left_eq : splitChild? row11104Orientation.signs box11104_2_gram2_left 0 0 3 4 (57707390826852) false = box11104_2_gram3_left := by decide +kernel

private def box11104_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram2_left 0 0 3 4 (57707390826852) true).map Grid.toRows)
private def box11104_2_gram3_right : Option (Grid 12) := box11104_2_gram3_rightRows.map Grid.ofRows
private theorem box11104_2_gram3_right_eq : splitChild? row11104Orientation.signs box11104_2_gram2_left 0 0 3 4 (57707390826852) true = box11104_2_gram3_right := by decide +kernel

private def box11104_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram3_left.bind (run row11104Orientation.signs 6 0x32402140b397936481434031))).map Grid.toRows)
private def box11104_2_gram4_run0 : Option (Grid 12) := box11104_2_gram4_run0Rows.map Grid.ofRows
private theorem box11104_2_gram4_run0_eq : (box11104_2_gram3_left.bind (run row11104Orientation.signs 6 0x32402140b397936481434031)) = box11104_2_gram4_run0 := by decide +kernel

private theorem box11104_2_gram4_run : box11104_2_gram3_left.bind (run row11104Orientation.signs 6 0x32402140b397936481434031) = box11104_2_gram4_run0 :=
  box11104_2_gram4_run0_eq

private def box11104_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram4_run0 0 0 3 6 (39396362540814) false).map Grid.toRows)
private def box11104_2_gram4_left : Option (Grid 12) := box11104_2_gram4_leftRows.map Grid.ofRows
private theorem box11104_2_gram4_left_eq : splitChild? row11104Orientation.signs box11104_2_gram4_run0 0 0 3 6 (39396362540814) false = box11104_2_gram4_left := by decide +kernel

private def box11104_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram4_run0 0 0 3 6 (39396362540814) true).map Grid.toRows)
private def box11104_2_gram4_right : Option (Grid 12) := box11104_2_gram4_rightRows.map Grid.ofRows
private theorem box11104_2_gram4_right_eq : splitChild? row11104Orientation.signs box11104_2_gram4_run0 0 0 3 6 (39396362540814) true = box11104_2_gram4_right := by decide +kernel

private def box11104_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram4_left.bind (run row11104Orientation.signs 27 0x108551a4a1545463a1526532a2717261a2512130321051a4a15454637263216365322130321071635163216365322130321061732163))).map Grid.toRows)
private def box11104_2_gram5_run0 : Option (Grid 12) := box11104_2_gram5_run0Rows.map Grid.ofRows
private theorem box11104_2_gram5_run0_eq : (box11104_2_gram4_left.bind (run row11104Orientation.signs 27 0x108551a4a1545463a1526532a2717261a2512130321051a4a15454637263216365322130321071635163216365322130321061732163)) = box11104_2_gram5_run0 := by decide +kernel

private theorem box11104_2_gram5_run : box11104_2_gram4_left.bind (run row11104Orientation.signs 27 0x108551a4a1545463a1526532a2717261a2512130321051a4a15454637263216365322130321071635163216365322130321061732163) = box11104_2_gram5_run0 :=
  box11104_2_gram5_run0_eq

def box11104_2_gram5 : Tree 12 := .close 27 0x108551a4a1545463a1526532a2717261a2512130321051a4a15454637263216365322130321071635163216365322130321061732163
private theorem box11104_2_gram5_checked : box11104_2_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11104_2_gram5_run (by decide +kernel)

private def box11104_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram4_right.bind (run row11104Orientation.signs 20 0x2163321051a454636532213032102163213032102163213032102163213032102163213032102163))).map Grid.toRows)
private def box11104_2_gram6_run0 : Option (Grid 12) := box11104_2_gram6_run0Rows.map Grid.ofRows
private theorem box11104_2_gram6_run0_eq : (box11104_2_gram4_right.bind (run row11104Orientation.signs 20 0x2163321051a454636532213032102163213032102163213032102163213032102163213032102163)) = box11104_2_gram6_run0 := by decide +kernel

private theorem box11104_2_gram6_run : box11104_2_gram4_right.bind (run row11104Orientation.signs 20 0x2163321051a454636532213032102163213032102163213032102163213032102163213032102163) = box11104_2_gram6_run0 :=
  box11104_2_gram6_run0_eq

private def box11104_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram6_run0 0 0 3 4 (36730460375369) false).map Grid.toRows)
private def box11104_2_gram6_left : Option (Grid 12) := box11104_2_gram6_leftRows.map Grid.ofRows
private theorem box11104_2_gram6_left_eq : splitChild? row11104Orientation.signs box11104_2_gram6_run0 0 0 3 4 (36730460375369) false = box11104_2_gram6_left := by decide +kernel

private def box11104_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram6_run0 0 0 3 4 (36730460375369) true).map Grid.toRows)
private def box11104_2_gram6_right : Option (Grid 12) := box11104_2_gram6_rightRows.map Grid.ofRows
private theorem box11104_2_gram6_right_eq : splitChild? row11104Orientation.signs box11104_2_gram6_run0 0 0 3 4 (36730460375369) true = box11104_2_gram6_right := by decide +kernel

private def box11104_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram6_left.bind (run row11104Orientation.signs 32 0x421021a721a4a254a154514354bab4838453b342b581b4a5b28551a4546372634263815382436532b5818490324051a4546342638153653290313240b19751a454634263406391439043653293416031321093645483b18351632163815381436143403121303210))).map Grid.toRows)
private def box11104_2_gram7_run0 : Option (Grid 12) := box11104_2_gram7_run0Rows.map Grid.ofRows
private theorem box11104_2_gram7_run0_eq : (box11104_2_gram6_left.bind (run row11104Orientation.signs 32 0x421021a721a4a254a154514354bab4838453b342b581b4a5b28551a4546372634263815382436532b5818490324051a4546342638153653290313240b19751a454634263406391439043653293416031321093645483b18351632163815381436143403121303210)) = box11104_2_gram7_run0 := by decide +kernel

private def box11104_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram7_run0.bind (run row11104Orientation.signs 20 0x421021a721a4a254a154514354bab4838453b342b581b4a5b28551a4546372634263815382436532))).map Grid.toRows)
private def box11104_2_gram7_run32 : Option (Grid 12) := box11104_2_gram7_run32Rows.map Grid.ofRows
private theorem box11104_2_gram7_run32_eq : (box11104_2_gram7_run0.bind (run row11104Orientation.signs 20 0x421021a721a4a254a154514354bab4838453b342b581b4a5b28551a4546372634263815382436532)) = box11104_2_gram7_run32 := by decide +kernel

private theorem box11104_2_gram7_run : box11104_2_gram6_left.bind (run row11104Orientation.signs 52 0x421021a721a4a254a154514354bab4838453b342b581b4a5b28551a4546372634263815382436532b5818490324051a4546342638153653290313240b19751a454634263406391439043653293416031321093645483b18351632163815381436143403121303210) = box11104_2_gram7_run32 :=
  run_from_eq row11104Orientation.signs 32 20 0x421021a721a4a254a154514354bab4838453b342b581b4a5b28551a4546372634263815382436532b5818490324051a4546342638153653290313240b19751a454634263406391439043653293416031321093645483b18351632163815381436143403121303210 box11104_2_gram7_run0_eq (box11104_2_gram7_run32_eq)

def box11104_2_gram7 : Tree 12 := .close 52 0x421021a721a4a254a154514354bab4838453b342b581b4a5b28551a4546372634263815382436532b5818490324051a4546342638153653290313240b19751a454634263406391439043653293416031321093645483b18351632163815381436143403121303210
private theorem box11104_2_gram7_checked : box11104_2_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box11104_2_gram7_run (by decide +kernel)

private def box11104_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram6_right.bind (run row11104Orientation.signs 10 0xa7647463a65365323240743070636043a3414031))).map Grid.toRows)
private def box11104_2_gram8_run0 : Option (Grid 12) := box11104_2_gram8_run0Rows.map Grid.ofRows
private theorem box11104_2_gram8_run0_eq : (box11104_2_gram6_right.bind (run row11104Orientation.signs 10 0xa7647463a65365323240743070636043a3414031)) = box11104_2_gram8_run0 := by decide +kernel

private theorem box11104_2_gram8_run : box11104_2_gram6_right.bind (run row11104Orientation.signs 10 0xa7647463a65365323240743070636043a3414031) = box11104_2_gram8_run0 :=
  box11104_2_gram8_run0_eq

def box11104_2_gram8 : Tree 12 := .close 10 0xa7647463a65365323240743070636043a3414031
private theorem box11104_2_gram8_checked : box11104_2_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box11104_2_gram8_run (by decide +kernel)

def box11104_2_gram6 : Tree 12 := .split 20 0x2163321051a454636532213032102163213032102163213032102163213032102163213032102163 3 4 (36730460375369) box11104_2_gram7 box11104_2_gram8
private theorem box11104_2_gram6_checked : box11104_2_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_2_gram6_run box11104_2_gram6_left_eq box11104_2_gram6_right_eq box11104_2_gram7_checked box11104_2_gram8_checked

def box11104_2_gram4 : Tree 12 := .split 6 0x32402140b397936481434031 3 6 (39396362540814) box11104_2_gram5 box11104_2_gram6
private theorem box11104_2_gram4_checked : box11104_2_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_2_gram4_run box11104_2_gram4_left_eq box11104_2_gram4_right_eq box11104_2_gram5_checked box11104_2_gram6_checked

private def box11104_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram3_right.bind (run row11104Orientation.signs 17 0x21a7a253a342a142a721a25372612130a376a2657263a653214365323240a3414031))).map Grid.toRows)
private def box11104_2_gram9_run0 : Option (Grid 12) := box11104_2_gram9_run0Rows.map Grid.ofRows
private theorem box11104_2_gram9_run0_eq : (box11104_2_gram3_right.bind (run row11104Orientation.signs 17 0x21a7a253a342a142a721a25372612130a376a2657263a653214365323240a3414031)) = box11104_2_gram9_run0 := by decide +kernel

private theorem box11104_2_gram9_run : box11104_2_gram3_right.bind (run row11104Orientation.signs 17 0x21a7a253a342a142a721a25372612130a376a2657263a653214365323240a3414031) = box11104_2_gram9_run0 :=
  box11104_2_gram9_run0_eq

def box11104_2_gram9 : Tree 12 := .close 17 0x21a7a253a342a142a721a25372612130a376a2657263a653214365323240a3414031
private theorem box11104_2_gram9_checked : box11104_2_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11104_2_gram9_run (by decide +kernel)

def box11104_2_gram3 : Tree 12 := .split 0 0x0 3 4 (57707390826852) box11104_2_gram4 box11104_2_gram9
private theorem box11104_2_gram3_checked : box11104_2_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_2_gram3_run box11104_2_gram3_left_eq box11104_2_gram3_right_eq box11104_2_gram4_checked box11104_2_gram9_checked

private theorem box11104_2_gram10_run : box11104_2_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_2_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_2_gram2_right

private def box11104_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram2_right 0 0 3 4 (57707390826852) false).map Grid.toRows)
private def box11104_2_gram10_left : Option (Grid 12) := box11104_2_gram10_leftRows.map Grid.ofRows
private theorem box11104_2_gram10_left_eq : splitChild? row11104Orientation.signs box11104_2_gram2_right 0 0 3 4 (57707390826852) false = box11104_2_gram10_left := by decide +kernel

private def box11104_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram2_right 0 0 3 4 (57707390826852) true).map Grid.toRows)
private def box11104_2_gram10_right : Option (Grid 12) := box11104_2_gram10_rightRows.map Grid.ofRows
private theorem box11104_2_gram10_right_eq : splitChild? row11104Orientation.signs box11104_2_gram2_right 0 0 3 4 (57707390826852) true = box11104_2_gram10_right := by decide +kernel

private def box11104_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram10_left.bind (run row11104Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11104_2_gram11_run0 : Option (Grid 12) := box11104_2_gram11_run0Rows.map Grid.ofRows
private theorem box11104_2_gram11_run0_eq : (box11104_2_gram10_left.bind (run row11104Orientation.signs 2 0x32404031)) = box11104_2_gram11_run0 := by decide +kernel

private theorem box11104_2_gram11_run : box11104_2_gram10_left.bind (run row11104Orientation.signs 2 0x32404031) = box11104_2_gram11_run0 :=
  box11104_2_gram11_run0_eq

private def box11104_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram11_run0 0 0 3 6 (86682027774670) false).map Grid.toRows)
private def box11104_2_gram11_left : Option (Grid 12) := box11104_2_gram11_leftRows.map Grid.ofRows
private theorem box11104_2_gram11_left_eq : splitChild? row11104Orientation.signs box11104_2_gram11_run0 0 0 3 6 (86682027774670) false = box11104_2_gram11_left := by decide +kernel

private def box11104_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram11_run0 0 0 3 6 (86682027774670) true).map Grid.toRows)
private def box11104_2_gram11_right : Option (Grid 12) := box11104_2_gram11_rightRows.map Grid.ofRows
private theorem box11104_2_gram11_right_eq : splitChild? row11104Orientation.signs box11104_2_gram11_run0 0 0 3 6 (86682027774670) true = box11104_2_gram11_right := by decide +kernel

private def box11104_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram11_left.bind (run row11104Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11104_2_gram12_run0 : Option (Grid 12) := box11104_2_gram12_run0Rows.map Grid.ofRows
private theorem box11104_2_gram12_run0_eq : (box11104_2_gram11_left.bind (run row11104Orientation.signs 1 0x7263)) = box11104_2_gram12_run0 := by decide +kernel

private theorem box11104_2_gram12_run : box11104_2_gram11_left.bind (run row11104Orientation.signs 1 0x7263) = box11104_2_gram12_run0 :=
  box11104_2_gram12_run0_eq

private def box11104_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram12_run0 0 0 3 4 (36730460375369) false).map Grid.toRows)
private def box11104_2_gram12_left : Option (Grid 12) := box11104_2_gram12_leftRows.map Grid.ofRows
private theorem box11104_2_gram12_left_eq : splitChild? row11104Orientation.signs box11104_2_gram12_run0 0 0 3 4 (36730460375369) false = box11104_2_gram12_left := by decide +kernel

private def box11104_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram12_run0 0 0 3 4 (36730460375369) true).map Grid.toRows)
private def box11104_2_gram12_right : Option (Grid 12) := box11104_2_gram12_rightRows.map Grid.ofRows
private theorem box11104_2_gram12_right_eq : splitChild? row11104Orientation.signs box11104_2_gram12_run0 0 0 3 4 (36730460375369) true = box11104_2_gram12_right := by decide +kernel

private def box11104_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram12_left.bind (run row11104Orientation.signs 10 0x7432756172635163756265323240548365434031))).map Grid.toRows)
private def box11104_2_gram13_run0 : Option (Grid 12) := box11104_2_gram13_run0Rows.map Grid.ofRows
private theorem box11104_2_gram13_run0_eq : (box11104_2_gram12_left.bind (run row11104Orientation.signs 10 0x7432756172635163756265323240548365434031)) = box11104_2_gram13_run0 := by decide +kernel

private theorem box11104_2_gram13_run : box11104_2_gram12_left.bind (run row11104Orientation.signs 10 0x7432756172635163756265323240548365434031) = box11104_2_gram13_run0 :=
  box11104_2_gram13_run0_eq

private def box11104_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram13_run0 0 0 3 6 (74860611466206) false).map Grid.toRows)
private def box11104_2_gram13_left : Option (Grid 12) := box11104_2_gram13_leftRows.map Grid.ofRows
private theorem box11104_2_gram13_left_eq : splitChild? row11104Orientation.signs box11104_2_gram13_run0 0 0 3 6 (74860611466206) false = box11104_2_gram13_left := by decide +kernel

private def box11104_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram13_run0 0 0 3 6 (74860611466206) true).map Grid.toRows)
private def box11104_2_gram13_right : Option (Grid 12) := box11104_2_gram13_rightRows.map Grid.ofRows
private theorem box11104_2_gram13_right_eq : splitChild? row11104Orientation.signs box11104_2_gram13_run0 0 0 3 6 (74860611466206) true = box11104_2_gram13_right := by decide +kernel

private def box11104_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram13_left.bind (run row11104Orientation.signs 13 0xa25454a354634263a2436532a361a376a394a674a76493647463))).map Grid.toRows)
private def box11104_2_gram14_run0 : Option (Grid 12) := box11104_2_gram14_run0Rows.map Grid.ofRows
private theorem box11104_2_gram14_run0_eq : (box11104_2_gram13_left.bind (run row11104Orientation.signs 13 0xa25454a354634263a2436532a361a376a394a674a76493647463)) = box11104_2_gram14_run0 := by decide +kernel

private theorem box11104_2_gram14_run : box11104_2_gram13_left.bind (run row11104Orientation.signs 13 0xa25454a354634263a2436532a361a376a394a674a76493647463) = box11104_2_gram14_run0 :=
  box11104_2_gram14_run0_eq

def box11104_2_gram14 : Tree 12 := .close 13 0xa25454a354634263a2436532a361a376a394a674a76493647463
private theorem box11104_2_gram14_checked : box11104_2_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box11104_2_gram14_run (by decide +kernel)

private def box11104_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram13_right.bind (run row11104Orientation.signs 10 0x756365325376637575a4a7647563746354636532))).map Grid.toRows)
private def box11104_2_gram15_run0 : Option (Grid 12) := box11104_2_gram15_run0Rows.map Grid.ofRows
private theorem box11104_2_gram15_run0_eq : (box11104_2_gram13_right.bind (run row11104Orientation.signs 10 0x756365325376637575a4a7647563746354636532)) = box11104_2_gram15_run0 := by decide +kernel

private theorem box11104_2_gram15_run : box11104_2_gram13_right.bind (run row11104Orientation.signs 10 0x756365325376637575a4a7647563746354636532) = box11104_2_gram15_run0 :=
  box11104_2_gram15_run0_eq

def box11104_2_gram15 : Tree 12 := .close 10 0x756365325376637575a4a7647563746354636532
private theorem box11104_2_gram15_checked : box11104_2_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box11104_2_gram15_run (by decide +kernel)

def box11104_2_gram13 : Tree 12 := .split 10 0x7432756172635163756265323240548365434031 3 6 (74860611466206) box11104_2_gram14 box11104_2_gram15
private theorem box11104_2_gram13_checked : box11104_2_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box11104_2_gram13_run box11104_2_gram13_left_eq box11104_2_gram13_right_eq box11104_2_gram14_checked box11104_2_gram15_checked

private def box11104_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram12_right.bind (run row11104Orientation.signs 10 0xa7647463a65365323240743070636043a3414031))).map Grid.toRows)
private def box11104_2_gram16_run0 : Option (Grid 12) := box11104_2_gram16_run0Rows.map Grid.ofRows
private theorem box11104_2_gram16_run0_eq : (box11104_2_gram12_right.bind (run row11104Orientation.signs 10 0xa7647463a65365323240743070636043a3414031)) = box11104_2_gram16_run0 := by decide +kernel

private theorem box11104_2_gram16_run : box11104_2_gram12_right.bind (run row11104Orientation.signs 10 0xa7647463a65365323240743070636043a3414031) = box11104_2_gram16_run0 :=
  box11104_2_gram16_run0_eq

def box11104_2_gram16 : Tree 12 := .close 10 0xa7647463a65365323240743070636043a3414031
private theorem box11104_2_gram16_checked : box11104_2_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box11104_2_gram16_run (by decide +kernel)

def box11104_2_gram12 : Tree 12 := .split 1 0x7263 3 4 (36730460375369) box11104_2_gram13 box11104_2_gram16
private theorem box11104_2_gram12_checked : box11104_2_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box11104_2_gram12_run box11104_2_gram12_left_eq box11104_2_gram12_right_eq box11104_2_gram13_checked box11104_2_gram16_checked

private def box11104_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram11_right.bind (run row11104Orientation.signs 2 0x93647263))).map Grid.toRows)
private def box11104_2_gram17_run0 : Option (Grid 12) := box11104_2_gram17_run0Rows.map Grid.ofRows
private theorem box11104_2_gram17_run0_eq : (box11104_2_gram11_right.bind (run row11104Orientation.signs 2 0x93647263)) = box11104_2_gram17_run0 := by decide +kernel

private theorem box11104_2_gram17_run : box11104_2_gram11_right.bind (run row11104Orientation.signs 2 0x93647263) = box11104_2_gram17_run0 :=
  box11104_2_gram17_run0_eq

private def box11104_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram17_run0 0 0 3 4 (36730460375369) false).map Grid.toRows)
private def box11104_2_gram17_left : Option (Grid 12) := box11104_2_gram17_leftRows.map Grid.ofRows
private theorem box11104_2_gram17_left_eq : splitChild? row11104Orientation.signs box11104_2_gram17_run0 0 0 3 4 (36730460375369) false = box11104_2_gram17_left := by decide +kernel

private def box11104_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram17_run0 0 0 3 4 (36730460375369) true).map Grid.toRows)
private def box11104_2_gram17_right : Option (Grid 12) := box11104_2_gram17_rightRows.map Grid.ofRows
private theorem box11104_2_gram17_right_eq : splitChild? row11104Orientation.signs box11104_2_gram17_run0 0 0 3 4 (36730460375369) true = box11104_2_gram17_right := by decide +kernel

private def box11104_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram17_left.bind (run row11104Orientation.signs 32 0x70525042703250327261213054ba32b7b386b476b376b2763276b6a5b2a572a575a4a25454a3b5736573a7637563a643a2436532a36172612130b5a8a3763276a17672a575a4a25454a3a763a843a643a2435043a376a643a376a674756374637562653274323240b398936454836543a3414031))).map Grid.toRows)
private def box11104_2_gram18_run0 : Option (Grid 12) := box11104_2_gram18_run0Rows.map Grid.ofRows
private theorem box11104_2_gram18_run0_eq : (box11104_2_gram17_left.bind (run row11104Orientation.signs 32 0x70525042703250327261213054ba32b7b386b476b376b2763276b6a5b2a572a575a4a25454a3b5736573a7637563a643a2436532a36172612130b5a8a3763276a17672a575a4a25454a3a763a843a643a2435043a376a643a376a674756374637562653274323240b398936454836543a3414031)) = box11104_2_gram18_run0 := by decide +kernel

private def box11104_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram18_run0.bind (run row11104Orientation.signs 26 0x70525042703250327261213054ba32b7b386b476b376b2763276b6a5b2a572a575a4a25454a3b5736573a7637563a643a2436532))).map Grid.toRows)
private def box11104_2_gram18_run32 : Option (Grid 12) := box11104_2_gram18_run32Rows.map Grid.ofRows
private theorem box11104_2_gram18_run32_eq : (box11104_2_gram18_run0.bind (run row11104Orientation.signs 26 0x70525042703250327261213054ba32b7b386b476b376b2763276b6a5b2a572a575a4a25454a3b5736573a7637563a643a2436532)) = box11104_2_gram18_run32 := by decide +kernel

private theorem box11104_2_gram18_run : box11104_2_gram17_left.bind (run row11104Orientation.signs 58 0x70525042703250327261213054ba32b7b386b476b376b2763276b6a5b2a572a575a4a25454a3b5736573a7637563a643a2436532a36172612130b5a8a3763276a17672a575a4a25454a3a763a843a643a2435043a376a643a376a674756374637562653274323240b398936454836543a3414031) = box11104_2_gram18_run32 :=
  run_from_eq row11104Orientation.signs 32 26 0x70525042703250327261213054ba32b7b386b476b376b2763276b6a5b2a572a575a4a25454a3b5736573a7637563a643a2436532a36172612130b5a8a3763276a17672a575a4a25454a3a763a843a643a2435043a376a643a376a674756374637562653274323240b398936454836543a3414031 box11104_2_gram18_run0_eq (box11104_2_gram18_run32_eq)

def box11104_2_gram18 : Tree 12 := .close 58 0x70525042703250327261213054ba32b7b386b476b376b2763276b6a5b2a572a575a4a25454a3b5736573a7637563a643a2436532a36172612130b5a8a3763276a17672a575a4a25454a3a763a843a643a2435043a376a643a376a674756374637562653274323240b398936454836543a3414031
private theorem box11104_2_gram18_checked : box11104_2_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box11104_2_gram18_run (by decide +kernel)

private def box11104_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram17_right.bind (run row11104Orientation.signs 12 0xa2737263a253a3403240a09770639043a341a04190414031))).map Grid.toRows)
private def box11104_2_gram19_run0 : Option (Grid 12) := box11104_2_gram19_run0Rows.map Grid.ofRows
private theorem box11104_2_gram19_run0_eq : (box11104_2_gram17_right.bind (run row11104Orientation.signs 12 0xa2737263a253a3403240a09770639043a341a04190414031)) = box11104_2_gram19_run0 := by decide +kernel

private theorem box11104_2_gram19_run : box11104_2_gram17_right.bind (run row11104Orientation.signs 12 0xa2737263a253a3403240a09770639043a341a04190414031) = box11104_2_gram19_run0 :=
  box11104_2_gram19_run0_eq

def box11104_2_gram19 : Tree 12 := .close 12 0xa2737263a253a3403240a09770639043a341a04190414031
private theorem box11104_2_gram19_checked : box11104_2_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box11104_2_gram19_run (by decide +kernel)

def box11104_2_gram17 : Tree 12 := .split 2 0x93647263 3 4 (36730460375369) box11104_2_gram18 box11104_2_gram19
private theorem box11104_2_gram17_checked : box11104_2_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box11104_2_gram17_run box11104_2_gram17_left_eq box11104_2_gram17_right_eq box11104_2_gram18_checked box11104_2_gram19_checked

def box11104_2_gram11 : Tree 12 := .split 2 0x32404031 3 6 (86682027774670) box11104_2_gram12 box11104_2_gram17
private theorem box11104_2_gram11_checked : box11104_2_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box11104_2_gram11_run box11104_2_gram11_left_eq box11104_2_gram11_right_eq box11104_2_gram12_checked box11104_2_gram17_checked

private def box11104_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram10_right.bind (run row11104Orientation.signs 10 0x42a554323240a297726342639243324093644031))).map Grid.toRows)
private def box11104_2_gram20_run0 : Option (Grid 12) := box11104_2_gram20_run0Rows.map Grid.ofRows
private theorem box11104_2_gram20_run0_eq : (box11104_2_gram10_right.bind (run row11104Orientation.signs 10 0x42a554323240a297726342639243324093644031)) = box11104_2_gram20_run0 := by decide +kernel

private theorem box11104_2_gram20_run : box11104_2_gram10_right.bind (run row11104Orientation.signs 10 0x42a554323240a297726342639243324093644031) = box11104_2_gram20_run0 :=
  box11104_2_gram20_run0_eq

def box11104_2_gram20 : Tree 12 := .close 10 0x42a554323240a297726342639243324093644031
private theorem box11104_2_gram20_checked : box11104_2_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box11104_2_gram20_run (by decide +kernel)

def box11104_2_gram10 : Tree 12 := .split 0 0x0 3 4 (57707390826852) box11104_2_gram11 box11104_2_gram20
private theorem box11104_2_gram10_checked : box11104_2_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_2_gram10_run box11104_2_gram10_left_eq box11104_2_gram10_right_eq box11104_2_gram11_checked box11104_2_gram20_checked

def box11104_2_gram2 : Tree 12 := .split 0 0x0 3 6 (63039195157742) box11104_2_gram3 box11104_2_gram10
private theorem box11104_2_gram2_checked : box11104_2_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_2_gram2_run box11104_2_gram2_left_eq box11104_2_gram2_right_eq box11104_2_gram3_checked box11104_2_gram10_checked

private def box11104_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram1_right.bind (run row11104Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11104_2_gram21_run0 : Option (Grid 12) := box11104_2_gram21_run0Rows.map Grid.ofRows
private theorem box11104_2_gram21_run0_eq : (box11104_2_gram1_right.bind (run row11104Orientation.signs 1 0x3041)) = box11104_2_gram21_run0 := by decide +kernel

private theorem box11104_2_gram21_run : box11104_2_gram1_right.bind (run row11104Orientation.signs 1 0x3041) = box11104_2_gram21_run0 :=
  box11104_2_gram21_run0_eq

def box11104_2_gram21 : Tree 12 := .close 1 0x3041
private theorem box11104_2_gram21_checked : box11104_2_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box11104_2_gram21_run (by decide +kernel)

def box11104_2_gram1 : Tree 12 := .split 0 0x0 3 4 (99661251729819) box11104_2_gram2 box11104_2_gram21
private theorem box11104_2_gram1_checked : box11104_2_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_2_gram1_run box11104_2_gram1_left_eq box11104_2_gram1_right_eq box11104_2_gram2_checked box11104_2_gram21_checked

private def box11104_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram0_right.bind (run row11104Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11104_2_gram22_run0 : Option (Grid 12) := box11104_2_gram22_run0Rows.map Grid.ofRows
private theorem box11104_2_gram22_run0_eq : (box11104_2_gram0_right.bind (run row11104Orientation.signs 1 0x4362)) = box11104_2_gram22_run0 := by decide +kernel

private theorem box11104_2_gram22_run : box11104_2_gram0_right.bind (run row11104Orientation.signs 1 0x4362) = box11104_2_gram22_run0 :=
  box11104_2_gram22_run0_eq

private def box11104_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram22_run0 0 0 3 4 (73419994800799) false).map Grid.toRows)
private def box11104_2_gram22_left : Option (Grid 12) := box11104_2_gram22_leftRows.map Grid.ofRows
private theorem box11104_2_gram22_left_eq : splitChild? row11104Orientation.signs box11104_2_gram22_run0 0 0 3 4 (73419994800799) false = box11104_2_gram22_left := by decide +kernel

private def box11104_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram22_run0 0 0 3 4 (73419994800799) true).map Grid.toRows)
private def box11104_2_gram22_right : Option (Grid 12) := box11104_2_gram22_rightRows.map Grid.ofRows
private theorem box11104_2_gram22_right_eq : splitChild? row11104Orientation.signs box11104_2_gram22_run0 0 0 3 4 (73419994800799) true = box11104_2_gram22_right := by decide +kernel

private theorem box11104_2_gram23_run : box11104_2_gram22_left.bind (run row11104Orientation.signs 0 0x0) = box11104_2_gram22_left :=
  run_from_zero row11104Orientation.signs 0 box11104_2_gram22_left

private def box11104_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram22_left 0 0 3 6 (144464089288342) false).map Grid.toRows)
private def box11104_2_gram23_left : Option (Grid 12) := box11104_2_gram23_leftRows.map Grid.ofRows
private theorem box11104_2_gram23_left_eq : splitChild? row11104Orientation.signs box11104_2_gram22_left 0 0 3 6 (144464089288342) false = box11104_2_gram23_left := by decide +kernel

private def box11104_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram22_left 0 0 3 6 (144464089288342) true).map Grid.toRows)
private def box11104_2_gram23_right : Option (Grid 12) := box11104_2_gram23_rightRows.map Grid.ofRows
private theorem box11104_2_gram23_right_eq : splitChild? row11104Orientation.signs box11104_2_gram22_left 0 0 3 6 (144464089288342) true = box11104_2_gram23_right := by decide +kernel

private theorem box11104_2_gram24_run : box11104_2_gram23_left.bind (run row11104Orientation.signs 0 0x0) = box11104_2_gram23_left :=
  run_from_zero row11104Orientation.signs 0 box11104_2_gram23_left

private def box11104_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram23_left 0 0 3 4 (44586762362342) false).map Grid.toRows)
private def box11104_2_gram24_left : Option (Grid 12) := box11104_2_gram24_leftRows.map Grid.ofRows
private theorem box11104_2_gram24_left_eq : splitChild? row11104Orientation.signs box11104_2_gram23_left 0 0 3 4 (44586762362342) false = box11104_2_gram24_left := by decide +kernel

private def box11104_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram23_left 0 0 3 4 (44586762362342) true).map Grid.toRows)
private def box11104_2_gram24_right : Option (Grid 12) := box11104_2_gram24_rightRows.map Grid.ofRows
private theorem box11104_2_gram24_right_eq : splitChild? row11104Orientation.signs box11104_2_gram23_left 0 0 3 4 (44586762362342) true = box11104_2_gram24_right := by decide +kernel

private def box11104_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram24_left.bind (run row11104Orientation.signs 10 0x7432726392433240b398936432646543a3414031))).map Grid.toRows)
private def box11104_2_gram25_run0 : Option (Grid 12) := box11104_2_gram25_run0Rows.map Grid.ofRows
private theorem box11104_2_gram25_run0_eq : (box11104_2_gram24_left.bind (run row11104Orientation.signs 10 0x7432726392433240b398936432646543a3414031)) = box11104_2_gram25_run0 := by decide +kernel

private theorem box11104_2_gram25_run : box11104_2_gram24_left.bind (run row11104Orientation.signs 10 0x7432726392433240b398936432646543a3414031) = box11104_2_gram25_run0 :=
  box11104_2_gram25_run0_eq

private def box11104_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram25_run0 0 0 3 6 (127394474839970) false).map Grid.toRows)
private def box11104_2_gram25_left : Option (Grid 12) := box11104_2_gram25_leftRows.map Grid.ofRows
private theorem box11104_2_gram25_left_eq : splitChild? row11104Orientation.signs box11104_2_gram25_run0 0 0 3 6 (127394474839970) false = box11104_2_gram25_left := by decide +kernel

private def box11104_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_2_gram25_run0 0 0 3 6 (127394474839970) true).map Grid.toRows)
private def box11104_2_gram25_right : Option (Grid 12) := box11104_2_gram25_rightRows.map Grid.ofRows
private theorem box11104_2_gram25_right_eq : splitChild? row11104Orientation.signs box11104_2_gram25_run0 0 0 3 6 (127394474839970) true = box11104_2_gram25_right := by decide +kernel

private def box11104_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram25_left.bind (run row11104Orientation.signs 32 0x752151702130321075ba70a9327672a575a4a25454a37063a243906260527261a79021703240a31070a9a09772a590435043726190419170217070634063a243906250626052657351635043a05254ba75b8b573b5a875a454a38753a843b4a7a397a376a6748763756374635463756265326031))).map Grid.toRows)
private def box11104_2_gram26_run0 : Option (Grid 12) := box11104_2_gram26_run0Rows.map Grid.ofRows
private theorem box11104_2_gram26_run0_eq : (box11104_2_gram25_left.bind (run row11104Orientation.signs 32 0x752151702130321075ba70a9327672a575a4a25454a37063a243906260527261a79021703240a31070a9a09772a590435043726190419170217070634063a243906250626052657351635043a05254ba75b8b573b5a875a454a38753a843b4a7a397a376a6748763756374635463756265326031)) = box11104_2_gram26_run0 := by decide +kernel

private def box11104_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram26_run0.bind (run row11104Orientation.signs 26 0x752151702130321075ba70a9327672a575a4a25454a37063a243906260527261a79021703240a31070a9a09772a5904350437261))).map Grid.toRows)
private def box11104_2_gram26_run32 : Option (Grid 12) := box11104_2_gram26_run32Rows.map Grid.ofRows
private theorem box11104_2_gram26_run32_eq : (box11104_2_gram26_run0.bind (run row11104Orientation.signs 26 0x752151702130321075ba70a9327672a575a4a25454a37063a243906260527261a79021703240a31070a9a09772a5904350437261)) = box11104_2_gram26_run32 := by decide +kernel

private theorem box11104_2_gram26_run : box11104_2_gram25_left.bind (run row11104Orientation.signs 58 0x752151702130321075ba70a9327672a575a4a25454a37063a243906260527261a79021703240a31070a9a09772a590435043726190419170217070634063a243906250626052657351635043a05254ba75b8b573b5a875a454a38753a843b4a7a397a376a6748763756374635463756265326031) = box11104_2_gram26_run32 :=
  run_from_eq row11104Orientation.signs 32 26 0x752151702130321075ba70a9327672a575a4a25454a37063a243906260527261a79021703240a31070a9a09772a590435043726190419170217070634063a243906250626052657351635043a05254ba75b8b573b5a875a454a38753a843b4a7a397a376a6748763756374635463756265326031 box11104_2_gram26_run0_eq (box11104_2_gram26_run32_eq)

def box11104_2_gram26 : Tree 12 := .close 58 0x752151702130321075ba70a9327672a575a4a25454a37063a243906260527261a79021703240a31070a9a09772a590435043726190419170217070634063a243906250626052657351635043a05254ba75b8b573b5a875a454a38753a843b4a7a397a376a6748763756374635463756265326031
private theorem box11104_2_gram26_checked : box11104_2_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box11104_2_gram26_run (by decide +kernel)

private def box11104_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram25_right.bind (run row11104Orientation.signs 10 0xb376b36565b3b673b6536532b398b39793643264))).map Grid.toRows)
private def box11104_2_gram27_run0 : Option (Grid 12) := box11104_2_gram27_run0Rows.map Grid.ofRows
private theorem box11104_2_gram27_run0_eq : (box11104_2_gram25_right.bind (run row11104Orientation.signs 10 0xb376b36565b3b673b6536532b398b39793643264)) = box11104_2_gram27_run0 := by decide +kernel

private theorem box11104_2_gram27_run : box11104_2_gram25_right.bind (run row11104Orientation.signs 10 0xb376b36565b3b673b6536532b398b39793643264) = box11104_2_gram27_run0 :=
  box11104_2_gram27_run0_eq

def box11104_2_gram27 : Tree 12 := .close 10 0xb376b36565b3b673b6536532b398b39793643264
private theorem box11104_2_gram27_checked : box11104_2_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box11104_2_gram27_run (by decide +kernel)

def box11104_2_gram25 : Tree 12 := .split 10 0x7432726392433240b398936432646543a3414031 3 6 (127394474839970) box11104_2_gram26 box11104_2_gram27
private theorem box11104_2_gram25_checked : box11104_2_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box11104_2_gram25_run box11104_2_gram25_left_eq box11104_2_gram25_right_eq box11104_2_gram26_checked box11104_2_gram27_checked

private def box11104_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram24_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_2_gram28_run0 : Option (Grid 12) := box11104_2_gram28_run0Rows.map Grid.ofRows
private theorem box11104_2_gram28_run0_eq : (box11104_2_gram24_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_2_gram28_run0 := by decide +kernel

private theorem box11104_2_gram28_run : box11104_2_gram24_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_2_gram28_run0 :=
  box11104_2_gram28_run0_eq

def box11104_2_gram28 : Tree 12 := .close 3 0x432032644031
private theorem box11104_2_gram28_checked : box11104_2_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box11104_2_gram28_run (by decide +kernel)

def box11104_2_gram24 : Tree 12 := .split 0 0x0 3 4 (44586762362342) box11104_2_gram25 box11104_2_gram28
private theorem box11104_2_gram24_checked : box11104_2_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box11104_2_gram24_run box11104_2_gram24_left_eq box11104_2_gram24_right_eq box11104_2_gram25_checked box11104_2_gram28_checked

private def box11104_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram23_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364))).map Grid.toRows)
private def box11104_2_gram29_run0 : Option (Grid 12) := box11104_2_gram29_run0Rows.map Grid.ofRows
private theorem box11104_2_gram29_run0_eq : (box11104_2_gram23_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364)) = box11104_2_gram29_run0 := by decide +kernel

private theorem box11104_2_gram29_run : box11104_2_gram23_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364) = box11104_2_gram29_run0 :=
  box11104_2_gram29_run0_eq

def box11104_2_gram29 : Tree 12 := .close 4 0x946393b8b3979364
private theorem box11104_2_gram29_checked : box11104_2_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box11104_2_gram29_run (by decide +kernel)

def box11104_2_gram23 : Tree 12 := .split 0 0x0 3 6 (144464089288342) box11104_2_gram24 box11104_2_gram29
private theorem box11104_2_gram23_checked : box11104_2_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box11104_2_gram23_run box11104_2_gram23_left_eq box11104_2_gram23_right_eq box11104_2_gram24_checked box11104_2_gram29_checked

private def box11104_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_2_gram22_right.bind (run row11104Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11104_2_gram30_run0 : Option (Grid 12) := box11104_2_gram30_run0Rows.map Grid.ofRows
private theorem box11104_2_gram30_run0_eq : (box11104_2_gram22_right.bind (run row11104Orientation.signs 2 0x31203264)) = box11104_2_gram30_run0 := by decide +kernel

private theorem box11104_2_gram30_run : box11104_2_gram22_right.bind (run row11104Orientation.signs 2 0x31203264) = box11104_2_gram30_run0 :=
  box11104_2_gram30_run0_eq

def box11104_2_gram30 : Tree 12 := .close 2 0x31203264
private theorem box11104_2_gram30_checked : box11104_2_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box11104_2_gram30_run (by decide +kernel)

def box11104_2_gram22 : Tree 12 := .split 1 0x4362 3 4 (73419994800799) box11104_2_gram23 box11104_2_gram30
private theorem box11104_2_gram22_checked : box11104_2_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_2_gram22_run box11104_2_gram22_left_eq box11104_2_gram22_right_eq box11104_2_gram23_checked box11104_2_gram30_checked

def box11104_2_gram0 : Tree 12 := .split 5 0x321051a4a1972140a7b9 3 6 (110324860391599) box11104_2_gram1 box11104_2_gram22
private theorem box11104_2_gram0_checked : box11104_2_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_2_start = true :=
  Tree.checkToFrom_split_eq box11104_2_gram0_run box11104_2_gram0_left_eq box11104_2_gram0_right_eq box11104_2_gram1_checked box11104_2_gram22_checked

def box11104_2 : CoherenceTree 12 := .box box11104_2_gram0

theorem box11104_2_checked : box11104_2.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11104_2_gram0)
    box11104_2_start_eq box11104_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
