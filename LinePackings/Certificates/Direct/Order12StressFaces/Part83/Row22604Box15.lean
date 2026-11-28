module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box22604_15_start : Option (Grid 12) := box22604_15_startRows.map Grid.ofRows
private theorem box22604_15_start_eq : (some (angleStart row22604Pattern row22604Cuts (209329421742506, 209698857649439))) = box22604_15_start := by decide +kernel

private def box22604_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_start.bind (run row22604Orientation.signs 9 0x215332102153738273518531328021303210))).map Grid.toRows)
private def box22604_15_gram0_run0 : Option (Grid 12) := box22604_15_gram0_run0Rows.map Grid.ofRows
private theorem box22604_15_gram0_run0_eq : (box22604_15_start.bind (run row22604Orientation.signs 9 0x215332102153738273518531328021303210)) = box22604_15_gram0_run0 := by decide +kernel

private theorem box22604_15_gram0_run : box22604_15_start.bind (run row22604Orientation.signs 9 0x215332102153738273518531328021303210) = box22604_15_gram0_run0 :=
  box22604_15_gram0_run0_eq

private def box22604_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram0_run0 0 0 2 3 (55771854394801) false).map Grid.toRows)
private def box22604_15_gram0_left : Option (Grid 12) := box22604_15_gram0_leftRows.map Grid.ofRows
private theorem box22604_15_gram0_left_eq : splitChild? row22604Orientation.signs box22604_15_gram0_run0 0 0 2 3 (55771854394801) false = box22604_15_gram0_left := by decide +kernel

private def box22604_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram0_run0 0 0 2 3 (55771854394801) true).map Grid.toRows)
private def box22604_15_gram0_right : Option (Grid 12) := box22604_15_gram0_rightRows.map Grid.ofRows
private theorem box22604_15_gram0_right_eq : splitChild? row22604Orientation.signs box22604_15_gram0_run0 0 0 2 3 (55771854394801) true = box22604_15_gram0_right := by decide +kernel

private theorem box22604_15_gram1_run : box22604_15_gram0_left.bind (run row22604Orientation.signs 0 0x0) = box22604_15_gram0_left :=
  run_from_zero row22604Orientation.signs 0 box22604_15_gram0_left

private def box22604_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram0_left 0 0 0 9 (53255882663114) false).map Grid.toRows)
private def box22604_15_gram1_left : Option (Grid 12) := box22604_15_gram1_leftRows.map Grid.ofRows
private theorem box22604_15_gram1_left_eq : splitChild? row22604Orientation.signs box22604_15_gram0_left 0 0 0 9 (53255882663114) false = box22604_15_gram1_left := by decide +kernel

private def box22604_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram0_left 0 0 0 9 (53255882663114) true).map Grid.toRows)
private def box22604_15_gram1_right : Option (Grid 12) := box22604_15_gram1_rightRows.map Grid.ofRows
private theorem box22604_15_gram1_right_eq : splitChild? row22604Orientation.signs box22604_15_gram0_left 0 0 0 9 (53255882663114) true = box22604_15_gram1_right := by decide +kernel

private theorem box22604_15_gram2_run : box22604_15_gram1_left.bind (run row22604Orientation.signs 0 0x0) = box22604_15_gram1_left :=
  run_from_zero row22604Orientation.signs 0 box22604_15_gram1_left

private def box22604_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram1_left 0 0 2 3 (42824113174201) false).map Grid.toRows)
private def box22604_15_gram2_left : Option (Grid 12) := box22604_15_gram2_leftRows.map Grid.ofRows
private theorem box22604_15_gram2_left_eq : splitChild? row22604Orientation.signs box22604_15_gram1_left 0 0 2 3 (42824113174201) false = box22604_15_gram2_left := by decide +kernel

private def box22604_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram1_left 0 0 2 3 (42824113174201) true).map Grid.toRows)
private def box22604_15_gram2_right : Option (Grid 12) := box22604_15_gram2_rightRows.map Grid.ofRows
private theorem box22604_15_gram2_right_eq : splitChild? row22604Orientation.signs box22604_15_gram1_left 0 0 2 3 (42824113174201) true = box22604_15_gram2_right := by decide +kernel

private def box22604_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram2_left.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_15_gram3_run0 : Option (Grid 12) := box22604_15_gram3_run0Rows.map Grid.ofRows
private theorem box22604_15_gram3_run0_eq : (box22604_15_gram2_left.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_15_gram3_run0 := by decide +kernel

private theorem box22604_15_gram3_run : box22604_15_gram2_left.bind (run row22604Orientation.signs 2 0x50212130) = box22604_15_gram3_run0 :=
  box22604_15_gram3_run0_eq

private def box22604_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram3_run0 0 0 0 9 (41566127308358) false).map Grid.toRows)
private def box22604_15_gram3_left : Option (Grid 12) := box22604_15_gram3_leftRows.map Grid.ofRows
private theorem box22604_15_gram3_left_eq : splitChild? row22604Orientation.signs box22604_15_gram3_run0 0 0 0 9 (41566127308358) false = box22604_15_gram3_left := by decide +kernel

private def box22604_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram3_run0 0 0 0 9 (41566127308358) true).map Grid.toRows)
private def box22604_15_gram3_right : Option (Grid 12) := box22604_15_gram3_rightRows.map Grid.ofRows
private theorem box22604_15_gram3_right_eq : splitChild? row22604Orientation.signs box22604_15_gram3_run0 0 0 0 9 (41566127308358) true = box22604_15_gram3_right := by decide +kernel

private def box22604_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram3_left.bind (run row22604Orientation.signs 4 0x9830803263909130))).map Grid.toRows)
private def box22604_15_gram4_run0 : Option (Grid 12) := box22604_15_gram4_run0Rows.map Grid.ofRows
private theorem box22604_15_gram4_run0_eq : (box22604_15_gram3_left.bind (run row22604Orientation.signs 4 0x9830803263909130)) = box22604_15_gram4_run0 := by decide +kernel

private theorem box22604_15_gram4_run : box22604_15_gram3_left.bind (run row22604Orientation.signs 4 0x9830803263909130) = box22604_15_gram4_run0 :=
  box22604_15_gram4_run0_eq

private def box22604_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram4_run0 0 0 2 3 (36350242563901) false).map Grid.toRows)
private def box22604_15_gram4_left : Option (Grid 12) := box22604_15_gram4_leftRows.map Grid.ofRows
private theorem box22604_15_gram4_left_eq : splitChild? row22604Orientation.signs box22604_15_gram4_run0 0 0 2 3 (36350242563901) false = box22604_15_gram4_left := by decide +kernel

private def box22604_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram4_run0 0 0 2 3 (36350242563901) true).map Grid.toRows)
private def box22604_15_gram4_right : Option (Grid 12) := box22604_15_gram4_rightRows.map Grid.ofRows
private theorem box22604_15_gram4_right_eq : splitChild? row22604Orientation.signs box22604_15_gram4_run0 0 0 2 3 (36350242563901) true = box22604_15_gram4_right := by decide +kernel

private def box22604_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram4_left.bind (run row22604Orientation.signs 14 0x6193635261526582a05191808296a175853275328032502192302130))).map Grid.toRows)
private def box22604_15_gram5_run0 : Option (Grid 12) := box22604_15_gram5_run0Rows.map Grid.ofRows
private theorem box22604_15_gram5_run0_eq : (box22604_15_gram4_left.bind (run row22604Orientation.signs 14 0x6193635261526582a05191808296a175853275328032502192302130)) = box22604_15_gram5_run0 := by decide +kernel

private theorem box22604_15_gram5_run : box22604_15_gram4_left.bind (run row22604Orientation.signs 14 0x6193635261526582a05191808296a175853275328032502192302130) = box22604_15_gram5_run0 :=
  box22604_15_gram5_run0_eq

private def box22604_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram5_run0 0 0 0 9 (35721249630980) false).map Grid.toRows)
private def box22604_15_gram5_left : Option (Grid 12) := box22604_15_gram5_leftRows.map Grid.ofRows
private theorem box22604_15_gram5_left_eq : splitChild? row22604Orientation.signs box22604_15_gram5_run0 0 0 0 9 (35721249630980) false = box22604_15_gram5_left := by decide +kernel

private def box22604_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram5_run0 0 0 0 9 (35721249630980) true).map Grid.toRows)
private def box22604_15_gram5_right : Option (Grid 12) := box22604_15_gram5_rightRows.map Grid.ofRows
private theorem box22604_15_gram5_right_eq : splitChild? row22604Orientation.signs box22604_15_gram5_run0 0 0 0 9 (35721249630980) true = box22604_15_gram5_right := by decide +kernel

private def box22604_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram5_left.bind (run row22604Orientation.signs 19 0xa286a2858253538285a6a26585326532a89065108296a0959863956263906190953092309130))).map Grid.toRows)
private def box22604_15_gram6_run0 : Option (Grid 12) := box22604_15_gram6_run0Rows.map Grid.ofRows
private theorem box22604_15_gram6_run0_eq : (box22604_15_gram5_left.bind (run row22604Orientation.signs 19 0xa286a2858253538285a6a26585326532a89065108296a0959863956263906190953092309130)) = box22604_15_gram6_run0 := by decide +kernel

private theorem box22604_15_gram6_run : box22604_15_gram5_left.bind (run row22604Orientation.signs 19 0xa286a2858253538285a6a26585326532a89065108296a0959863956263906190953092309130) = box22604_15_gram6_run0 :=
  box22604_15_gram6_run0_eq

def box22604_15_gram6 : Tree 12 := .close 19 0xa286a2858253538285a6a26585326532a89065108296a0959863956263906190953092309130
private theorem box22604_15_gram6_checked : box22604_15_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box22604_15_gram6_run (by decide +kernel)

private def box22604_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram5_right.bind (run row22604Orientation.signs 8 0xa8b273829510a2968296956263909230))).map Grid.toRows)
private def box22604_15_gram7_run0 : Option (Grid 12) := box22604_15_gram7_run0Rows.map Grid.ofRows
private theorem box22604_15_gram7_run0_eq : (box22604_15_gram5_right.bind (run row22604Orientation.signs 8 0xa8b273829510a2968296956263909230)) = box22604_15_gram7_run0 := by decide +kernel

private theorem box22604_15_gram7_run : box22604_15_gram5_right.bind (run row22604Orientation.signs 8 0xa8b273829510a2968296956263909230) = box22604_15_gram7_run0 :=
  box22604_15_gram7_run0_eq

private def box22604_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram7_run0 0 0 2 3 (33113307258751) false).map Grid.toRows)
private def box22604_15_gram7_left : Option (Grid 12) := box22604_15_gram7_leftRows.map Grid.ofRows
private theorem box22604_15_gram7_left_eq : splitChild? row22604Orientation.signs box22604_15_gram7_run0 0 0 2 3 (33113307258751) false = box22604_15_gram7_left := by decide +kernel

private def box22604_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram7_run0 0 0 2 3 (33113307258751) true).map Grid.toRows)
private def box22604_15_gram7_right : Option (Grid 12) := box22604_15_gram7_rightRows.map Grid.ofRows
private theorem box22604_15_gram7_right_eq : splitChild? row22604Orientation.signs box22604_15_gram7_run0 0 0 2 3 (33113307258751) true = box22604_15_gram7_right := by decide +kernel

private def box22604_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram7_left.bind (run row22604Orientation.signs 21 0xa382a362a852a285a2638253a890983085a6a986a38665828532a8908296a095a2759863956263529230))).map Grid.toRows)
private def box22604_15_gram8_run0 : Option (Grid 12) := box22604_15_gram8_run0Rows.map Grid.ofRows
private theorem box22604_15_gram8_run0_eq : (box22604_15_gram7_left.bind (run row22604Orientation.signs 21 0xa382a362a852a285a2638253a890983085a6a986a38665828532a8908296a095a2759863956263529230)) = box22604_15_gram8_run0 := by decide +kernel

private theorem box22604_15_gram8_run : box22604_15_gram7_left.bind (run row22604Orientation.signs 21 0xa382a362a852a285a2638253a890983085a6a986a38665828532a8908296a095a2759863956263529230) = box22604_15_gram8_run0 :=
  box22604_15_gram8_run0_eq

def box22604_15_gram8 : Tree 12 := .close 21 0xa382a362a852a285a2638253a890983085a6a986a38665828532a8908296a095a2759863956263529230
private theorem box22604_15_gram8_checked : box22604_15_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box22604_15_gram8_run (by decide +kernel)

private def box22604_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram7_right.bind (run row22604Orientation.signs 31 0xa263a253a382a352a2968296a986a285a253a35285325321a8909860a3609830a2968296a386a095a2759863215363527532803273215321502192302130))).map Grid.toRows)
private def box22604_15_gram9_run0 : Option (Grid 12) := box22604_15_gram9_run0Rows.map Grid.ofRows
private theorem box22604_15_gram9_run0_eq : (box22604_15_gram7_right.bind (run row22604Orientation.signs 31 0xa263a253a382a352a2968296a986a285a253a35285325321a8909860a3609830a2968296a386a095a2759863215363527532803273215321502192302130)) = box22604_15_gram9_run0 := by decide +kernel

private theorem box22604_15_gram9_run : box22604_15_gram7_right.bind (run row22604Orientation.signs 31 0xa263a253a382a352a2968296a986a285a253a35285325321a8909860a3609830a2968296a386a095a2759863215363527532803273215321502192302130) = box22604_15_gram9_run0 :=
  box22604_15_gram9_run0_eq

def box22604_15_gram9 : Tree 12 := .close 31 0xa263a253a382a352a2968296a986a285a253a35285325321a8909860a3609830a2968296a386a095a2759863215363527532803273215321502192302130
private theorem box22604_15_gram9_checked : box22604_15_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box22604_15_gram9_run (by decide +kernel)

def box22604_15_gram7 : Tree 12 := .split 8 0xa8b273829510a2968296956263909230 2 3 (33113307258751) box22604_15_gram8 box22604_15_gram9
private theorem box22604_15_gram7_checked : box22604_15_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box22604_15_gram7_run box22604_15_gram7_left_eq box22604_15_gram7_right_eq box22604_15_gram8_checked box22604_15_gram9_checked

def box22604_15_gram5 : Tree 12 := .split 14 0x6193635261526582a05191808296a175853275328032502192302130 0 9 (35721249630980) box22604_15_gram6 box22604_15_gram7
private theorem box22604_15_gram5_checked : box22604_15_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box22604_15_gram5_run box22604_15_gram5_left_eq box22604_15_gram5_right_eq box22604_15_gram6_checked box22604_15_gram7_checked

private def box22604_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram4_right.bind (run row22604Orientation.signs 3 0x325121305320))).map Grid.toRows)
private def box22604_15_gram10_run0 : Option (Grid 12) := box22604_15_gram10_run0Rows.map Grid.ofRows
private theorem box22604_15_gram10_run0_eq : (box22604_15_gram4_right.bind (run row22604Orientation.signs 3 0x325121305320)) = box22604_15_gram10_run0 := by decide +kernel

private theorem box22604_15_gram10_run : box22604_15_gram4_right.bind (run row22604Orientation.signs 3 0x325121305320) = box22604_15_gram10_run0 :=
  box22604_15_gram10_run0_eq

def box22604_15_gram10 : Tree 12 := .close 3 0x325121305320
private theorem box22604_15_gram10_checked : box22604_15_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box22604_15_gram10_run (by decide +kernel)

def box22604_15_gram4 : Tree 12 := .split 4 0x9830803263909130 2 3 (36350242563901) box22604_15_gram5 box22604_15_gram10
private theorem box22604_15_gram4_checked : box22604_15_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box22604_15_gram4_run box22604_15_gram4_left_eq box22604_15_gram4_right_eq box22604_15_gram5_checked box22604_15_gram10_checked

private def box22604_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram3_right.bind (run row22604Orientation.signs 2 0x64904390))).map Grid.toRows)
private def box22604_15_gram11_run0 : Option (Grid 12) := box22604_15_gram11_run0Rows.map Grid.ofRows
private theorem box22604_15_gram11_run0_eq : (box22604_15_gram3_right.bind (run row22604Orientation.signs 2 0x64904390)) = box22604_15_gram11_run0 := by decide +kernel

private theorem box22604_15_gram11_run : box22604_15_gram3_right.bind (run row22604Orientation.signs 2 0x64904390) = box22604_15_gram11_run0 :=
  box22604_15_gram11_run0_eq

private def box22604_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram11_run0 0 0 2 3 (36350242563901) false).map Grid.toRows)
private def box22604_15_gram11_left : Option (Grid 12) := box22604_15_gram11_leftRows.map Grid.ofRows
private theorem box22604_15_gram11_left_eq : splitChild? row22604Orientation.signs box22604_15_gram11_run0 0 0 2 3 (36350242563901) false = box22604_15_gram11_left := by decide +kernel

private def box22604_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram11_run0 0 0 2 3 (36350242563901) true).map Grid.toRows)
private def box22604_15_gram11_right : Option (Grid 12) := box22604_15_gram11_rightRows.map Grid.ofRows
private theorem box22604_15_gram11_right_eq : splitChild? row22604Orientation.signs box22604_15_gram11_run0 0 0 2 3 (36350242563901) true = box22604_15_gram11_right := by decide +kernel

private def box22604_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram11_left.bind (run row22604Orientation.signs 18 0xa27571949764635275326540403143919130a8b254719180a29671828032502192302130))).map Grid.toRows)
private def box22604_15_gram12_run0 : Option (Grid 12) := box22604_15_gram12_run0Rows.map Grid.ofRows
private theorem box22604_15_gram12_run0_eq : (box22604_15_gram11_left.bind (run row22604Orientation.signs 18 0xa27571949764635275326540403143919130a8b254719180a29671828032502192302130)) = box22604_15_gram12_run0 := by decide +kernel

private theorem box22604_15_gram12_run : box22604_15_gram11_left.bind (run row22604Orientation.signs 18 0xa27571949764635275326540403143919130a8b254719180a29671828032502192302130) = box22604_15_gram12_run0 :=
  box22604_15_gram12_run0_eq

private def box22604_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram12_run0 0 0 0 9 (47411004985736) false).map Grid.toRows)
private def box22604_15_gram12_left : Option (Grid 12) := box22604_15_gram12_leftRows.map Grid.ofRows
private theorem box22604_15_gram12_left_eq : splitChild? row22604Orientation.signs box22604_15_gram12_run0 0 0 0 9 (47411004985736) false = box22604_15_gram12_left := by decide +kernel

private def box22604_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram12_run0 0 0 0 9 (47411004985736) true).map Grid.toRows)
private def box22604_15_gram12_right : Option (Grid 12) := box22604_15_gram12_rightRows.map Grid.ofRows
private theorem box22604_15_gram12_right_eq : splitChild? row22604Orientation.signs box22604_15_gram12_run0 0 0 0 9 (47411004985736) true = box22604_15_gram12_right := by decide +kernel

private def box22604_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram12_left.bind (run row22604Orientation.signs 32 0xa685a85365a2a3825382a362a832853285a6a253825365a285a6a386a895a2539540654085a6a386a893a352853254719541534165409510a296a386a275719497649863a36275325471974173414031649063904390983092309130))).map Grid.toRows)
private def box22604_15_gram13_run0 : Option (Grid 12) := box22604_15_gram13_run0Rows.map Grid.ofRows
private theorem box22604_15_gram13_run0_eq : (box22604_15_gram12_left.bind (run row22604Orientation.signs 32 0xa685a85365a2a3825382a362a832853285a6a253825365a285a6a386a895a2539540654085a6a386a893a352853254719541534165409510a296a386a275719497649863a36275325471974173414031649063904390983092309130)) = box22604_15_gram13_run0 := by decide +kernel

private def box22604_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram13_run0.bind (run row22604Orientation.signs 14 0xa685a85365a2a3825382a362a832853285a6a253825365a285a6a386))).map Grid.toRows)
private def box22604_15_gram13_run32 : Option (Grid 12) := box22604_15_gram13_run32Rows.map Grid.ofRows
private theorem box22604_15_gram13_run32_eq : (box22604_15_gram13_run0.bind (run row22604Orientation.signs 14 0xa685a85365a2a3825382a362a832853285a6a253825365a285a6a386)) = box22604_15_gram13_run32 := by decide +kernel

private theorem box22604_15_gram13_run : box22604_15_gram12_left.bind (run row22604Orientation.signs 46 0xa685a85365a2a3825382a362a832853285a6a253825365a285a6a386a895a2539540654085a6a386a893a352853254719541534165409510a296a386a275719497649863a36275325471974173414031649063904390983092309130) = box22604_15_gram13_run32 :=
  run_from_eq row22604Orientation.signs 32 14 0xa685a85365a2a3825382a362a832853285a6a253825365a285a6a386a895a2539540654085a6a386a893a352853254719541534165409510a296a386a275719497649863a36275325471974173414031649063904390983092309130 box22604_15_gram13_run0_eq (box22604_15_gram13_run32_eq)

def box22604_15_gram13 : Tree 12 := .close 46 0xa685a85365a2a3825382a362a832853285a6a253825365a285a6a386a895a2539540654085a6a386a893a352853254719541534165409510a296a386a275719497649863a36275325471974173414031649063904390983092309130
private theorem box22604_15_gram13_checked : box22604_15_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box22604_15_gram13_run (by decide +kernel)

private def box22604_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram12_right.bind (run row22604Orientation.signs 31 0x8253538285a6825365a2853285a6a253a83253414390a386a395a893a352403195409510a296a386a275a362753254719541734163904390983092309130))).map Grid.toRows)
private def box22604_15_gram14_run0 : Option (Grid 12) := box22604_15_gram14_run0Rows.map Grid.ofRows
private theorem box22604_15_gram14_run0_eq : (box22604_15_gram12_right.bind (run row22604Orientation.signs 31 0x8253538285a6825365a2853285a6a253a83253414390a386a395a893a352403195409510a296a386a275a362753254719541734163904390983092309130)) = box22604_15_gram14_run0 := by decide +kernel

private theorem box22604_15_gram14_run : box22604_15_gram12_right.bind (run row22604Orientation.signs 31 0x8253538285a6825365a2853285a6a253a83253414390a386a395a893a352403195409510a296a386a275a362753254719541734163904390983092309130) = box22604_15_gram14_run0 :=
  box22604_15_gram14_run0_eq

def box22604_15_gram14 : Tree 12 := .close 31 0x8253538285a6825365a2853285a6a253a83253414390a386a395a893a352403195409510a296a386a275a362753254719541734163904390983092309130
private theorem box22604_15_gram14_checked : box22604_15_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box22604_15_gram14_run (by decide +kernel)

def box22604_15_gram12 : Tree 12 := .split 18 0xa27571949764635275326540403143919130a8b254719180a29671828032502192302130 0 9 (47411004985736) box22604_15_gram13 box22604_15_gram14
private theorem box22604_15_gram12_checked : box22604_15_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box22604_15_gram12_run box22604_15_gram12_left_eq box22604_15_gram12_right_eq box22604_15_gram13_checked box22604_15_gram14_checked

private def box22604_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram11_right.bind (run row22604Orientation.signs 3 0x325121305320))).map Grid.toRows)
private def box22604_15_gram15_run0 : Option (Grid 12) := box22604_15_gram15_run0Rows.map Grid.ofRows
private theorem box22604_15_gram15_run0_eq : (box22604_15_gram11_right.bind (run row22604Orientation.signs 3 0x325121305320)) = box22604_15_gram15_run0 := by decide +kernel

private theorem box22604_15_gram15_run : box22604_15_gram11_right.bind (run row22604Orientation.signs 3 0x325121305320) = box22604_15_gram15_run0 :=
  box22604_15_gram15_run0_eq

def box22604_15_gram15 : Tree 12 := .close 3 0x325121305320
private theorem box22604_15_gram15_checked : box22604_15_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box22604_15_gram15_run (by decide +kernel)

def box22604_15_gram11 : Tree 12 := .split 2 0x64904390 2 3 (36350242563901) box22604_15_gram12 box22604_15_gram15
private theorem box22604_15_gram11_checked : box22604_15_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_15_gram11_run box22604_15_gram11_left_eq box22604_15_gram11_right_eq box22604_15_gram12_checked box22604_15_gram15_checked

def box22604_15_gram3 : Tree 12 := .split 2 0x50212130 0 9 (41566127308358) box22604_15_gram4 box22604_15_gram11
private theorem box22604_15_gram3_checked : box22604_15_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_15_gram3_run box22604_15_gram3_left_eq box22604_15_gram3_right_eq box22604_15_gram4_checked box22604_15_gram11_checked

private def box22604_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_15_gram16_run0 : Option (Grid 12) := box22604_15_gram16_run0Rows.map Grid.ofRows
private theorem box22604_15_gram16_run0_eq : (box22604_15_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_15_gram16_run0 := by decide +kernel

private theorem box22604_15_gram16_run : box22604_15_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_15_gram16_run0 :=
  box22604_15_gram16_run0_eq

def box22604_15_gram16 : Tree 12 := .close 2 0x50212130
private theorem box22604_15_gram16_checked : box22604_15_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_15_gram16_run (by decide +kernel)

def box22604_15_gram2 : Tree 12 := .split 0 0x0 2 3 (42824113174201) box22604_15_gram3 box22604_15_gram16
private theorem box22604_15_gram2_checked : box22604_15_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_15_gram2_run box22604_15_gram2_left_eq box22604_15_gram2_right_eq box22604_15_gram3_checked box22604_15_gram16_checked

private def box22604_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram1_right.bind (run row22604Orientation.signs 6 0x547195415431439191309140))).map Grid.toRows)
private def box22604_15_gram17_run0 : Option (Grid 12) := box22604_15_gram17_run0Rows.map Grid.ofRows
private theorem box22604_15_gram17_run0_eq : (box22604_15_gram1_right.bind (run row22604Orientation.signs 6 0x547195415431439191309140)) = box22604_15_gram17_run0 := by decide +kernel

private theorem box22604_15_gram17_run : box22604_15_gram1_right.bind (run row22604Orientation.signs 6 0x547195415431439191309140) = box22604_15_gram17_run0 :=
  box22604_15_gram17_run0_eq

private def box22604_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram17_run0 0 0 2 3 (42824113174201) false).map Grid.toRows)
private def box22604_15_gram17_left : Option (Grid 12) := box22604_15_gram17_leftRows.map Grid.ofRows
private theorem box22604_15_gram17_left_eq : splitChild? row22604Orientation.signs box22604_15_gram17_run0 0 0 2 3 (42824113174201) false = box22604_15_gram17_left := by decide +kernel

private def box22604_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram17_run0 0 0 2 3 (42824113174201) true).map Grid.toRows)
private def box22604_15_gram17_right : Option (Grid 12) := box22604_15_gram17_rightRows.map Grid.ofRows
private theorem box22604_15_gram17_right_eq : splitChild? row22604Orientation.signs box22604_15_gram17_run0 0 0 2 3 (42824113174201) true = box22604_15_gram17_right := by decide +kernel

private def box22604_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram17_left.bind (run row22604Orientation.signs 32 0x719497536352953140314351534154717194975343909540547153415431403143907194975395314031502143515341547171949753215365828532753280325341953143902130))).map Grid.toRows)
private def box22604_15_gram18_run0 : Option (Grid 12) := box22604_15_gram18_run0Rows.map Grid.ofRows
private theorem box22604_15_gram18_run0_eq : (box22604_15_gram17_left.bind (run row22604Orientation.signs 32 0x719497536352953140314351534154717194975343909540547153415431403143907194975395314031502143515341547171949753215365828532753280325341953143902130)) = box22604_15_gram18_run0 := by decide +kernel

private def box22604_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram18_run0.bind (run row22604Orientation.signs 4 0x7194975363529531))).map Grid.toRows)
private def box22604_15_gram18_run32 : Option (Grid 12) := box22604_15_gram18_run32Rows.map Grid.ofRows
private theorem box22604_15_gram18_run32_eq : (box22604_15_gram18_run0.bind (run row22604Orientation.signs 4 0x7194975363529531)) = box22604_15_gram18_run32 := by decide +kernel

private theorem box22604_15_gram18_run : box22604_15_gram17_left.bind (run row22604Orientation.signs 36 0x719497536352953140314351534154717194975343909540547153415431403143907194975395314031502143515341547171949753215365828532753280325341953143902130) = box22604_15_gram18_run32 :=
  run_from_eq row22604Orientation.signs 32 4 0x719497536352953140314351534154717194975343909540547153415431403143907194975395314031502143515341547171949753215365828532753280325341953143902130 box22604_15_gram18_run0_eq (box22604_15_gram18_run32_eq)

private def box22604_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram18_run32 0 0 0 9 (64945638017870) false).map Grid.toRows)
private def box22604_15_gram18_left : Option (Grid 12) := box22604_15_gram18_leftRows.map Grid.ofRows
private theorem box22604_15_gram18_left_eq : splitChild? row22604Orientation.signs box22604_15_gram18_run32 0 0 0 9 (64945638017870) false = box22604_15_gram18_left := by decide +kernel

private def box22604_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram18_run32 0 0 0 9 (64945638017870) true).map Grid.toRows)
private def box22604_15_gram18_right : Option (Grid 12) := box22604_15_gram18_rightRows.map Grid.ofRows
private theorem box22604_15_gram18_right_eq : splitChild? row22604Orientation.signs box22604_15_gram18_run32 0 0 0 9 (64945638017870) true = box22604_15_gram18_right := by decide +kernel

private def box22604_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram18_left.bind (run row22604Orientation.signs 32 0x40315021439071949753a0525471974153419531403143909540a2757194975375325471974173415341953140316490439095407194975375325471974173415341953140314390954071949753215353419531403143909540a2969741534140316390439092309130))).map Grid.toRows)
private def box22604_15_gram19_run0 : Option (Grid 12) := box22604_15_gram19_run0Rows.map Grid.ofRows
private theorem box22604_15_gram19_run0_eq : (box22604_15_gram18_left.bind (run row22604Orientation.signs 32 0x40315021439071949753a0525471974153419531403143909540a2757194975375325471974173415341953140316490439095407194975375325471974173415341953140314390954071949753215353419531403143909540a2969741534140316390439092309130)) = box22604_15_gram19_run0 := by decide +kernel

private def box22604_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram19_run0.bind (run row22604Orientation.signs 21 0x40315021439071949753a0525471974153419531403143909540a2757194975375325471974173415341))).map Grid.toRows)
private def box22604_15_gram19_run32 : Option (Grid 12) := box22604_15_gram19_run32Rows.map Grid.ofRows
private theorem box22604_15_gram19_run32_eq : (box22604_15_gram19_run0.bind (run row22604Orientation.signs 21 0x40315021439071949753a0525471974153419531403143909540a2757194975375325471974173415341)) = box22604_15_gram19_run32 := by decide +kernel

private theorem box22604_15_gram19_run : box22604_15_gram18_left.bind (run row22604Orientation.signs 53 0x40315021439071949753a0525471974153419531403143909540a2757194975375325471974173415341953140316490439095407194975375325471974173415341953140314390954071949753215353419531403143909540a2969741534140316390439092309130) = box22604_15_gram19_run32 :=
  run_from_eq row22604Orientation.signs 32 21 0x40315021439071949753a0525471974153419531403143909540a2757194975375325471974173415341953140316490439095407194975375325471974173415341953140314390954071949753215353419531403143909540a2969741534140316390439092309130 box22604_15_gram19_run0_eq (box22604_15_gram19_run32_eq)

private def box22604_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram19_run32 0 0 2 3 (36350242563901) false).map Grid.toRows)
private def box22604_15_gram19_left : Option (Grid 12) := box22604_15_gram19_leftRows.map Grid.ofRows
private theorem box22604_15_gram19_left_eq : splitChild? row22604Orientation.signs box22604_15_gram19_run32 0 0 2 3 (36350242563901) false = box22604_15_gram19_left := by decide +kernel

private def box22604_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_15_gram19_run32 0 0 2 3 (36350242563901) true).map Grid.toRows)
private def box22604_15_gram19_right : Option (Grid 12) := box22604_15_gram19_rightRows.map Grid.ofRows
private theorem box22604_15_gram19_right_eq : splitChild? row22604Orientation.signs box22604_15_gram19_run32 0 0 2 3 (36350242563901) true = box22604_15_gram19_right := by decide +kernel

private def box22604_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram19_left.bind (run row22604Orientation.signs 32 0x912092a6a953a253a3825382a832953185a6a39595a3a893a2538253534195314390654085a6a386a395a3525471534195314031a890439095406540a296a09571949753a362635298327532803254714351974173415341953192314031502143909540654092302130))).map Grid.toRows)
private def box22604_15_gram20_run0 : Option (Grid 12) := box22604_15_gram20_run0Rows.map Grid.ofRows
private theorem box22604_15_gram20_run0_eq : (box22604_15_gram19_left.bind (run row22604Orientation.signs 32 0x912092a6a953a253a3825382a832953185a6a39595a3a893a2538253534195314390654085a6a386a395a3525471534195314031a890439095406540a296a09571949753a362635298327532803254714351974173415341953192314031502143909540654092302130)) = box22604_15_gram20_run0 := by decide +kernel

private def box22604_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram20_run0.bind (run row22604Orientation.signs 21 0x912092a6a953a253a3825382a832953185a6a39595a3a893a2538253534195314390654085a6a386a395))).map Grid.toRows)
private def box22604_15_gram20_run32 : Option (Grid 12) := box22604_15_gram20_run32Rows.map Grid.ofRows
private theorem box22604_15_gram20_run32_eq : (box22604_15_gram20_run0.bind (run row22604Orientation.signs 21 0x912092a6a953a253a3825382a832953185a6a39595a3a893a2538253534195314390654085a6a386a395)) = box22604_15_gram20_run32 := by decide +kernel

private theorem box22604_15_gram20_run : box22604_15_gram19_left.bind (run row22604Orientation.signs 53 0x912092a6a953a253a3825382a832953185a6a39595a3a893a2538253534195314390654085a6a386a395a3525471534195314031a890439095406540a296a09571949753a362635298327532803254714351974173415341953192314031502143909540654092302130) = box22604_15_gram20_run32 :=
  run_from_eq row22604Orientation.signs 32 21 0x912092a6a953a253a3825382a832953185a6a39595a3a893a2538253534195314390654085a6a386a395a3525471534195314031a890439095406540a296a09571949753a362635298327532803254714351974173415341953192314031502143909540654092302130 box22604_15_gram20_run0_eq (box22604_15_gram20_run32_eq)

def box22604_15_gram20 : Tree 12 := .close 53 0x912092a6a953a253a3825382a832953185a6a39595a3a893a2538253534195314390654085a6a386a395a3525471534195314031a890439095406540a296a09571949753a362635298327532803254714351974173415341953192314031502143909540654092302130
private theorem box22604_15_gram20_checked : box22604_15_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box22604_15_gram20_run (by decide +kernel)

private def box22604_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram19_right.bind (run row22604Orientation.signs 3 0x325121305320))).map Grid.toRows)
private def box22604_15_gram21_run0 : Option (Grid 12) := box22604_15_gram21_run0Rows.map Grid.ofRows
private theorem box22604_15_gram21_run0_eq : (box22604_15_gram19_right.bind (run row22604Orientation.signs 3 0x325121305320)) = box22604_15_gram21_run0 := by decide +kernel

private theorem box22604_15_gram21_run : box22604_15_gram19_right.bind (run row22604Orientation.signs 3 0x325121305320) = box22604_15_gram21_run0 :=
  box22604_15_gram21_run0_eq

def box22604_15_gram21 : Tree 12 := .close 3 0x325121305320
private theorem box22604_15_gram21_checked : box22604_15_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box22604_15_gram21_run (by decide +kernel)

def box22604_15_gram19 : Tree 12 := .split 53 0x40315021439071949753a0525471974153419531403143909540a2757194975375325471974173415341953140316490439095407194975375325471974173415341953140314390954071949753215353419531403143909540a2969741534140316390439092309130 2 3 (36350242563901) box22604_15_gram20 box22604_15_gram21
private theorem box22604_15_gram19_checked : box22604_15_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box22604_15_gram19_run box22604_15_gram19_left_eq box22604_15_gram19_right_eq box22604_15_gram20_checked box22604_15_gram21_checked

private def box22604_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram18_right.bind (run row22604Orientation.signs 32 0xa953a382954153415431a8904390a980983080a6a29698a5a09595a3a893a093a953a25382535471534195314031439085a6a38698a5a395719497536352a83254714351974195417341534154314031a89043909540654085a6a386a395a095a27571949753a8b2a352a05275325471435197419541734153415431503140314390a296a27571949753a3627532547197419541734153415431403164906390439092309130))).map Grid.toRows)
private def box22604_15_gram22_run0 : Option (Grid 12) := box22604_15_gram22_run0Rows.map Grid.ofRows
private theorem box22604_15_gram22_run0_eq : (box22604_15_gram18_right.bind (run row22604Orientation.signs 32 0xa953a382954153415431a8904390a980983080a6a29698a5a09595a3a893a093a953a25382535471534195314031439085a6a38698a5a395719497536352a83254714351974195417341534154314031a89043909540654085a6a386a395a095a27571949753a8b2a352a05275325471435197419541734153415431503140314390a296a27571949753a3627532547197419541734153415431403164906390439092309130)) = box22604_15_gram22_run0 := by decide +kernel

private def box22604_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram22_run0.bind (run row22604Orientation.signs 32 0xa953a382954153415431a8904390a980983080a6a29698a5a09595a3a893a093a953a25382535471534195314031439085a6a38698a5a395719497536352a83254714351974195417341534154314031a89043909540654085a6a386a395a095a27571949753))).map Grid.toRows)
private def box22604_15_gram22_run32 : Option (Grid 12) := box22604_15_gram22_run32Rows.map Grid.ofRows
private theorem box22604_15_gram22_run32_eq : (box22604_15_gram22_run0.bind (run row22604Orientation.signs 32 0xa953a382954153415431a8904390a980983080a6a29698a5a09595a3a893a093a953a25382535471534195314031439085a6a38698a5a395719497536352a83254714351974195417341534154314031a89043909540654085a6a386a395a095a27571949753)) = box22604_15_gram22_run32 := by decide +kernel

private def box22604_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram22_run32.bind (run row22604Orientation.signs 19 0xa953a382954153415431a8904390a980983080a6a29698a5a09595a3a893a093a953a2538253))).map Grid.toRows)
private def box22604_15_gram22_run64 : Option (Grid 12) := box22604_15_gram22_run64Rows.map Grid.ofRows
private theorem box22604_15_gram22_run64_eq : (box22604_15_gram22_run32.bind (run row22604Orientation.signs 19 0xa953a382954153415431a8904390a980983080a6a29698a5a09595a3a893a093a953a2538253)) = box22604_15_gram22_run64 := by decide +kernel

private theorem box22604_15_gram22_run : box22604_15_gram18_right.bind (run row22604Orientation.signs 83 0xa953a382954153415431a8904390a980983080a6a29698a5a09595a3a893a093a953a25382535471534195314031439085a6a38698a5a395719497536352a83254714351974195417341534154314031a89043909540654085a6a386a395a095a27571949753a8b2a352a05275325471435197419541734153415431503140314390a296a27571949753a3627532547197419541734153415431403164906390439092309130) = box22604_15_gram22_run64 :=
  run_from_eq row22604Orientation.signs 32 51 0xa953a382954153415431a8904390a980983080a6a29698a5a09595a3a893a093a953a25382535471534195314031439085a6a38698a5a395719497536352a83254714351974195417341534154314031a89043909540654085a6a386a395a095a27571949753a8b2a352a05275325471435197419541734153415431503140314390a296a27571949753a3627532547197419541734153415431403164906390439092309130 box22604_15_gram22_run0_eq (run_from_eq row22604Orientation.signs 32 19 0xa953a382954153415431a8904390a980983080a6a29698a5a09595a3a893a093a953a25382535471534195314031439085a6a38698a5a395719497536352a83254714351974195417341534154314031a89043909540654085a6a386a395a095a27571949753 box22604_15_gram22_run32_eq (box22604_15_gram22_run64_eq))

def box22604_15_gram22 : Tree 12 := .close 83 0xa953a382954153415431a8904390a980983080a6a29698a5a09595a3a893a093a953a25382535471534195314031439085a6a38698a5a395719497536352a83254714351974195417341534154314031a89043909540654085a6a386a395a095a27571949753a8b2a352a05275325471435197419541734153415431503140314390a296a27571949753a3627532547197419541734153415431403164906390439092309130
private theorem box22604_15_gram22_checked : box22604_15_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box22604_15_gram22_run (by decide +kernel)

def box22604_15_gram18 : Tree 12 := .split 36 0x719497536352953140314351534154717194975343909540547153415431403143907194975395314031502143515341547171949753215365828532753280325341953143902130 0 9 (64945638017870) box22604_15_gram19 box22604_15_gram22
private theorem box22604_15_gram18_checked : box22604_15_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box22604_15_gram18_run box22604_15_gram18_left_eq box22604_15_gram18_right_eq box22604_15_gram19_checked box22604_15_gram22_checked

private def box22604_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram17_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_15_gram23_run0 : Option (Grid 12) := box22604_15_gram23_run0Rows.map Grid.ofRows
private theorem box22604_15_gram23_run0_eq : (box22604_15_gram17_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_15_gram23_run0 := by decide +kernel

private theorem box22604_15_gram23_run : box22604_15_gram17_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_15_gram23_run0 :=
  box22604_15_gram23_run0_eq

def box22604_15_gram23 : Tree 12 := .close 2 0x50212130
private theorem box22604_15_gram23_checked : box22604_15_gram23.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box22604_15_gram23_run (by decide +kernel)

def box22604_15_gram17 : Tree 12 := .split 6 0x547195415431439191309140 2 3 (42824113174201) box22604_15_gram18 box22604_15_gram23
private theorem box22604_15_gram17_checked : box22604_15_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_15_gram17_run box22604_15_gram17_left_eq box22604_15_gram17_right_eq box22604_15_gram18_checked box22604_15_gram23_checked

def box22604_15_gram1 : Tree 12 := .split 0 0x0 0 9 (53255882663114) box22604_15_gram2 box22604_15_gram17
private theorem box22604_15_gram1_checked : box22604_15_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_15_gram1_run box22604_15_gram1_left_eq box22604_15_gram1_right_eq box22604_15_gram2_checked box22604_15_gram17_checked

private def box22604_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_15_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_15_gram24_run0 : Option (Grid 12) := box22604_15_gram24_run0Rows.map Grid.ofRows
private theorem box22604_15_gram24_run0_eq : (box22604_15_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_15_gram24_run0 := by decide +kernel

private theorem box22604_15_gram24_run : box22604_15_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_15_gram24_run0 :=
  box22604_15_gram24_run0_eq

def box22604_15_gram24 : Tree 12 := .close 1 0x3120
private theorem box22604_15_gram24_checked : box22604_15_gram24.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_15_gram24_run (by decide +kernel)

def box22604_15_gram0 : Tree 12 := .split 9 0x215332102153738273518531328021303210 2 3 (55771854394801) box22604_15_gram1 box22604_15_gram24
private theorem box22604_15_gram0_checked : box22604_15_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_15_start = true :=
  Tree.checkToFrom_split_eq box22604_15_gram0_run box22604_15_gram0_left_eq box22604_15_gram0_right_eq box22604_15_gram1_checked box22604_15_gram24_checked

def box22604_15 : CoherenceTree 12 := .box box22604_15_gram0

theorem box22604_15_checked : box22604_15.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22604_15_gram0)
    box22604_15_start_eq box22604_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
