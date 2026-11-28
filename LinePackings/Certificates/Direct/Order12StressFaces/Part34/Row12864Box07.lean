module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12864_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12864_7_start : Option (Grid 12) := box12864_7_startRows.map Grid.ofRows
private theorem box12864_7_start_eq : (some (angleStart row12864Pattern row12864Cuts (206373934487043, 206743370393976))) = box12864_7_start := by decide +kernel

private def box12864_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_start.bind (run row12864Orientation.signs 16 0x2130321091a272a1213032108295ba7540312130321075ba85b743b763b4b173))).map Grid.toRows)
private def box12864_7_gram0_run0 : Option (Grid 12) := box12864_7_gram0_run0Rows.map Grid.ofRows
private theorem box12864_7_gram0_run0_eq : (box12864_7_start.bind (run row12864Orientation.signs 16 0x2130321091a272a1213032108295ba7540312130321075ba85b743b763b4b173)) = box12864_7_gram0_run0 := by decide +kernel

private theorem box12864_7_gram0_run : box12864_7_start.bind (run row12864Orientation.signs 16 0x2130321091a272a1213032108295ba7540312130321075ba85b743b763b4b173) = box12864_7_gram0_run0 :=
  box12864_7_gram0_run0_eq

private def box12864_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram0_run0 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box12864_7_gram0_left : Option (Grid 12) := box12864_7_gram0_leftRows.map Grid.ofRows
private theorem box12864_7_gram0_left_eq : splitChild? row12864Orientation.signs box12864_7_gram0_run0 0 0 4 6 (-113944985933378) false = box12864_7_gram0_left := by decide +kernel

private def box12864_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram0_run0 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box12864_7_gram0_right : Option (Grid 12) := box12864_7_gram0_rightRows.map Grid.ofRows
private theorem box12864_7_gram0_right_eq : splitChild? row12864Orientation.signs box12864_7_gram0_run0 0 0 4 6 (-113944985933378) true = box12864_7_gram0_right := by decide +kernel

private def box12864_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram0_left.bind (run row12864Orientation.signs 4 0x403143b663b465a4))).map Grid.toRows)
private def box12864_7_gram1_run0 : Option (Grid 12) := box12864_7_gram1_run0Rows.map Grid.ofRows
private theorem box12864_7_gram1_run0_eq : (box12864_7_gram0_left.bind (run row12864Orientation.signs 4 0x403143b663b465a4)) = box12864_7_gram1_run0 := by decide +kernel

private theorem box12864_7_gram1_run : box12864_7_gram0_left.bind (run row12864Orientation.signs 4 0x403143b663b465a4) = box12864_7_gram1_run0 :=
  box12864_7_gram1_run0_eq

private def box12864_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram1_run0 0 0 5 6 (76548294552133) false).map Grid.toRows)
private def box12864_7_gram1_left : Option (Grid 12) := box12864_7_gram1_leftRows.map Grid.ofRows
private theorem box12864_7_gram1_left_eq : splitChild? row12864Orientation.signs box12864_7_gram1_run0 0 0 5 6 (76548294552133) false = box12864_7_gram1_left := by decide +kernel

private def box12864_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram1_run0 0 0 5 6 (76548294552133) true).map Grid.toRows)
private def box12864_7_gram1_right : Option (Grid 12) := box12864_7_gram1_rightRows.map Grid.ofRows
private theorem box12864_7_gram1_right_eq : splitChild? row12864Orientation.signs box12864_7_gram1_run0 0 0 5 6 (76548294552133) true = box12864_7_gram1_right := by decide +kernel

private def box12864_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram1_left.bind (run row12864Orientation.signs 5 0xba7565b2b1a275bab265))).map Grid.toRows)
private def box12864_7_gram2_run0 : Option (Grid 12) := box12864_7_gram2_run0Rows.map Grid.ofRows
private theorem box12864_7_gram2_run0_eq : (box12864_7_gram1_left.bind (run row12864Orientation.signs 5 0xba7565b2b1a275bab265)) = box12864_7_gram2_run0 := by decide +kernel

private theorem box12864_7_gram2_run : box12864_7_gram1_left.bind (run row12864Orientation.signs 5 0xba7565b2b1a275bab265) = box12864_7_gram2_run0 :=
  box12864_7_gram2_run0_eq

private def box12864_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram2_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box12864_7_gram2_left : Option (Grid 12) := box12864_7_gram2_leftRows.map Grid.ofRows
private theorem box12864_7_gram2_left_eq : splitChild? row12864Orientation.signs box12864_7_gram2_run0 0 0 4 6 (-160344178163677) false = box12864_7_gram2_left := by decide +kernel

private def box12864_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram2_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box12864_7_gram2_right : Option (Grid 12) := box12864_7_gram2_rightRows.map Grid.ofRows
private theorem box12864_7_gram2_right_eq : splitChild? row12864Orientation.signs box12864_7_gram2_run0 0 0 4 6 (-160344178163677) true = box12864_7_gram2_right := by decide +kernel

private def box12864_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram2_left.bind (run row12864Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12864_7_gram3_run0 : Option (Grid 12) := box12864_7_gram3_run0Rows.map Grid.ofRows
private theorem box12864_7_gram3_run0_eq : (box12864_7_gram2_left.bind (run row12864Orientation.signs 1 0xb264)) = box12864_7_gram3_run0 := by decide +kernel

private theorem box12864_7_gram3_run : box12864_7_gram2_left.bind (run row12864Orientation.signs 1 0xb264) = box12864_7_gram3_run0 :=
  box12864_7_gram3_run0_eq

def box12864_7_gram3 : Tree 12 := .close 1 0xb264
private theorem box12864_7_gram3_checked : box12864_7_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box12864_7_gram3_run (by decide +kernel)

private def box12864_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram2_right.bind (run row12864Orientation.signs 32 0xb782873272b1b261823172312130321082b681b621b686b461b4b1622130321021b661b4b164b1a22130321021a96194a96487b391a2a67161b46194a964a654))).map Grid.toRows)
private def box12864_7_gram4_run0 : Option (Grid 12) := box12864_7_gram4_run0Rows.map Grid.ofRows
private theorem box12864_7_gram4_run0_eq : (box12864_7_gram2_right.bind (run row12864Orientation.signs 32 0xb782873272b1b261823172312130321082b681b621b686b461b4b1622130321021b661b4b164b1a22130321021a96194a96487b391a2a67161b46194a964a654)) = box12864_7_gram4_run0 := by decide +kernel

private theorem box12864_7_gram4_run : box12864_7_gram2_right.bind (run row12864Orientation.signs 32 0xb782873272b1b261823172312130321082b681b621b686b461b4b1622130321021b661b4b164b1a22130321021a96194a96487b391a2a67161b46194a964a654) = box12864_7_gram4_run0 :=
  box12864_7_gram4_run0_eq

def box12864_7_gram4 : Tree 12 := .close 32 0xb782873272b1b261823172312130321082b681b621b686b461b4b1622130321021b661b4b164b1a22130321021a96194a96487b391a2a67161b46194a964a654
private theorem box12864_7_gram4_checked : box12864_7_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box12864_7_gram4_run (by decide +kernel)

def box12864_7_gram2 : Tree 12 := .split 5 0xba7565b2b1a275bab265 4 6 (-160344178163677) box12864_7_gram3 box12864_7_gram4
private theorem box12864_7_gram2_checked : box12864_7_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12864_7_gram2_run box12864_7_gram2_left_eq box12864_7_gram2_right_eq box12864_7_gram3_checked box12864_7_gram4_checked

private def box12864_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram1_right.bind (run row12864Orientation.signs 13 0x6532321021a9a9645364a65464535362324043b7746542655364))).map Grid.toRows)
private def box12864_7_gram5_run0 : Option (Grid 12) := box12864_7_gram5_run0Rows.map Grid.ofRows
private theorem box12864_7_gram5_run0_eq : (box12864_7_gram1_right.bind (run row12864Orientation.signs 13 0x6532321021a9a9645364a65464535362324043b7746542655364)) = box12864_7_gram5_run0 := by decide +kernel

private theorem box12864_7_gram5_run : box12864_7_gram1_right.bind (run row12864Orientation.signs 13 0x6532321021a9a9645364a65464535362324043b7746542655364) = box12864_7_gram5_run0 :=
  box12864_7_gram5_run0_eq

def box12864_7_gram5 : Tree 12 := .close 13 0x6532321021a9a9645364a65464535362324043b7746542655364
private theorem box12864_7_gram5_checked : box12864_7_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_7_gram5_run (by decide +kernel)

def box12864_7_gram1 : Tree 12 := .split 4 0x403143b663b465a4 5 6 (76548294552133) box12864_7_gram2 box12864_7_gram5
private theorem box12864_7_gram1_checked : box12864_7_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_7_gram1_run box12864_7_gram1_left_eq box12864_7_gram1_right_eq box12864_7_gram2_checked box12864_7_gram5_checked

private theorem box12864_7_gram6_run : box12864_7_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_7_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_7_gram0_right

private def box12864_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram0_right 0 0 5 6 (103216913075589) false).map Grid.toRows)
private def box12864_7_gram6_left : Option (Grid 12) := box12864_7_gram6_leftRows.map Grid.ofRows
private theorem box12864_7_gram6_left_eq : splitChild? row12864Orientation.signs box12864_7_gram0_right 0 0 5 6 (103216913075589) false = box12864_7_gram6_left := by decide +kernel

private def box12864_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram0_right 0 0 5 6 (103216913075589) true).map Grid.toRows)
private def box12864_7_gram6_right : Option (Grid 12) := box12864_7_gram6_rightRows.map Grid.ofRows
private theorem box12864_7_gram6_right_eq : splitChild? row12864Orientation.signs box12864_7_gram0_right 0 0 5 6 (103216913075589) true = box12864_7_gram6_right := by decide +kernel

private def box12864_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram6_left.bind (run row12864Orientation.signs 2 0xb1a2b265))).map Grid.toRows)
private def box12864_7_gram7_run0 : Option (Grid 12) := box12864_7_gram7_run0Rows.map Grid.ofRows
private theorem box12864_7_gram7_run0_eq : (box12864_7_gram6_left.bind (run row12864Orientation.signs 2 0xb1a2b265)) = box12864_7_gram7_run0 := by decide +kernel

private theorem box12864_7_gram7_run : box12864_7_gram6_left.bind (run row12864Orientation.signs 2 0xb1a2b265) = box12864_7_gram7_run0 :=
  box12864_7_gram7_run0_eq

private def box12864_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram7_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box12864_7_gram7_left : Option (Grid 12) := box12864_7_gram7_leftRows.map Grid.ofRows
private theorem box12864_7_gram7_left_eq : splitChild? row12864Orientation.signs box12864_7_gram7_run0 0 0 4 6 (-67545793703079) false = box12864_7_gram7_left := by decide +kernel

private def box12864_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram7_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box12864_7_gram7_right : Option (Grid 12) := box12864_7_gram7_rightRows.map Grid.ofRows
private theorem box12864_7_gram7_right_eq : splitChild? row12864Orientation.signs box12864_7_gram7_run0 0 0 4 6 (-67545793703079) true = box12864_7_gram7_right := by decide +kernel

private def box12864_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram7_left.bind (run row12864Orientation.signs 2 0x61b46194))).map Grid.toRows)
private def box12864_7_gram8_run0 : Option (Grid 12) := box12864_7_gram8_run0Rows.map Grid.ofRows
private theorem box12864_7_gram8_run0_eq : (box12864_7_gram7_left.bind (run row12864Orientation.signs 2 0x61b46194)) = box12864_7_gram8_run0 := by decide +kernel

private theorem box12864_7_gram8_run : box12864_7_gram7_left.bind (run row12864Orientation.signs 2 0x61b46194) = box12864_7_gram8_run0 :=
  box12864_7_gram8_run0_eq

private def box12864_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram8_run0 0 0 5 6 (62181757274184) false).map Grid.toRows)
private def box12864_7_gram8_left : Option (Grid 12) := box12864_7_gram8_leftRows.map Grid.ofRows
private theorem box12864_7_gram8_left_eq : splitChild? row12864Orientation.signs box12864_7_gram8_run0 0 0 5 6 (62181757274184) false = box12864_7_gram8_left := by decide +kernel

private def box12864_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram8_run0 0 0 5 6 (62181757274184) true).map Grid.toRows)
private def box12864_7_gram8_right : Option (Grid 12) := box12864_7_gram8_rightRows.map Grid.ofRows
private theorem box12864_7_gram8_right_eq : splitChild? row12864Orientation.signs box12864_7_gram8_run0 0 0 5 6 (62181757274184) true = box12864_7_gram8_right := by decide +kernel

private def box12864_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_7_gram9_run0 : Option (Grid 12) := box12864_7_gram9_run0Rows.map Grid.ofRows
private theorem box12864_7_gram9_run0_eq : (box12864_7_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_7_gram9_run0 := by decide +kernel

private theorem box12864_7_gram9_run : box12864_7_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_7_gram9_run0 :=
  box12864_7_gram9_run0_eq

def box12864_7_gram9 : Tree 12 := .close 2 0xb652b265
private theorem box12864_7_gram9_checked : box12864_7_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_7_gram9_run (by decide +kernel)

private def box12864_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram8_right.bind (run row12864Orientation.signs 6 0xa671619491a2a964a671a654))).map Grid.toRows)
private def box12864_7_gram10_run0 : Option (Grid 12) := box12864_7_gram10_run0Rows.map Grid.ofRows
private theorem box12864_7_gram10_run0_eq : (box12864_7_gram8_right.bind (run row12864Orientation.signs 6 0xa671619491a2a964a671a654)) = box12864_7_gram10_run0 := by decide +kernel

private theorem box12864_7_gram10_run : box12864_7_gram8_right.bind (run row12864Orientation.signs 6 0xa671619491a2a964a671a654) = box12864_7_gram10_run0 :=
  box12864_7_gram10_run0_eq

private def box12864_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram10_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box12864_7_gram10_left : Option (Grid 12) := box12864_7_gram10_leftRows.map Grid.ofRows
private theorem box12864_7_gram10_left_eq : splitChild? row12864Orientation.signs box12864_7_gram10_run0 0 0 4 6 (-90745389818229) false = box12864_7_gram10_left := by decide +kernel

private def box12864_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram10_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box12864_7_gram10_right : Option (Grid 12) := box12864_7_gram10_rightRows.map Grid.ofRows
private theorem box12864_7_gram10_right_eq : splitChild? row12864Orientation.signs box12864_7_gram10_run0 0 0 4 6 (-90745389818229) true = box12864_7_gram10_right := by decide +kernel

private def box12864_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram10_left.bind (run row12864Orientation.signs 18 0x516251322130321051a921b6a964b16461a25362a6712130321021a963b461b46194a964))).map Grid.toRows)
private def box12864_7_gram11_run0 : Option (Grid 12) := box12864_7_gram11_run0Rows.map Grid.ofRows
private theorem box12864_7_gram11_run0_eq : (box12864_7_gram10_left.bind (run row12864Orientation.signs 18 0x516251322130321051a921b6a964b16461a25362a6712130321021a963b461b46194a964)) = box12864_7_gram11_run0 := by decide +kernel

private theorem box12864_7_gram11_run : box12864_7_gram10_left.bind (run row12864Orientation.signs 18 0x516251322130321051a921b6a964b16461a25362a6712130321021a963b461b46194a964) = box12864_7_gram11_run0 :=
  box12864_7_gram11_run0_eq

def box12864_7_gram11 : Tree 12 := .close 18 0x516251322130321051a921b6a964b16461a25362a6712130321021a963b461b46194a964
private theorem box12864_7_gram11_checked : box12864_7_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box12864_7_gram11_run (by decide +kernel)

private def box12864_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram10_right.bind (run row12864Orientation.signs 32 0x21a721b672a671a6a29595a4a964a16461a272a1a6717261a921a6212130321021a6a164916461a2a671a6212130321021a6a16461a261522130321021a9a964b1645164a6712130321021a96194a964a654))).map Grid.toRows)
private def box12864_7_gram12_run0 : Option (Grid 12) := box12864_7_gram12_run0Rows.map Grid.ofRows
private theorem box12864_7_gram12_run0_eq : (box12864_7_gram10_right.bind (run row12864Orientation.signs 32 0x21a721b672a671a6a29595a4a964a16461a272a1a6717261a921a6212130321021a6a164916461a2a671a6212130321021a6a16461a261522130321021a9a964b1645164a6712130321021a96194a964a654)) = box12864_7_gram12_run0 := by decide +kernel

private def box12864_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram12_run0.bind (run row12864Orientation.signs 9 0x21a721b672a671a6a29595a4a964a16461a2))).map Grid.toRows)
private def box12864_7_gram12_run32 : Option (Grid 12) := box12864_7_gram12_run32Rows.map Grid.ofRows
private theorem box12864_7_gram12_run32_eq : (box12864_7_gram12_run0.bind (run row12864Orientation.signs 9 0x21a721b672a671a6a29595a4a964a16461a2)) = box12864_7_gram12_run32 := by decide +kernel

private theorem box12864_7_gram12_run : box12864_7_gram10_right.bind (run row12864Orientation.signs 41 0x21a721b672a671a6a29595a4a964a16461a272a1a6717261a921a6212130321021a6a164916461a2a671a6212130321021a6a16461a261522130321021a9a964b1645164a6712130321021a96194a964a654) = box12864_7_gram12_run32 :=
  run_from_eq row12864Orientation.signs 32 9 0x21a721b672a671a6a29595a4a964a16461a272a1a6717261a921a6212130321021a6a164916461a2a671a6212130321021a6a16461a261522130321021a9a964b1645164a6712130321021a96194a964a654 box12864_7_gram12_run0_eq (box12864_7_gram12_run32_eq)

def box12864_7_gram12 : Tree 12 := .close 41 0x21a721b672a671a6a29595a4a964a16461a272a1a6717261a921a6212130321021a6a164916461a2a671a6212130321021a6a16461a261522130321021a9a964b1645164a6712130321021a96194a964a654
private theorem box12864_7_gram12_checked : box12864_7_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box12864_7_gram12_run (by decide +kernel)

def box12864_7_gram10 : Tree 12 := .split 6 0xa671619491a2a964a671a654 4 6 (-90745389818229) box12864_7_gram11 box12864_7_gram12
private theorem box12864_7_gram10_checked : box12864_7_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_7_gram10_run box12864_7_gram10_left_eq box12864_7_gram10_right_eq box12864_7_gram11_checked box12864_7_gram12_checked

def box12864_7_gram8 : Tree 12 := .split 2 0x61b46194 5 6 (62181757274184) box12864_7_gram9 box12864_7_gram10
private theorem box12864_7_gram8_checked : box12864_7_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box12864_7_gram8_run box12864_7_gram8_left_eq box12864_7_gram8_right_eq box12864_7_gram9_checked box12864_7_gram10_checked

private theorem box12864_7_gram13_run : box12864_7_gram7_right.bind (run row12864Orientation.signs 0 0x0) = box12864_7_gram7_right :=
  run_from_zero row12864Orientation.signs 0 box12864_7_gram7_right

private def box12864_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram7_right 0 0 5 6 (62181757274184) false).map Grid.toRows)
private def box12864_7_gram13_left : Option (Grid 12) := box12864_7_gram13_leftRows.map Grid.ofRows
private theorem box12864_7_gram13_left_eq : splitChild? row12864Orientation.signs box12864_7_gram7_right 0 0 5 6 (62181757274184) false = box12864_7_gram13_left := by decide +kernel

private def box12864_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram7_right 0 0 5 6 (62181757274184) true).map Grid.toRows)
private def box12864_7_gram13_right : Option (Grid 12) := box12864_7_gram13_rightRows.map Grid.ofRows
private theorem box12864_7_gram13_right_eq : splitChild? row12864Orientation.signs box12864_7_gram7_right 0 0 5 6 (62181757274184) true = box12864_7_gram13_right := by decide +kernel

private def box12864_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_7_gram14_run0 : Option (Grid 12) := box12864_7_gram14_run0Rows.map Grid.ofRows
private theorem box12864_7_gram14_run0_eq : (box12864_7_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_7_gram14_run0 := by decide +kernel

private theorem box12864_7_gram14_run : box12864_7_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_7_gram14_run0 :=
  box12864_7_gram14_run0_eq

def box12864_7_gram14 : Tree 12 := .close 2 0xb652b265
private theorem box12864_7_gram14_checked : box12864_7_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box12864_7_gram14_run (by decide +kernel)

private def box12864_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram13_right.bind (run row12864Orientation.signs 8 0x32412130324121303241432042b6b265))).map Grid.toRows)
private def box12864_7_gram15_run0 : Option (Grid 12) := box12864_7_gram15_run0Rows.map Grid.ofRows
private theorem box12864_7_gram15_run0_eq : (box12864_7_gram13_right.bind (run row12864Orientation.signs 8 0x32412130324121303241432042b6b265)) = box12864_7_gram15_run0 := by decide +kernel

private theorem box12864_7_gram15_run : box12864_7_gram13_right.bind (run row12864Orientation.signs 8 0x32412130324121303241432042b6b265) = box12864_7_gram15_run0 :=
  box12864_7_gram15_run0_eq

private def box12864_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram15_run0 0 0 4 6 (-44346197587930) false).map Grid.toRows)
private def box12864_7_gram15_left : Option (Grid 12) := box12864_7_gram15_leftRows.map Grid.ofRows
private theorem box12864_7_gram15_left_eq : splitChild? row12864Orientation.signs box12864_7_gram15_run0 0 0 4 6 (-44346197587930) false = box12864_7_gram15_left := by decide +kernel

private def box12864_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram15_run0 0 0 4 6 (-44346197587930) true).map Grid.toRows)
private def box12864_7_gram15_right : Option (Grid 12) := box12864_7_gram15_rightRows.map Grid.ofRows
private theorem box12864_7_gram15_right_eq : splitChild? row12864Orientation.signs box12864_7_gram15_run0 0 0 4 6 (-44346197587930) true = box12864_7_gram15_right := by decide +kernel

private def box12864_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram15_left.bind (run row12864Orientation.signs 32 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a67143619751904190314031402121304320321063a785b621a6869565a45364a16491648573604353625162615275a1a67143614031a32121304320321063a721a6b265426565a4a164516491a2a6714031a32121304320321061a721a6426565a4a964a164a671403121304320321061a721a6426565a4a164a67161a751a46194a16491a2a67140312130432061a76194a964a16491a2a671324140312130432061a76194a96487b391a2a671324140312130432061b46194a964b3645364a65491a2324140312130))).map Grid.toRows)
private def box12864_7_gram16_run0 : Option (Grid 12) := box12864_7_gram16_run0Rows.map Grid.ofRows
private theorem box12864_7_gram16_run0_eq : (box12864_7_gram15_left.bind (run row12864Orientation.signs 32 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a67143619751904190314031402121304320321063a785b621a6869565a45364a16491648573604353625162615275a1a67143614031a32121304320321063a721a6b265426565a4a164516491a2a6714031a32121304320321061a721a6426565a4a964a164a671403121304320321061a721a6426565a4a164a67161a751a46194a16491a2a67140312130432061a76194a964a16491a2a671324140312130432061a76194a96487b391a2a671324140312130432061b46194a964b3645364a65491a2324140312130)) = box12864_7_gram16_run0 := by decide +kernel

private def box12864_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram16_run0.bind (run row12864Orientation.signs 32 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a67143619751904190314031402121304320321063a785b621a6869565a45364a16491648573604353625162615275a1a67143614031a32121304320321063a721a6b265426565a4a164516491a2a6714031a32121304320321061a721a6426565a4a964a164a671403121304320321061a721a6426565a4a164a67161a751a46194a16491a2a6714031))).map Grid.toRows)
private def box12864_7_gram16_run32 : Option (Grid 12) := box12864_7_gram16_run32Rows.map Grid.ofRows
private theorem box12864_7_gram16_run32_eq : (box12864_7_gram16_run0.bind (run row12864Orientation.signs 32 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a67143619751904190314031402121304320321063a785b621a6869565a45364a16491648573604353625162615275a1a67143614031a32121304320321063a721a6b265426565a4a164516491a2a6714031a32121304320321061a721a6426565a4a964a164a671403121304320321061a721a6426565a4a164a67161a751a46194a16491a2a6714031)) = box12864_7_gram16_run32 := by decide +kernel

private def box12864_7_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram16_run32.bind (run row12864Orientation.signs 32 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a67143619751904190314031402121304320321063a785b621a6869565a45364a16491648573604353625162615275a1a67143614031a32121304320321063a721a6b265426565a4a164))).map Grid.toRows)
private def box12864_7_gram16_run64 : Option (Grid 12) := box12864_7_gram16_run64Rows.map Grid.ofRows
private theorem box12864_7_gram16_run64_eq : (box12864_7_gram16_run32.bind (run row12864Orientation.signs 32 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a67143619751904190314031402121304320321063a785b621a6869565a45364a16491648573604353625162615275a1a67143614031a32121304320321063a721a6b265426565a4a164)) = box12864_7_gram16_run64 := by decide +kernel

private def box12864_7_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram16_run64.bind (run row12864Orientation.signs 32 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a6714361975190419031))).map Grid.toRows)
private def box12864_7_gram16_run96 : Option (Grid 12) := box12864_7_gram16_run96Rows.map Grid.ofRows
private theorem box12864_7_gram16_run96_eq : (box12864_7_gram16_run64.bind (run row12864Orientation.signs 32 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a6714361975190419031)) = box12864_7_gram16_run96 := by decide +kernel

private def box12864_7_gram16_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram16_run96.bind (run row12864Orientation.signs 14 0x80758753509290828062605275a19051823185b021303210b0985087))).map Grid.toRows)
private def box12864_7_gram16_run128 : Option (Grid 12) := box12864_7_gram16_run128Rows.map Grid.ofRows
private theorem box12864_7_gram16_run128_eq : (box12864_7_gram16_run96.bind (run row12864Orientation.signs 14 0x80758753509290828062605275a19051823185b021303210b0985087)) = box12864_7_gram16_run128 := by decide +kernel

private theorem box12864_7_gram16_run : box12864_7_gram15_left.bind (run row12864Orientation.signs 142 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a67143619751904190314031402121304320321063a785b621a6869565a45364a16491648573604353625162615275a1a67143614031a32121304320321063a721a6b265426565a4a164516491a2a6714031a32121304320321061a721a6426565a4a964a164a671403121304320321061a721a6426565a4a164a67161a751a46194a16491a2a67140312130432061a76194a964a16491a2a671324140312130432061a76194a96487b391a2a671324140312130432061b46194a964b3645364a65491a2324140312130) = box12864_7_gram16_run128 :=
  run_from_eq row12864Orientation.signs 32 110 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a67143619751904190314031402121304320321063a785b621a6869565a45364a16491648573604353625162615275a1a67143614031a32121304320321063a721a6b265426565a4a164516491a2a6714031a32121304320321061a721a6426565a4a964a164a671403121304320321061a721a6426565a4a164a67161a751a46194a16491a2a67140312130432061a76194a964a16491a2a671324140312130432061a76194a96487b391a2a671324140312130432061b46194a964b3645364a65491a2324140312130 box12864_7_gram16_run0_eq (run_from_eq row12864Orientation.signs 32 78 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a67143619751904190314031402121304320321063a785b621a6869565a45364a16491648573604353625162615275a1a67143614031a32121304320321063a721a6b265426565a4a164516491a2a6714031a32121304320321061a721a6426565a4a964a164a671403121304320321061a721a6426565a4a164a67161a751a46194a16491a2a6714031 box12864_7_gram16_run32_eq (run_from_eq row12864Orientation.signs 32 46 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a67143619751904190314031402121304320321063a785b621a6869565a45364a16491648573604353625162615275a1a67143614031a32121304320321063a721a6b265426565a4a164 box12864_7_gram16_run64_eq (run_from_eq row12864Orientation.signs 32 14 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a6714361975190419031 box12864_7_gram16_run96_eq (box12864_7_gram16_run128_eq))))

def box12864_7_gram16 : Tree 12 := .close 142 0x80758753509290828062605275a19051823185b021303210b098508785b682b681b621a686b586957095b97581759765b16595a465a4a964b164a16485738753b0436043b36253625162b0625062615275a1a67143619751904190314031402121304320321063a785b621a6869565a45364a16491648573604353625162615275a1a67143614031a32121304320321063a721a6b265426565a4a164516491a2a6714031a32121304320321061a721a6426565a4a964a164a671403121304320321061a721a6426565a4a164a67161a751a46194a16491a2a67140312130432061a76194a964a16491a2a671324140312130432061a76194a96487b391a2a671324140312130432061b46194a964b3645364a65491a2324140312130
private theorem box12864_7_gram16_checked : box12864_7_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box12864_7_gram16_run (by decide +kernel)

private def box12864_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram15_right.bind (run row12864Orientation.signs 32 0x63a7604375a13241a3212140213051643241403121304320512063a787b3b062506232414031a3214021214021304320604332414031432063a7a3212140213061a761b4b1a232414031213043204265324140312130432042b66194b3645364a65432412130))).map Grid.toRows)
private def box12864_7_gram17_run0 : Option (Grid 12) := box12864_7_gram17_run0Rows.map Grid.ofRows
private theorem box12864_7_gram17_run0_eq : (box12864_7_gram15_right.bind (run row12864Orientation.signs 32 0x63a7604375a13241a3212140213051643241403121304320512063a787b3b062506232414031a3214021214021304320604332414031432063a7a3212140213061a761b4b1a232414031213043204265324140312130432042b66194b3645364a65432412130)) = box12864_7_gram17_run0 := by decide +kernel

private def box12864_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram17_run0.bind (run row12864Orientation.signs 19 0x63a7604375a13241a3212140213051643241403121304320512063a787b3b062506232414031))).map Grid.toRows)
private def box12864_7_gram17_run32 : Option (Grid 12) := box12864_7_gram17_run32Rows.map Grid.ofRows
private theorem box12864_7_gram17_run32_eq : (box12864_7_gram17_run0.bind (run row12864Orientation.signs 19 0x63a7604375a13241a3212140213051643241403121304320512063a787b3b062506232414031)) = box12864_7_gram17_run32 := by decide +kernel

private theorem box12864_7_gram17_run : box12864_7_gram15_right.bind (run row12864Orientation.signs 51 0x63a7604375a13241a3212140213051643241403121304320512063a787b3b062506232414031a3214021214021304320604332414031432063a7a3212140213061a761b4b1a232414031213043204265324140312130432042b66194b3645364a65432412130) = box12864_7_gram17_run32 :=
  run_from_eq row12864Orientation.signs 32 19 0x63a7604375a13241a3212140213051643241403121304320512063a787b3b062506232414031a3214021214021304320604332414031432063a7a3212140213061a761b4b1a232414031213043204265324140312130432042b66194b3645364a65432412130 box12864_7_gram17_run0_eq (box12864_7_gram17_run32_eq)

private def box12864_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram17_run32 0 0 5 6 (82699335174886) false).map Grid.toRows)
private def box12864_7_gram17_left : Option (Grid 12) := box12864_7_gram17_leftRows.map Grid.ofRows
private theorem box12864_7_gram17_left_eq : splitChild? row12864Orientation.signs box12864_7_gram17_run32 0 0 5 6 (82699335174886) false = box12864_7_gram17_left := by decide +kernel

private def box12864_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram17_run32 0 0 5 6 (82699335174886) true).map Grid.toRows)
private def box12864_7_gram17_right : Option (Grid 12) := box12864_7_gram17_rightRows.map Grid.ofRows
private theorem box12864_7_gram17_right_eq : splitChild? row12864Orientation.signs box12864_7_gram17_run32 0 0 5 6 (82699335174886) true = box12864_7_gram17_right := by decide +kernel

private def box12864_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram17_left.bind (run row12864Orientation.signs 19 0x60a7a076607570655064a05460435062705160414031402121402130432063a761a74265a654))).map Grid.toRows)
private def box12864_7_gram18_run0 : Option (Grid 12) := box12864_7_gram18_run0Rows.map Grid.ofRows
private theorem box12864_7_gram18_run0_eq : (box12864_7_gram17_left.bind (run row12864Orientation.signs 19 0x60a7a076607570655064a05460435062705160414031402121402130432063a761a74265a654)) = box12864_7_gram18_run0 := by decide +kernel

private theorem box12864_7_gram18_run : box12864_7_gram17_left.bind (run row12864Orientation.signs 19 0x60a7a076607570655064a05460435062705160414031402121402130432063a761a74265a654) = box12864_7_gram18_run0 :=
  box12864_7_gram18_run0_eq

def box12864_7_gram18 : Tree 12 := .close 19 0x60a7a076607570655064a05460435062705160414031402121402130432063a761a74265a654
private theorem box12864_7_gram18_checked : box12864_7_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box12864_7_gram18_run (by decide +kernel)

private def box12864_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram17_right.bind (run row12864Orientation.signs 26 0x80757583857387535362506275a132416041402185b085b686954265536451648573b04360435362506261524031402121304320))).map Grid.toRows)
private def box12864_7_gram19_run0 : Option (Grid 12) := box12864_7_gram19_run0Rows.map Grid.ofRows
private theorem box12864_7_gram19_run0_eq : (box12864_7_gram17_right.bind (run row12864Orientation.signs 26 0x80757583857387535362506275a132416041402185b085b686954265536451648573b04360435362506261524031402121304320)) = box12864_7_gram19_run0 := by decide +kernel

private theorem box12864_7_gram19_run : box12864_7_gram17_right.bind (run row12864Orientation.signs 26 0x80757583857387535362506275a132416041402185b085b686954265536451648573b04360435362506261524031402121304320) = box12864_7_gram19_run0 :=
  box12864_7_gram19_run0_eq

def box12864_7_gram19 : Tree 12 := .close 26 0x80757583857387535362506275a132416041402185b085b686954265536451648573b04360435362506261524031402121304320
private theorem box12864_7_gram19_checked : box12864_7_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box12864_7_gram19_run (by decide +kernel)

def box12864_7_gram17 : Tree 12 := .split 51 0x63a7604375a13241a3212140213051643241403121304320512063a787b3b062506232414031a3214021214021304320604332414031432063a7a3212140213061a761b4b1a232414031213043204265324140312130432042b66194b3645364a65432412130 5 6 (82699335174886) box12864_7_gram18 box12864_7_gram19
private theorem box12864_7_gram17_checked : box12864_7_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box12864_7_gram17_run box12864_7_gram17_left_eq box12864_7_gram17_right_eq box12864_7_gram18_checked box12864_7_gram19_checked

def box12864_7_gram15 : Tree 12 := .split 8 0x32412130324121303241432042b6b265 4 6 (-44346197587930) box12864_7_gram16 box12864_7_gram17
private theorem box12864_7_gram15_checked : box12864_7_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box12864_7_gram15_run box12864_7_gram15_left_eq box12864_7_gram15_right_eq box12864_7_gram16_checked box12864_7_gram17_checked

def box12864_7_gram13 : Tree 12 := .split 0 0x0 5 6 (62181757274184) box12864_7_gram14 box12864_7_gram15
private theorem box12864_7_gram13_checked : box12864_7_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box12864_7_gram13_run box12864_7_gram13_left_eq box12864_7_gram13_right_eq box12864_7_gram14_checked box12864_7_gram15_checked

def box12864_7_gram7 : Tree 12 := .split 2 0xb1a2b265 4 6 (-67545793703079) box12864_7_gram8 box12864_7_gram13
private theorem box12864_7_gram7_checked : box12864_7_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box12864_7_gram7_run box12864_7_gram7_left_eq box12864_7_gram7_right_eq box12864_7_gram8_checked box12864_7_gram13_checked

private def box12864_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram6_right.bind (run row12864Orientation.signs 4 0x8173879686959765))).map Grid.toRows)
private def box12864_7_gram20_run0 : Option (Grid 12) := box12864_7_gram20_run0Rows.map Grid.ofRows
private theorem box12864_7_gram20_run0_eq : (box12864_7_gram6_right.bind (run row12864Orientation.signs 4 0x8173879686959765)) = box12864_7_gram20_run0 := by decide +kernel

private theorem box12864_7_gram20_run : box12864_7_gram6_right.bind (run row12864Orientation.signs 4 0x8173879686959765) = box12864_7_gram20_run0 :=
  box12864_7_gram20_run0_eq

private def box12864_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram20_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box12864_7_gram20_left : Option (Grid 12) := box12864_7_gram20_leftRows.map Grid.ofRows
private theorem box12864_7_gram20_left_eq : splitChild? row12864Orientation.signs box12864_7_gram20_run0 0 0 4 6 (-67545793703079) false = box12864_7_gram20_left := by decide +kernel

private def box12864_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram20_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box12864_7_gram20_right : Option (Grid 12) := box12864_7_gram20_rightRows.map Grid.ofRows
private theorem box12864_7_gram20_right_eq : splitChild? row12864Orientation.signs box12864_7_gram20_run0 0 0 4 6 (-67545793703079) true = box12864_7_gram20_right := by decide +kernel

private def box12864_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram20_left.bind (run row12864Orientation.signs 15 0x74a5ba7575a42130321074a575a421a974a57465b26563b465a4a964a654))).map Grid.toRows)
private def box12864_7_gram21_run0 : Option (Grid 12) := box12864_7_gram21_run0Rows.map Grid.ofRows
private theorem box12864_7_gram21_run0_eq : (box12864_7_gram20_left.bind (run row12864Orientation.signs 15 0x74a5ba7575a42130321074a575a421a974a57465b26563b465a4a964a654)) = box12864_7_gram21_run0 := by decide +kernel

private theorem box12864_7_gram21_run : box12864_7_gram20_left.bind (run row12864Orientation.signs 15 0x74a5ba7575a42130321074a575a421a974a57465b26563b465a4a964a654) = box12864_7_gram21_run0 :=
  box12864_7_gram21_run0_eq

private def box12864_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram21_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box12864_7_gram21_left : Option (Grid 12) := box12864_7_gram21_leftRows.map Grid.ofRows
private theorem box12864_7_gram21_left_eq : splitChild? row12864Orientation.signs box12864_7_gram21_run0 0 0 4 6 (-90745389818229) false = box12864_7_gram21_left := by decide +kernel

private def box12864_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram21_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box12864_7_gram21_right : Option (Grid 12) := box12864_7_gram21_rightRows.map Grid.ofRows
private theorem box12864_7_gram21_right_eq : splitChild? row12864Orientation.signs box12864_7_gram21_run0 0 0 4 6 (-90745389818229) true = box12864_7_gram21_right := by decide +kernel

private def box12864_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram21_left.bind (run row12864Orientation.signs 3 0x74a574657564))).map Grid.toRows)
private def box12864_7_gram22_run0 : Option (Grid 12) := box12864_7_gram22_run0Rows.map Grid.ofRows
private theorem box12864_7_gram22_run0_eq : (box12864_7_gram21_left.bind (run row12864Orientation.signs 3 0x74a574657564)) = box12864_7_gram22_run0 := by decide +kernel

private theorem box12864_7_gram22_run : box12864_7_gram21_left.bind (run row12864Orientation.signs 3 0x74a574657564) = box12864_7_gram22_run0 :=
  box12864_7_gram22_run0_eq

def box12864_7_gram22 : Tree 12 := .close 3 0x74a574657564
private theorem box12864_7_gram22_checked : box12864_7_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box12864_7_gram22_run (by decide +kernel)

private def box12864_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram21_right.bind (run row12864Orientation.signs 15 0x536263526532321021a661b465a461945364a654b1a291a2536221303210))).map Grid.toRows)
private def box12864_7_gram23_run0 : Option (Grid 12) := box12864_7_gram23_run0Rows.map Grid.ofRows
private theorem box12864_7_gram23_run0_eq : (box12864_7_gram21_right.bind (run row12864Orientation.signs 15 0x536263526532321021a661b465a461945364a654b1a291a2536221303210)) = box12864_7_gram23_run0 := by decide +kernel

private theorem box12864_7_gram23_run : box12864_7_gram21_right.bind (run row12864Orientation.signs 15 0x536263526532321021a661b465a461945364a654b1a291a2536221303210) = box12864_7_gram23_run0 :=
  box12864_7_gram23_run0_eq

def box12864_7_gram23 : Tree 12 := .close 15 0x536263526532321021a661b465a461945364a654b1a291a2536221303210
private theorem box12864_7_gram23_checked : box12864_7_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box12864_7_gram23_run (by decide +kernel)

def box12864_7_gram21 : Tree 12 := .split 15 0x74a5ba7575a42130321074a575a421a974a57465b26563b465a4a964a654 4 6 (-90745389818229) box12864_7_gram22 box12864_7_gram23
private theorem box12864_7_gram21_checked : box12864_7_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box12864_7_gram21_run box12864_7_gram21_left_eq box12864_7_gram21_right_eq box12864_7_gram22_checked box12864_7_gram23_checked

private def box12864_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram20_right.bind (run row12864Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box12864_7_gram24_run0 : Option (Grid 12) := box12864_7_gram24_run0Rows.map Grid.ofRows
private theorem box12864_7_gram24_run0_eq : (box12864_7_gram20_right.bind (run row12864Orientation.signs 1 0x65a4)) = box12864_7_gram24_run0 := by decide +kernel

private theorem box12864_7_gram24_run : box12864_7_gram20_right.bind (run row12864Orientation.signs 1 0x65a4) = box12864_7_gram24_run0 :=
  box12864_7_gram24_run0_eq

private def box12864_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram24_run0 0 0 5 6 (136964902158789) false).map Grid.toRows)
private def box12864_7_gram24_left : Option (Grid 12) := box12864_7_gram24_leftRows.map Grid.ofRows
private theorem box12864_7_gram24_left_eq : splitChild? row12864Orientation.signs box12864_7_gram24_run0 0 0 5 6 (136964902158789) false = box12864_7_gram24_left := by decide +kernel

private def box12864_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram24_run0 0 0 5 6 (136964902158789) true).map Grid.toRows)
private def box12864_7_gram24_right : Option (Grid 12) := box12864_7_gram24_rightRows.map Grid.ofRows
private theorem box12864_7_gram24_right_eq : splitChild? row12864Orientation.signs box12864_7_gram24_run0 0 0 5 6 (136964902158789) true = box12864_7_gram24_right := by decide +kernel

private def box12864_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram24_left.bind (run row12864Orientation.signs 2 0x85b6b265))).map Grid.toRows)
private def box12864_7_gram25_run0 : Option (Grid 12) := box12864_7_gram25_run0Rows.map Grid.ofRows
private theorem box12864_7_gram25_run0_eq : (box12864_7_gram24_left.bind (run row12864Orientation.signs 2 0x85b6b265)) = box12864_7_gram25_run0 := by decide +kernel

private theorem box12864_7_gram25_run : box12864_7_gram24_left.bind (run row12864Orientation.signs 2 0x85b6b265) = box12864_7_gram25_run0 :=
  box12864_7_gram25_run0_eq

private def box12864_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram25_run0 0 0 4 6 (-44346197587930) false).map Grid.toRows)
private def box12864_7_gram25_left : Option (Grid 12) := box12864_7_gram25_leftRows.map Grid.ofRows
private theorem box12864_7_gram25_left_eq : splitChild? row12864Orientation.signs box12864_7_gram25_run0 0 0 4 6 (-44346197587930) false = box12864_7_gram25_left := by decide +kernel

private def box12864_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram25_run0 0 0 4 6 (-44346197587930) true).map Grid.toRows)
private def box12864_7_gram25_right : Option (Grid 12) := box12864_7_gram25_rightRows.map Grid.ofRows
private theorem box12864_7_gram25_right_eq : splitChild? row12864Orientation.signs box12864_7_gram25_run0 0 0 4 6 (-44346197587930) true = box12864_7_gram25_right := by decide +kernel

private def box12864_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram25_left.bind (run row12864Orientation.signs 12 0x51b7b1a2ba75516475ba619491a2ba64a964b3645364a654))).map Grid.toRows)
private def box12864_7_gram26_run0 : Option (Grid 12) := box12864_7_gram26_run0Rows.map Grid.ofRows
private theorem box12864_7_gram26_run0_eq : (box12864_7_gram25_left.bind (run row12864Orientation.signs 12 0x51b7b1a2ba75516475ba619491a2ba64a964b3645364a654)) = box12864_7_gram26_run0 := by decide +kernel

private theorem box12864_7_gram26_run : box12864_7_gram25_left.bind (run row12864Orientation.signs 12 0x51b7b1a2ba75516475ba619491a2ba64a964b3645364a654) = box12864_7_gram26_run0 :=
  box12864_7_gram26_run0_eq

private def box12864_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram26_run0 0 0 5 6 (120090907617189) false).map Grid.toRows)
private def box12864_7_gram26_left : Option (Grid 12) := box12864_7_gram26_leftRows.map Grid.ofRows
private theorem box12864_7_gram26_left_eq : splitChild? row12864Orientation.signs box12864_7_gram26_run0 0 0 5 6 (120090907617189) false = box12864_7_gram26_left := by decide +kernel

private def box12864_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_7_gram26_run0 0 0 5 6 (120090907617189) true).map Grid.toRows)
private def box12864_7_gram26_right : Option (Grid 12) := box12864_7_gram26_rightRows.map Grid.ofRows
private theorem box12864_7_gram26_right_eq : splitChild? row12864Orientation.signs box12864_7_gram26_run0 0 0 5 6 (120090907617189) true = box12864_7_gram26_right := by decide +kernel

private def box12864_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram26_left.bind (run row12864Orientation.signs 32 0x81323241823121304320321021b632b5b18381a2a89253626152b3423241403121304320321051b782b621a686b56395a164b1a2536261523241403121304320a8b751b785b686b5426563b4b1a232414031432085b642b6b465b265a9645164a654))).map Grid.toRows)
private def box12864_7_gram27_run0 : Option (Grid 12) := box12864_7_gram27_run0Rows.map Grid.ofRows
private theorem box12864_7_gram27_run0_eq : (box12864_7_gram26_left.bind (run row12864Orientation.signs 32 0x81323241823121304320321021b632b5b18381a2a89253626152b3423241403121304320321051b782b621a686b56395a164b1a2536261523241403121304320a8b751b785b686b5426563b4b1a232414031432085b642b6b465b265a9645164a654)) = box12864_7_gram27_run0 := by decide +kernel

private def box12864_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram27_run0.bind (run row12864Orientation.signs 17 0x81323241823121304320321021b632b5b18381a2a89253626152b342324140312130))).map Grid.toRows)
private def box12864_7_gram27_run32 : Option (Grid 12) := box12864_7_gram27_run32Rows.map Grid.ofRows
private theorem box12864_7_gram27_run32_eq : (box12864_7_gram27_run0.bind (run row12864Orientation.signs 17 0x81323241823121304320321021b632b5b18381a2a89253626152b342324140312130)) = box12864_7_gram27_run32 := by decide +kernel

private theorem box12864_7_gram27_run : box12864_7_gram26_left.bind (run row12864Orientation.signs 49 0x81323241823121304320321021b632b5b18381a2a89253626152b3423241403121304320321051b782b621a686b56395a164b1a2536261523241403121304320a8b751b785b686b5426563b4b1a232414031432085b642b6b465b265a9645164a654) = box12864_7_gram27_run32 :=
  run_from_eq row12864Orientation.signs 32 17 0x81323241823121304320321021b632b5b18381a2a89253626152b3423241403121304320321051b782b621a686b56395a164b1a2536261523241403121304320a8b751b785b686b5426563b4b1a232414031432085b642b6b465b265a9645164a654 box12864_7_gram27_run0_eq (box12864_7_gram27_run32_eq)

def box12864_7_gram27 : Tree 12 := .close 49 0x81323241823121304320321021b632b5b18381a2a89253626152b3423241403121304320321051b782b621a686b56395a164b1a2536261523241403121304320a8b751b785b686b5426563b4b1a232414031432085b642b6b465b265a9645164a654
private theorem box12864_7_gram27_checked : box12864_7_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box12864_7_gram27_run (by decide +kernel)

private def box12864_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram26_right.bind (run row12864Orientation.signs 12 0x8132823121308120321082b621a686b58695b265a6546152))).map Grid.toRows)
private def box12864_7_gram28_run0 : Option (Grid 12) := box12864_7_gram28_run0Rows.map Grid.ofRows
private theorem box12864_7_gram28_run0_eq : (box12864_7_gram26_right.bind (run row12864Orientation.signs 12 0x8132823121308120321082b621a686b58695b265a6546152)) = box12864_7_gram28_run0 := by decide +kernel

private theorem box12864_7_gram28_run : box12864_7_gram26_right.bind (run row12864Orientation.signs 12 0x8132823121308120321082b621a686b58695b265a6546152) = box12864_7_gram28_run0 :=
  box12864_7_gram28_run0_eq

def box12864_7_gram28 : Tree 12 := .close 12 0x8132823121308120321082b621a686b58695b265a6546152
private theorem box12864_7_gram28_checked : box12864_7_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box12864_7_gram28_run (by decide +kernel)

def box12864_7_gram26 : Tree 12 := .split 12 0x51b7b1a2ba75516475ba619491a2ba64a964b3645364a654 5 6 (120090907617189) box12864_7_gram27 box12864_7_gram28
private theorem box12864_7_gram26_checked : box12864_7_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box12864_7_gram26_run box12864_7_gram26_left_eq box12864_7_gram26_right_eq box12864_7_gram27_checked box12864_7_gram28_checked

private def box12864_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram25_right.bind (run row12864Orientation.signs 32 0x8750508785b686b586957085857387535362506275a132417580213051206395875360435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364))).map Grid.toRows)
private def box12864_7_gram29_run0 : Option (Grid 12) := box12864_7_gram29_run0Rows.map Grid.ofRows
private theorem box12864_7_gram29_run0_eq : (box12864_7_gram25_right.bind (run row12864Orientation.signs 32 0x8750508785b686b586957085857387535362506275a132417580213051206395875360435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364)) = box12864_7_gram29_run0 := by decide +kernel

private def box12864_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram29_run0.bind (run row12864Orientation.signs 17 0x8750508785b686b586957085857387535362506275a1324175802130512063958753))).map Grid.toRows)
private def box12864_7_gram29_run32 : Option (Grid 12) := box12864_7_gram29_run32Rows.map Grid.ofRows
private theorem box12864_7_gram29_run32_eq : (box12864_7_gram29_run0.bind (run row12864Orientation.signs 17 0x8750508785b686b586957085857387535362506275a1324175802130512063958753)) = box12864_7_gram29_run32 := by decide +kernel

private theorem box12864_7_gram29_run : box12864_7_gram25_right.bind (run row12864Orientation.signs 49 0x8750508785b686b586957085857387535362506275a132417580213051206395875360435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364) = box12864_7_gram29_run32 :=
  run_from_eq row12864Orientation.signs 32 17 0x8750508785b686b586957085857387535362506275a132417580213051206395875360435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364 box12864_7_gram29_run0_eq (box12864_7_gram29_run32_eq)

def box12864_7_gram29 : Tree 12 := .close 49 0x8750508785b686b586957085857387535362506275a132417580213051206395875360435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364
private theorem box12864_7_gram29_checked : box12864_7_gram29.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box12864_7_gram29_run (by decide +kernel)

def box12864_7_gram25 : Tree 12 := .split 2 0x85b6b265 4 6 (-44346197587930) box12864_7_gram26 box12864_7_gram29
private theorem box12864_7_gram25_checked : box12864_7_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box12864_7_gram25_run box12864_7_gram25_left_eq box12864_7_gram25_right_eq box12864_7_gram26_checked box12864_7_gram29_checked

private def box12864_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_7_gram24_right.bind (run row12864Orientation.signs 12 0x823121308120321082b7218782b6879672b586959765b265))).map Grid.toRows)
private def box12864_7_gram30_run0 : Option (Grid 12) := box12864_7_gram30_run0Rows.map Grid.ofRows
private theorem box12864_7_gram30_run0_eq : (box12864_7_gram24_right.bind (run row12864Orientation.signs 12 0x823121308120321082b7218782b6879672b586959765b265)) = box12864_7_gram30_run0 := by decide +kernel

private theorem box12864_7_gram30_run : box12864_7_gram24_right.bind (run row12864Orientation.signs 12 0x823121308120321082b7218782b6879672b586959765b265) = box12864_7_gram30_run0 :=
  box12864_7_gram30_run0_eq

def box12864_7_gram30 : Tree 12 := .close 12 0x823121308120321082b7218782b6879672b586959765b265
private theorem box12864_7_gram30_checked : box12864_7_gram30.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box12864_7_gram30_run (by decide +kernel)

def box12864_7_gram24 : Tree 12 := .split 1 0x65a4 5 6 (136964902158789) box12864_7_gram25 box12864_7_gram30
private theorem box12864_7_gram24_checked : box12864_7_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box12864_7_gram24_run box12864_7_gram24_left_eq box12864_7_gram24_right_eq box12864_7_gram25_checked box12864_7_gram30_checked

def box12864_7_gram20 : Tree 12 := .split 4 0x8173879686959765 4 6 (-67545793703079) box12864_7_gram21 box12864_7_gram24
private theorem box12864_7_gram20_checked : box12864_7_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_7_gram20_run box12864_7_gram20_left_eq box12864_7_gram20_right_eq box12864_7_gram21_checked box12864_7_gram24_checked

def box12864_7_gram6 : Tree 12 := .split 0 0x0 5 6 (103216913075589) box12864_7_gram7 box12864_7_gram20
private theorem box12864_7_gram6_checked : box12864_7_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_7_gram6_run box12864_7_gram6_left_eq box12864_7_gram6_right_eq box12864_7_gram7_checked box12864_7_gram20_checked

def box12864_7_gram0 : Tree 12 := .split 16 0x2130321091a272a1213032108295ba7540312130321075ba85b743b763b4b173 4 6 (-113944985933378) box12864_7_gram1 box12864_7_gram6
private theorem box12864_7_gram0_checked : box12864_7_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_7_start = true :=
  Tree.checkToFrom_split_eq box12864_7_gram0_run box12864_7_gram0_left_eq box12864_7_gram0_right_eq box12864_7_gram1_checked box12864_7_gram6_checked

def box12864_7 : CoherenceTree 12 := .box box12864_7_gram0

theorem box12864_7_checked : box12864_7.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12864_7_gram0)
    box12864_7_start_eq box12864_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
