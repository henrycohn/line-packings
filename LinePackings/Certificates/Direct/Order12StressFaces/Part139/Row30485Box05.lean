module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30485_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30485_5_start : Option (Grid 12) := box30485_5_startRows.map Grid.ofRows
private theorem box30485_5_start_eq : (some (angleStart row30485Pattern row30485Cuts (205635062673177, 206004498580110))) = box30485_5_start := by decide +kernel

private def box30485_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_start.bind (run row30485Orientation.signs 2 0xa2748160))).map Grid.toRows)
private def box30485_5_gram0_run0 : Option (Grid 12) := box30485_5_gram0_run0Rows.map Grid.ofRows
private theorem box30485_5_gram0_run0_eq : (box30485_5_start.bind (run row30485Orientation.signs 2 0xa2748160)) = box30485_5_gram0_run0 := by decide +kernel

private theorem box30485_5_gram0_run : box30485_5_start.bind (run row30485Orientation.signs 2 0xa2748160) = box30485_5_gram0_run0 :=
  box30485_5_gram0_run0_eq

private def box30485_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_5_gram0_run0 0 0 5 6 (114756288986714) false).map Grid.toRows)
private def box30485_5_gram0_left : Option (Grid 12) := box30485_5_gram0_leftRows.map Grid.ofRows
private theorem box30485_5_gram0_left_eq : splitChild? row30485Orientation.signs box30485_5_gram0_run0 0 0 5 6 (114756288986714) false = box30485_5_gram0_left := by decide +kernel

private def box30485_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_5_gram0_run0 0 0 5 6 (114756288986714) true).map Grid.toRows)
private def box30485_5_gram0_right : Option (Grid 12) := box30485_5_gram0_rightRows.map Grid.ofRows
private theorem box30485_5_gram0_right_eq : splitChild? row30485Orientation.signs box30485_5_gram0_run0 0 0 5 6 (114756288986714) true = box30485_5_gram0_right := by decide +kernel

private def box30485_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_gram0_left.bind (run row30485Orientation.signs 8 0x769496a77694407296a7706550627652))).map Grid.toRows)
private def box30485_5_gram1_run0 : Option (Grid 12) := box30485_5_gram1_run0Rows.map Grid.ofRows
private theorem box30485_5_gram1_run0_eq : (box30485_5_gram0_left.bind (run row30485Orientation.signs 8 0x769496a77694407296a7706550627652)) = box30485_5_gram1_run0 := by decide +kernel

private theorem box30485_5_gram1_run : box30485_5_gram0_left.bind (run row30485Orientation.signs 8 0x769496a77694407296a7706550627652) = box30485_5_gram1_run0 :=
  box30485_5_gram1_run0_eq

private def box30485_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_5_gram1_run0 0 0 4 5 (100337879047748) false).map Grid.toRows)
private def box30485_5_gram1_left : Option (Grid 12) := box30485_5_gram1_leftRows.map Grid.ofRows
private theorem box30485_5_gram1_left_eq : splitChild? row30485Orientation.signs box30485_5_gram1_run0 0 0 4 5 (100337879047748) false = box30485_5_gram1_left := by decide +kernel

private def box30485_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_5_gram1_run0 0 0 4 5 (100337879047748) true).map Grid.toRows)
private def box30485_5_gram1_right : Option (Grid 12) := box30485_5_gram1_rightRows.map Grid.ofRows
private theorem box30485_5_gram1_right_eq : splitChild? row30485Orientation.signs box30485_5_gram1_run0 0 0 4 5 (100337879047748) true = box30485_5_gram1_right := by decide +kernel

private theorem box30485_5_gram2_run : box30485_5_gram1_left.bind (run row30485Orientation.signs 0 0x0) = box30485_5_gram1_left :=
  run_from_zero row30485Orientation.signs 0 box30485_5_gram1_left

private def box30485_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_5_gram1_left 0 0 5 6 (69132184190016) false).map Grid.toRows)
private def box30485_5_gram2_left : Option (Grid 12) := box30485_5_gram2_leftRows.map Grid.ofRows
private theorem box30485_5_gram2_left_eq : splitChild? row30485Orientation.signs box30485_5_gram1_left 0 0 5 6 (69132184190016) false = box30485_5_gram2_left := by decide +kernel

private def box30485_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_5_gram1_left 0 0 5 6 (69132184190016) true).map Grid.toRows)
private def box30485_5_gram2_right : Option (Grid 12) := box30485_5_gram2_rightRows.map Grid.ofRows
private theorem box30485_5_gram2_right_eq : splitChild? row30485Orientation.signs box30485_5_gram1_left 0 0 5 6 (69132184190016) true = box30485_5_gram2_right := by decide +kernel

private def box30485_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_gram2_left.bind (run row30485Orientation.signs 8 0xa574a564546161506510506260525061))).map Grid.toRows)
private def box30485_5_gram3_run0 : Option (Grid 12) := box30485_5_gram3_run0Rows.map Grid.ofRows
private theorem box30485_5_gram3_run0_eq : (box30485_5_gram2_left.bind (run row30485Orientation.signs 8 0xa574a564546161506510506260525061)) = box30485_5_gram3_run0 := by decide +kernel

private theorem box30485_5_gram3_run : box30485_5_gram2_left.bind (run row30485Orientation.signs 8 0xa574a564546161506510506260525061) = box30485_5_gram3_run0 :=
  box30485_5_gram3_run0_eq

def box30485_5_gram3 : Tree 12 := .close 8 0xa574a564546161506510506260525061
private theorem box30485_5_gram3_checked : box30485_5_gram3.checkToFrom row30485Orientation.signs (fun _ => false) box30485_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30485_5_gram3_run (by decide +kernel)

private def box30485_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_gram2_right.bind (run row30485Orientation.signs 7 0x95b74072b76295b6b26570655061))).map Grid.toRows)
private def box30485_5_gram4_run0 : Option (Grid 12) := box30485_5_gram4_run0Rows.map Grid.ofRows
private theorem box30485_5_gram4_run0_eq : (box30485_5_gram2_right.bind (run row30485Orientation.signs 7 0x95b74072b76295b6b26570655061)) = box30485_5_gram4_run0 := by decide +kernel

private theorem box30485_5_gram4_run : box30485_5_gram2_right.bind (run row30485Orientation.signs 7 0x95b74072b76295b6b26570655061) = box30485_5_gram4_run0 :=
  box30485_5_gram4_run0_eq

private def box30485_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_5_gram4_run0 0 0 4 5 (59660716642717) false).map Grid.toRows)
private def box30485_5_gram4_left : Option (Grid 12) := box30485_5_gram4_leftRows.map Grid.ofRows
private theorem box30485_5_gram4_left_eq : splitChild? row30485Orientation.signs box30485_5_gram4_run0 0 0 4 5 (59660716642717) false = box30485_5_gram4_left := by decide +kernel

private def box30485_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_5_gram4_run0 0 0 4 5 (59660716642717) true).map Grid.toRows)
private def box30485_5_gram4_right : Option (Grid 12) := box30485_5_gram4_rightRows.map Grid.ofRows
private theorem box30485_5_gram4_right_eq : splitChild? row30485Orientation.signs box30485_5_gram4_run0 0 0 4 5 (59660716642717) true = box30485_5_gram4_right := by decide +kernel

private def box30485_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_gram4_left.bind (run row30485Orientation.signs 32 0xb25454b9b2a995b7b497a29742b692b5b475ba64a964b762b7a9b2a995b7b497a29792b696b5b475b794a964b762b452b2a995b796a7a29792b69274a9649254b76296b5957476547542))).map Grid.toRows)
private def box30485_5_gram5_run0 : Option (Grid 12) := box30485_5_gram5_run0Rows.map Grid.ofRows
private theorem box30485_5_gram5_run0_eq : (box30485_5_gram4_left.bind (run row30485Orientation.signs 32 0xb25454b9b2a995b7b497a29742b692b5b475ba64a964b762b7a9b2a995b7b497a29792b696b5b475b794a964b762b452b2a995b796a7a29792b69274a9649254b76296b5957476547542)) = box30485_5_gram5_run0 := by decide +kernel

private def box30485_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_gram5_run0.bind (run row30485Orientation.signs 5 0xb25454b9b2a995b7b497))).map Grid.toRows)
private def box30485_5_gram5_run32 : Option (Grid 12) := box30485_5_gram5_run32Rows.map Grid.ofRows
private theorem box30485_5_gram5_run32_eq : (box30485_5_gram5_run0.bind (run row30485Orientation.signs 5 0xb25454b9b2a995b7b497)) = box30485_5_gram5_run32 := by decide +kernel

private theorem box30485_5_gram5_run : box30485_5_gram4_left.bind (run row30485Orientation.signs 37 0xb25454b9b2a995b7b497a29742b692b5b475ba64a964b762b7a9b2a995b7b497a29792b696b5b475b794a964b762b452b2a995b796a7a29792b69274a9649254b76296b5957476547542) = box30485_5_gram5_run32 :=
  run_from_eq row30485Orientation.signs 32 5 0xb25454b9b2a995b7b497a29742b692b5b475ba64a964b762b7a9b2a995b7b497a29792b696b5b475b794a964b762b452b2a995b796a7a29792b69274a9649254b76296b5957476547542 box30485_5_gram5_run0_eq (box30485_5_gram5_run32_eq)

def box30485_5_gram5 : Tree 12 := .close 37 0xb25454b9b2a995b7b497a29742b692b5b475ba64a964b762b7a9b2a995b7b497a29792b696b5b475b794a964b762b452b2a995b796a7a29792b69274a9649254b76296b5957476547542
private theorem box30485_5_gram5_checked : box30485_5_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box30485_5_gram5_run (by decide +kernel)

private def box30485_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_gram4_right.bind (run row30485Orientation.signs 6 0x754040515074705440515041))).map Grid.toRows)
private def box30485_5_gram6_run0 : Option (Grid 12) := box30485_5_gram6_run0Rows.map Grid.ofRows
private theorem box30485_5_gram6_run0_eq : (box30485_5_gram4_right.bind (run row30485Orientation.signs 6 0x754040515074705440515041)) = box30485_5_gram6_run0 := by decide +kernel

private theorem box30485_5_gram6_run : box30485_5_gram4_right.bind (run row30485Orientation.signs 6 0x754040515074705440515041) = box30485_5_gram6_run0 :=
  box30485_5_gram6_run0_eq

def box30485_5_gram6 : Tree 12 := .close 6 0x754040515074705440515041
private theorem box30485_5_gram6_checked : box30485_5_gram6.checkToFrom row30485Orientation.signs (fun _ => false) box30485_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box30485_5_gram6_run (by decide +kernel)

def box30485_5_gram4 : Tree 12 := .split 7 0x95b74072b76295b6b26570655061 4 5 (59660716642717) box30485_5_gram5 box30485_5_gram6
private theorem box30485_5_gram4_checked : box30485_5_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_5_gram4_run box30485_5_gram4_left_eq box30485_5_gram4_right_eq box30485_5_gram5_checked box30485_5_gram6_checked

def box30485_5_gram2 : Tree 12 := .split 0 0x0 5 6 (69132184190016) box30485_5_gram3 box30485_5_gram4
private theorem box30485_5_gram2_checked : box30485_5_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_5_gram2_run box30485_5_gram2_left_eq box30485_5_gram2_right_eq box30485_5_gram3_checked box30485_5_gram4_checked

private def box30485_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_gram1_right.bind (run row30485Orientation.signs 8 0x40734382407270527042845140515041))).map Grid.toRows)
private def box30485_5_gram7_run0 : Option (Grid 12) := box30485_5_gram7_run0Rows.map Grid.ofRows
private theorem box30485_5_gram7_run0_eq : (box30485_5_gram1_right.bind (run row30485Orientation.signs 8 0x40734382407270527042845140515041)) = box30485_5_gram7_run0 := by decide +kernel

private theorem box30485_5_gram7_run : box30485_5_gram1_right.bind (run row30485Orientation.signs 8 0x40734382407270527042845140515041) = box30485_5_gram7_run0 :=
  box30485_5_gram7_run0_eq

def box30485_5_gram7 : Tree 12 := .close 8 0x40734382407270527042845140515041
private theorem box30485_5_gram7_checked : box30485_5_gram7.checkToFrom row30485Orientation.signs (fun _ => false) box30485_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_5_gram7_run (by decide +kernel)

def box30485_5_gram1 : Tree 12 := .split 8 0x769496a77694407296a7706550627652 4 5 (100337879047748) box30485_5_gram2 box30485_5_gram7
private theorem box30485_5_gram1_checked : box30485_5_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_5_gram1_run box30485_5_gram1_left_eq box30485_5_gram1_right_eq box30485_5_gram2_checked box30485_5_gram7_checked

private def box30485_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_gram0_right.bind (run row30485Orientation.signs 10 0x95b6756296a7769496a7769496a776a565a45461))).map Grid.toRows)
private def box30485_5_gram8_run0 : Option (Grid 12) := box30485_5_gram8_run0Rows.map Grid.ofRows
private theorem box30485_5_gram8_run0_eq : (box30485_5_gram0_right.bind (run row30485Orientation.signs 10 0x95b6756296a7769496a7769496a776a565a45461)) = box30485_5_gram8_run0 := by decide +kernel

private theorem box30485_5_gram8_run : box30485_5_gram0_right.bind (run row30485Orientation.signs 10 0x95b6756296a7769496a7769496a776a565a45461) = box30485_5_gram8_run0 :=
  box30485_5_gram8_run0_eq

private def box30485_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_5_gram8_run0 0 0 4 5 (76916472481186) false).map Grid.toRows)
private def box30485_5_gram8_left : Option (Grid 12) := box30485_5_gram8_leftRows.map Grid.ofRows
private theorem box30485_5_gram8_left_eq : splitChild? row30485Orientation.signs box30485_5_gram8_run0 0 0 4 5 (76916472481186) false = box30485_5_gram8_left := by decide +kernel

private def box30485_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_5_gram8_run0 0 0 4 5 (76916472481186) true).map Grid.toRows)
private def box30485_5_gram8_right : Option (Grid 12) := box30485_5_gram8_rightRows.map Grid.ofRows
private theorem box30485_5_gram8_right_eq : splitChild? row30485Orientation.signs box30485_5_gram8_run0 0 0 4 5 (76916472481186) true = box30485_5_gram8_right := by decide +kernel

private def box30485_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_gram8_left.bind (run row30485Orientation.signs 32 0xb295b265957492747492756292ba65b976a9b2a996a792a7a29795b6a27696b592b5b26565a49574a964756265b976a996a7a59795b696b576949574a9649254756295b696b565a49574))).map Grid.toRows)
private def box30485_5_gram9_run0 : Option (Grid 12) := box30485_5_gram9_run0Rows.map Grid.ofRows
private theorem box30485_5_gram9_run0_eq : (box30485_5_gram8_left.bind (run row30485Orientation.signs 32 0xb295b265957492747492756292ba65b976a9b2a996a792a7a29795b6a27696b592b5b26565a49574a964756265b976a996a7a59795b696b576949574a9649254756295b696b565a49574)) = box30485_5_gram9_run0 := by decide +kernel

private def box30485_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_gram9_run0.bind (run row30485Orientation.signs 5 0xb295b265957492747492))).map Grid.toRows)
private def box30485_5_gram9_run32 : Option (Grid 12) := box30485_5_gram9_run32Rows.map Grid.ofRows
private theorem box30485_5_gram9_run32_eq : (box30485_5_gram9_run0.bind (run row30485Orientation.signs 5 0xb295b265957492747492)) = box30485_5_gram9_run32 := by decide +kernel

private theorem box30485_5_gram9_run : box30485_5_gram8_left.bind (run row30485Orientation.signs 37 0xb295b265957492747492756292ba65b976a9b2a996a792a7a29795b6a27696b592b5b26565a49574a964756265b976a996a7a59795b696b576949574a9649254756295b696b565a49574) = box30485_5_gram9_run32 :=
  run_from_eq row30485Orientation.signs 32 5 0xb295b265957492747492756292ba65b976a9b2a996a792a7a29795b6a27696b592b5b26565a49574a964756265b976a996a7a59795b696b576949574a9649254756295b696b565a49574 box30485_5_gram9_run0_eq (box30485_5_gram9_run32_eq)

def box30485_5_gram9 : Tree 12 := .close 37 0xb295b265957492747492756292ba65b976a9b2a996a792a7a29795b6a27696b592b5b26565a49574a964756265b976a996a7a59795b696b576949574a9649254756295b696b565a49574
private theorem box30485_5_gram9_checked : box30485_5_gram9.checkToFrom row30485Orientation.signs (fun _ => false) box30485_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box30485_5_gram9_run (by decide +kernel)

private def box30485_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_5_gram8_right.bind (run row30485Orientation.signs 7 0xa2b9a29792b6b26565a492749254))).map Grid.toRows)
private def box30485_5_gram10_run0 : Option (Grid 12) := box30485_5_gram10_run0Rows.map Grid.ofRows
private theorem box30485_5_gram10_run0_eq : (box30485_5_gram8_right.bind (run row30485Orientation.signs 7 0xa2b9a29792b6b26565a492749254)) = box30485_5_gram10_run0 := by decide +kernel

private theorem box30485_5_gram10_run : box30485_5_gram8_right.bind (run row30485Orientation.signs 7 0xa2b9a29792b6b26565a492749254) = box30485_5_gram10_run0 :=
  box30485_5_gram10_run0_eq

def box30485_5_gram10 : Tree 12 := .close 7 0xa2b9a29792b6b26565a492749254
private theorem box30485_5_gram10_checked : box30485_5_gram10.checkToFrom row30485Orientation.signs (fun _ => false) box30485_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box30485_5_gram10_run (by decide +kernel)

def box30485_5_gram8 : Tree 12 := .split 10 0x95b6756296a7769496a7769496a776a565a45461 4 5 (76916472481186) box30485_5_gram9 box30485_5_gram10
private theorem box30485_5_gram8_checked : box30485_5_gram8.checkToFrom row30485Orientation.signs (fun _ => false) box30485_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_5_gram8_run box30485_5_gram8_left_eq box30485_5_gram8_right_eq box30485_5_gram9_checked box30485_5_gram10_checked

def box30485_5_gram0 : Tree 12 := .split 2 0xa2748160 5 6 (114756288986714) box30485_5_gram1 box30485_5_gram8
private theorem box30485_5_gram0_checked : box30485_5_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_5_start = true :=
  Tree.checkToFrom_split_eq box30485_5_gram0_run box30485_5_gram0_left_eq box30485_5_gram0_right_eq box30485_5_gram1_checked box30485_5_gram8_checked

def box30485_5 : CoherenceTree 12 := .box box30485_5_gram0

theorem box30485_5_checked : box30485_5.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30485_5_gram0)
    box30485_5_start_eq box30485_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
