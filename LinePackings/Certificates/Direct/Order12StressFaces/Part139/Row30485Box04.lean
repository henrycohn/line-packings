module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30485_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30485_4_start : Option (Grid 12) := box30485_4_startRows.map Grid.ofRows
private theorem box30485_4_start_eq : (some (angleStart row30485Pattern row30485Cuts (205265626766245, 205635062673177))) = box30485_4_start := by decide +kernel

private def box30485_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_4_start.bind (run row30485Orientation.signs 1 0x5497))).map Grid.toRows)
private def box30485_4_gram0_run0 : Option (Grid 12) := box30485_4_gram0_run0Rows.map Grid.ofRows
private theorem box30485_4_gram0_run0_eq : (box30485_4_start.bind (run row30485Orientation.signs 1 0x5497)) = box30485_4_gram0_run0 := by decide +kernel

private theorem box30485_4_gram0_run : box30485_4_start.bind (run row30485Orientation.signs 1 0x5497) = box30485_4_gram0_run0 :=
  box30485_4_gram0_run0_eq

private def box30485_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_4_gram0_run0 0 0 5 6 (114066519206825) false).map Grid.toRows)
private def box30485_4_gram0_left : Option (Grid 12) := box30485_4_gram0_leftRows.map Grid.ofRows
private theorem box30485_4_gram0_left_eq : splitChild? row30485Orientation.signs box30485_4_gram0_run0 0 0 5 6 (114066519206825) false = box30485_4_gram0_left := by decide +kernel

private def box30485_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_4_gram0_run0 0 0 5 6 (114066519206825) true).map Grid.toRows)
private def box30485_4_gram0_right : Option (Grid 12) := box30485_4_gram0_rightRows.map Grid.ofRows
private theorem box30485_4_gram0_right_eq : splitChild? row30485Orientation.signs box30485_4_gram0_run0 0 0 5 6 (114066519206825) true = box30485_4_gram0_right := by decide +kernel

private def box30485_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_4_gram0_left.bind (run row30485Orientation.signs 7 0x96a7769496a74072706550627652))).map Grid.toRows)
private def box30485_4_gram1_run0 : Option (Grid 12) := box30485_4_gram1_run0Rows.map Grid.ofRows
private theorem box30485_4_gram1_run0_eq : (box30485_4_gram0_left.bind (run row30485Orientation.signs 7 0x96a7769496a74072706550627652)) = box30485_4_gram1_run0 := by decide +kernel

private theorem box30485_4_gram1_run : box30485_4_gram0_left.bind (run row30485Orientation.signs 7 0x96a7769496a74072706550627652) = box30485_4_gram1_run0 :=
  box30485_4_gram1_run0_eq

private def box30485_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_4_gram1_run0 0 0 4 5 (100686198473807) false).map Grid.toRows)
private def box30485_4_gram1_left : Option (Grid 12) := box30485_4_gram1_leftRows.map Grid.ofRows
private theorem box30485_4_gram1_left_eq : splitChild? row30485Orientation.signs box30485_4_gram1_run0 0 0 4 5 (100686198473807) false = box30485_4_gram1_left := by decide +kernel

private def box30485_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_4_gram1_run0 0 0 4 5 (100686198473807) true).map Grid.toRows)
private def box30485_4_gram1_right : Option (Grid 12) := box30485_4_gram1_rightRows.map Grid.ofRows
private theorem box30485_4_gram1_right_eq : splitChild? row30485Orientation.signs box30485_4_gram1_run0 0 0 4 5 (100686198473807) true = box30485_4_gram1_right := by decide +kernel

private theorem box30485_4_gram2_run : box30485_4_gram1_left.bind (run row30485Orientation.signs 0 0x0) = box30485_4_gram1_left :=
  run_from_zero row30485Orientation.signs 0 box30485_4_gram1_left

private def box30485_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_4_gram1_left 0 0 5 6 (68282247473649) false).map Grid.toRows)
private def box30485_4_gram2_left : Option (Grid 12) := box30485_4_gram2_leftRows.map Grid.ofRows
private theorem box30485_4_gram2_left_eq : splitChild? row30485Orientation.signs box30485_4_gram1_left 0 0 5 6 (68282247473649) false = box30485_4_gram2_left := by decide +kernel

private def box30485_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_4_gram1_left 0 0 5 6 (68282247473649) true).map Grid.toRows)
private def box30485_4_gram2_right : Option (Grid 12) := box30485_4_gram2_rightRows.map Grid.ofRows
private theorem box30485_4_gram2_right_eq : splitChild? row30485Orientation.signs box30485_4_gram1_left 0 0 5 6 (68282247473649) true = box30485_4_gram2_right := by decide +kernel

private def box30485_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_4_gram2_left.bind (run row30485Orientation.signs 2 0x60525061))).map Grid.toRows)
private def box30485_4_gram3_run0 : Option (Grid 12) := box30485_4_gram3_run0Rows.map Grid.ofRows
private theorem box30485_4_gram3_run0_eq : (box30485_4_gram2_left.bind (run row30485Orientation.signs 2 0x60525061)) = box30485_4_gram3_run0 := by decide +kernel

private theorem box30485_4_gram3_run : box30485_4_gram2_left.bind (run row30485Orientation.signs 2 0x60525061) = box30485_4_gram3_run0 :=
  box30485_4_gram3_run0_eq

def box30485_4_gram3 : Tree 12 := .close 2 0x60525061
private theorem box30485_4_gram3_checked : box30485_4_gram3.checkToFrom row30485Orientation.signs (fun _ => false) box30485_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30485_4_gram3_run (by decide +kernel)

private def box30485_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_4_gram2_right.bind (run row30485Orientation.signs 7 0x95b74072b76295b6b26570655061))).map Grid.toRows)
private def box30485_4_gram4_run0 : Option (Grid 12) := box30485_4_gram4_run0Rows.map Grid.ofRows
private theorem box30485_4_gram4_run0_eq : (box30485_4_gram2_right.bind (run row30485Orientation.signs 7 0x95b74072b76295b6b26570655061)) = box30485_4_gram4_run0 := by decide +kernel

private theorem box30485_4_gram4_run : box30485_4_gram2_right.bind (run row30485Orientation.signs 7 0x95b74072b76295b6b26570655061) = box30485_4_gram4_run0 :=
  box30485_4_gram4_run0_eq

private def box30485_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_4_gram4_run0 0 0 4 5 (59295569200858) false).map Grid.toRows)
private def box30485_4_gram4_left : Option (Grid 12) := box30485_4_gram4_leftRows.map Grid.ofRows
private theorem box30485_4_gram4_left_eq : splitChild? row30485Orientation.signs box30485_4_gram4_run0 0 0 4 5 (59295569200858) false = box30485_4_gram4_left := by decide +kernel

private def box30485_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_4_gram4_run0 0 0 4 5 (59295569200858) true).map Grid.toRows)
private def box30485_4_gram4_right : Option (Grid 12) := box30485_4_gram4_rightRows.map Grid.ofRows
private theorem box30485_4_gram4_right_eq : splitChild? row30485Orientation.signs box30485_4_gram4_run0 0 0 4 5 (59295569200858) true = box30485_4_gram4_right := by decide +kernel

private def box30485_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_4_gram4_left.bind (run row30485Orientation.signs 26 0x54b995b7b49797b5b47595747492b762756292bab7a976a9b2a995b7a29796b59274a9649254b76295b692b696b5957476547542))).map Grid.toRows)
private def box30485_4_gram5_run0 : Option (Grid 12) := box30485_4_gram5_run0Rows.map Grid.ofRows
private theorem box30485_4_gram5_run0_eq : (box30485_4_gram4_left.bind (run row30485Orientation.signs 26 0x54b995b7b49797b5b47595747492b762756292bab7a976a9b2a995b7a29796b59274a9649254b76295b692b696b5957476547542)) = box30485_4_gram5_run0 := by decide +kernel

private theorem box30485_4_gram5_run : box30485_4_gram4_left.bind (run row30485Orientation.signs 26 0x54b995b7b49797b5b47595747492b762756292bab7a976a9b2a995b7a29796b59274a9649254b76295b692b696b5957476547542) = box30485_4_gram5_run0 :=
  box30485_4_gram5_run0_eq

def box30485_4_gram5 : Tree 12 := .close 26 0x54b995b7b49797b5b47595747492b762756292bab7a976a9b2a995b7a29796b59274a9649254b76295b692b696b5957476547542
private theorem box30485_4_gram5_checked : box30485_4_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box30485_4_gram5_run (by decide +kernel)

private def box30485_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_4_gram4_right.bind (run row30485Orientation.signs 6 0x754054105074705440515041))).map Grid.toRows)
private def box30485_4_gram6_run0 : Option (Grid 12) := box30485_4_gram6_run0Rows.map Grid.ofRows
private theorem box30485_4_gram6_run0_eq : (box30485_4_gram4_right.bind (run row30485Orientation.signs 6 0x754054105074705440515041)) = box30485_4_gram6_run0 := by decide +kernel

private theorem box30485_4_gram6_run : box30485_4_gram4_right.bind (run row30485Orientation.signs 6 0x754054105074705440515041) = box30485_4_gram6_run0 :=
  box30485_4_gram6_run0_eq

def box30485_4_gram6 : Tree 12 := .close 6 0x754054105074705440515041
private theorem box30485_4_gram6_checked : box30485_4_gram6.checkToFrom row30485Orientation.signs (fun _ => false) box30485_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box30485_4_gram6_run (by decide +kernel)

def box30485_4_gram4 : Tree 12 := .split 7 0x95b74072b76295b6b26570655061 4 5 (59295569200858) box30485_4_gram5 box30485_4_gram6
private theorem box30485_4_gram4_checked : box30485_4_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_4_gram4_run box30485_4_gram4_left_eq box30485_4_gram4_right_eq box30485_4_gram5_checked box30485_4_gram6_checked

def box30485_4_gram2 : Tree 12 := .split 0 0x0 5 6 (68282247473649) box30485_4_gram3 box30485_4_gram4
private theorem box30485_4_gram2_checked : box30485_4_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_4_gram2_run box30485_4_gram2_left_eq box30485_4_gram2_right_eq box30485_4_gram3_checked box30485_4_gram4_checked

private def box30485_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_4_gram1_right.bind (run row30485Orientation.signs 5 0x40727052704240515041))).map Grid.toRows)
private def box30485_4_gram7_run0 : Option (Grid 12) := box30485_4_gram7_run0Rows.map Grid.ofRows
private theorem box30485_4_gram7_run0_eq : (box30485_4_gram1_right.bind (run row30485Orientation.signs 5 0x40727052704240515041)) = box30485_4_gram7_run0 := by decide +kernel

private theorem box30485_4_gram7_run : box30485_4_gram1_right.bind (run row30485Orientation.signs 5 0x40727052704240515041) = box30485_4_gram7_run0 :=
  box30485_4_gram7_run0_eq

def box30485_4_gram7 : Tree 12 := .close 5 0x40727052704240515041
private theorem box30485_4_gram7_checked : box30485_4_gram7.checkToFrom row30485Orientation.signs (fun _ => false) box30485_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_4_gram7_run (by decide +kernel)

def box30485_4_gram1 : Tree 12 := .split 7 0x96a7769496a74072706550627652 4 5 (100686198473807) box30485_4_gram2 box30485_4_gram7
private theorem box30485_4_gram1_checked : box30485_4_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_4_gram1_run box30485_4_gram1_left_eq box30485_4_gram1_right_eq box30485_4_gram2_checked box30485_4_gram7_checked

private def box30485_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_4_gram0_right.bind (run row30485Orientation.signs 10 0x96a795b67694756296a7769496a776a565a45461))).map Grid.toRows)
private def box30485_4_gram8_run0 : Option (Grid 12) := box30485_4_gram8_run0Rows.map Grid.ofRows
private theorem box30485_4_gram8_run0_eq : (box30485_4_gram0_right.bind (run row30485Orientation.signs 10 0x96a795b67694756296a7769496a776a565a45461)) = box30485_4_gram8_run0 := by decide +kernel

private theorem box30485_4_gram8_run : box30485_4_gram0_right.bind (run row30485Orientation.signs 10 0x96a795b67694756296a7769496a776a565a45461) = box30485_4_gram8_run0 :=
  box30485_4_gram8_run0_eq

private def box30485_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_4_gram8_run0 0 0 4 5 (76850031072314) false).map Grid.toRows)
private def box30485_4_gram8_left : Option (Grid 12) := box30485_4_gram8_leftRows.map Grid.ofRows
private theorem box30485_4_gram8_left_eq : splitChild? row30485Orientation.signs box30485_4_gram8_run0 0 0 4 5 (76850031072314) false = box30485_4_gram8_left := by decide +kernel

private def box30485_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_4_gram8_run0 0 0 4 5 (76850031072314) true).map Grid.toRows)
private def box30485_4_gram8_right : Option (Grid 12) := box30485_4_gram8_rightRows.map Grid.ofRows
private theorem box30485_4_gram8_right_eq : splitChild? row30485Orientation.signs box30485_4_gram8_run0 0 0 4 5 (76850031072314) true = box30485_4_gram8_right := by decide +kernel

private def box30485_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_4_gram8_left.bind (run row30485Orientation.signs 19 0x92b5b265957492749254756265b976a996a7549795b696b59574a964756295b696b565a49574))).map Grid.toRows)
private def box30485_4_gram9_run0 : Option (Grid 12) := box30485_4_gram9_run0Rows.map Grid.ofRows
private theorem box30485_4_gram9_run0_eq : (box30485_4_gram8_left.bind (run row30485Orientation.signs 19 0x92b5b265957492749254756265b976a996a7549795b696b59574a964756295b696b565a49574)) = box30485_4_gram9_run0 := by decide +kernel

private theorem box30485_4_gram9_run : box30485_4_gram8_left.bind (run row30485Orientation.signs 19 0x92b5b265957492749254756265b976a996a7549795b696b59574a964756295b696b565a49574) = box30485_4_gram9_run0 :=
  box30485_4_gram9_run0_eq

def box30485_4_gram9 : Tree 12 := .close 19 0x92b5b265957492749254756265b976a996a7549795b696b59574a964756295b696b565a49574
private theorem box30485_4_gram9_checked : box30485_4_gram9.checkToFrom row30485Orientation.signs (fun _ => false) box30485_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box30485_4_gram9_run (by decide +kernel)

private def box30485_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_4_gram8_right.bind (run row30485Orientation.signs 9 0xb2a9a29792b6b26565a49274a96496549254))).map Grid.toRows)
private def box30485_4_gram10_run0 : Option (Grid 12) := box30485_4_gram10_run0Rows.map Grid.ofRows
private theorem box30485_4_gram10_run0_eq : (box30485_4_gram8_right.bind (run row30485Orientation.signs 9 0xb2a9a29792b6b26565a49274a96496549254)) = box30485_4_gram10_run0 := by decide +kernel

private theorem box30485_4_gram10_run : box30485_4_gram8_right.bind (run row30485Orientation.signs 9 0xb2a9a29792b6b26565a49274a96496549254) = box30485_4_gram10_run0 :=
  box30485_4_gram10_run0_eq

def box30485_4_gram10 : Tree 12 := .close 9 0xb2a9a29792b6b26565a49274a96496549254
private theorem box30485_4_gram10_checked : box30485_4_gram10.checkToFrom row30485Orientation.signs (fun _ => false) box30485_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box30485_4_gram10_run (by decide +kernel)

def box30485_4_gram8 : Tree 12 := .split 10 0x96a795b67694756296a7769496a776a565a45461 4 5 (76850031072314) box30485_4_gram9 box30485_4_gram10
private theorem box30485_4_gram8_checked : box30485_4_gram8.checkToFrom row30485Orientation.signs (fun _ => false) box30485_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_4_gram8_run box30485_4_gram8_left_eq box30485_4_gram8_right_eq box30485_4_gram9_checked box30485_4_gram10_checked

def box30485_4_gram0 : Tree 12 := .split 1 0x5497 5 6 (114066519206825) box30485_4_gram1 box30485_4_gram8
private theorem box30485_4_gram0_checked : box30485_4_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_4_start = true :=
  Tree.checkToFrom_split_eq box30485_4_gram0_run box30485_4_gram0_left_eq box30485_4_gram0_right_eq box30485_4_gram1_checked box30485_4_gram8_checked

def box30485_4 : CoherenceTree 12 := .box box30485_4_gram0

theorem box30485_4_checked : box30485_4.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30485_4_gram0)
    box30485_4_start_eq box30485_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
