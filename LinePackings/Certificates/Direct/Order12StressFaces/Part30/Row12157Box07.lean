module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12157_7_start : Option (Grid 12) := box12157_7_startRows.map Grid.ofRows
private theorem box12157_7_start_eq : (some (angleStart row12157Pattern row12157Cuts (206373934487043, 206743370393976))) = box12157_7_start := by decide +kernel

private def box12157_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_start.bind (run row12157Orientation.signs 19 0x506260523210b6a9a9b6729621303210b6a9a9b697b697a621303210a7b9b6a9b296a9644031))).map Grid.toRows)
private def box12157_7_gram0_run0 : Option (Grid 12) := box12157_7_gram0_run0Rows.map Grid.ofRows
private theorem box12157_7_gram0_run0_eq : (box12157_7_start.bind (run row12157Orientation.signs 19 0x506260523210b6a9a9b6729621303210b6a9a9b697b697a621303210a7b9b6a9b296a9644031)) = box12157_7_gram0_run0 := by decide +kernel

private theorem box12157_7_gram0_run : box12157_7_start.bind (run row12157Orientation.signs 19 0x506260523210b6a9a9b6729621303210b6a9a9b697b697a621303210a7b9b6a9b296a9644031) = box12157_7_gram0_run0 :=
  box12157_7_gram0_run0_eq

private def box12157_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_7_gram0_run0 0 0 5 11 (-125792703529391) false).map Grid.toRows)
private def box12157_7_gram0_left : Option (Grid 12) := box12157_7_gram0_leftRows.map Grid.ofRows
private theorem box12157_7_gram0_left_eq : splitChild? row12157Orientation.signs box12157_7_gram0_run0 0 0 5 11 (-125792703529391) false = box12157_7_gram0_left := by decide +kernel

private def box12157_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_7_gram0_run0 0 0 5 11 (-125792703529391) true).map Grid.toRows)
private def box12157_7_gram0_right : Option (Grid 12) := box12157_7_gram0_rightRows.map Grid.ofRows
private theorem box12157_7_gram0_right_eq : splitChild? row12157Orientation.signs box12157_7_gram0_run0 0 0 5 11 (-125792703529391) true = box12157_7_gram0_right := by decide +kernel

private def box12157_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_gram0_left.bind (run row12157Orientation.signs 1 0xb375))).map Grid.toRows)
private def box12157_7_gram1_run0 : Option (Grid 12) := box12157_7_gram1_run0Rows.map Grid.ofRows
private theorem box12157_7_gram1_run0_eq : (box12157_7_gram0_left.bind (run row12157Orientation.signs 1 0xb375)) = box12157_7_gram1_run0 := by decide +kernel

private theorem box12157_7_gram1_run : box12157_7_gram0_left.bind (run row12157Orientation.signs 1 0xb375) = box12157_7_gram1_run0 :=
  box12157_7_gram1_run0_eq

private def box12157_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_7_gram1_run0 0 0 5 11 (-166268036961684) false).map Grid.toRows)
private def box12157_7_gram1_left : Option (Grid 12) := box12157_7_gram1_leftRows.map Grid.ofRows
private theorem box12157_7_gram1_left_eq : splitChild? row12157Orientation.signs box12157_7_gram1_run0 0 0 5 11 (-166268036961684) false = box12157_7_gram1_left := by decide +kernel

private def box12157_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_7_gram1_run0 0 0 5 11 (-166268036961684) true).map Grid.toRows)
private def box12157_7_gram1_right : Option (Grid 12) := box12157_7_gram1_rightRows.map Grid.ofRows
private theorem box12157_7_gram1_right_eq : splitChild? row12157Orientation.signs box12157_7_gram1_run0 0 0 5 11 (-166268036961684) true = box12157_7_gram1_right := by decide +kernel

private def box12157_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_gram1_left.bind (run row12157Orientation.signs 32 0x809290829041403143214310421090b640b6b0737063608260529021708391b2506263526032321087a5b1838173635221303210a7b987a597212130321032b8b2a5a28686a54295a865b0832130b4a964a932b863b7a9b695b6a8b586b5b6a5b375b265))).map Grid.toRows)
private def box12157_7_gram2_run0 : Option (Grid 12) := box12157_7_gram2_run0Rows.map Grid.ofRows
private theorem box12157_7_gram2_run0_eq : (box12157_7_gram1_left.bind (run row12157Orientation.signs 32 0x809290829041403143214310421090b640b6b0737063608260529021708391b2506263526032321087a5b1838173635221303210a7b987a597212130321032b8b2a5a28686a54295a865b0832130b4a964a932b863b7a9b695b6a8b586b5b6a5b375b265)) = box12157_7_gram2_run0 := by decide +kernel

private def box12157_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_gram2_run0.bind (run row12157Orientation.signs 18 0x809290829041403143214310421090b640b6b0737063608260529021708391b250626352))).map Grid.toRows)
private def box12157_7_gram2_run32 : Option (Grid 12) := box12157_7_gram2_run32Rows.map Grid.ofRows
private theorem box12157_7_gram2_run32_eq : (box12157_7_gram2_run0.bind (run row12157Orientation.signs 18 0x809290829041403143214310421090b640b6b0737063608260529021708391b250626352)) = box12157_7_gram2_run32 := by decide +kernel

private theorem box12157_7_gram2_run : box12157_7_gram1_left.bind (run row12157Orientation.signs 50 0x809290829041403143214310421090b640b6b0737063608260529021708391b2506263526032321087a5b1838173635221303210a7b987a597212130321032b8b2a5a28686a54295a865b0832130b4a964a932b863b7a9b695b6a8b586b5b6a5b375b265) = box12157_7_gram2_run32 :=
  run_from_eq row12157Orientation.signs 32 18 0x809290829041403143214310421090b640b6b0737063608260529021708391b2506263526032321087a5b1838173635221303210a7b987a597212130321032b8b2a5a28686a54295a865b0832130b4a964a932b863b7a9b695b6a8b586b5b6a5b375b265 box12157_7_gram2_run0_eq (box12157_7_gram2_run32_eq)

def box12157_7_gram2 : Tree 12 := .close 50 0x809290829041403143214310421090b640b6b0737063608260529021708391b2506263526032321087a5b1838173635221303210a7b987a597212130321032b8b2a5a28686a54295a865b0832130b4a964a932b863b7a9b695b6a8b586b5b6a5b375b265
private theorem box12157_7_gram2_checked : box12157_7_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box12157_7_gram2_run (by decide +kernel)

private def box12157_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_gram1_right.bind (run row12157Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box12157_7_gram3_run0 : Option (Grid 12) := box12157_7_gram3_run0Rows.map Grid.ofRows
private theorem box12157_7_gram3_run0_eq : (box12157_7_gram1_right.bind (run row12157Orientation.signs 1 0x53b8)) = box12157_7_gram3_run0 := by decide +kernel

private theorem box12157_7_gram3_run : box12157_7_gram1_right.bind (run row12157Orientation.signs 1 0x53b8) = box12157_7_gram3_run0 :=
  box12157_7_gram3_run0_eq

private def box12157_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_7_gram3_run0 0 0 6 11 (57801715337282) false).map Grid.toRows)
private def box12157_7_gram3_left : Option (Grid 12) := box12157_7_gram3_leftRows.map Grid.ofRows
private theorem box12157_7_gram3_left_eq : splitChild? row12157Orientation.signs box12157_7_gram3_run0 0 0 6 11 (57801715337282) false = box12157_7_gram3_left := by decide +kernel

private def box12157_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_7_gram3_run0 0 0 6 11 (57801715337282) true).map Grid.toRows)
private def box12157_7_gram3_right : Option (Grid 12) := box12157_7_gram3_rightRows.map Grid.ofRows
private theorem box12157_7_gram3_right_eq : splitChild? row12157Orientation.signs box12157_7_gram3_run0 0 0 6 11 (57801715337282) true = box12157_7_gram3_right := by decide +kernel

private def box12157_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_gram3_left.bind (run row12157Orientation.signs 3 0xb4a964a995b6))).map Grid.toRows)
private def box12157_7_gram4_run0 : Option (Grid 12) := box12157_7_gram4_run0Rows.map Grid.ofRows
private theorem box12157_7_gram4_run0_eq : (box12157_7_gram3_left.bind (run row12157Orientation.signs 3 0xb4a964a995b6)) = box12157_7_gram4_run0 := by decide +kernel

private theorem box12157_7_gram4_run : box12157_7_gram3_left.bind (run row12157Orientation.signs 3 0xb4a964a995b6) = box12157_7_gram4_run0 :=
  box12157_7_gram4_run0_eq

private def box12157_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_7_gram4_run0 0 0 5 11 (-146030370245538) false).map Grid.toRows)
private def box12157_7_gram4_left : Option (Grid 12) := box12157_7_gram4_leftRows.map Grid.ofRows
private theorem box12157_7_gram4_left_eq : splitChild? row12157Orientation.signs box12157_7_gram4_run0 0 0 5 11 (-146030370245538) false = box12157_7_gram4_left := by decide +kernel

private def box12157_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_7_gram4_run0 0 0 5 11 (-146030370245538) true).map Grid.toRows)
private def box12157_7_gram4_right : Option (Grid 12) := box12157_7_gram4_rightRows.map Grid.ofRows
private theorem box12157_7_gram4_right_eq : splitChild? row12157Orientation.signs box12157_7_gram4_run0 0 0 5 11 (-146030370245538) true = box12157_7_gram4_right := by decide +kernel

private def box12157_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_gram4_left.bind (run row12157Orientation.signs 32 0x8092908290414031431090b640b68265b083b0737063865391b26082b36290626352638086303210b183708381736082635260522130321087a586a5b2a5a2855083213053b832b8a8b586b5b375b265))).map Grid.toRows)
private def box12157_7_gram5_run0 : Option (Grid 12) := box12157_7_gram5_run0Rows.map Grid.ofRows
private theorem box12157_7_gram5_run0_eq : (box12157_7_gram4_left.bind (run row12157Orientation.signs 32 0x8092908290414031431090b640b68265b083b0737063865391b26082b36290626352638086303210b183708381736082635260522130321087a586a5b2a5a2855083213053b832b8a8b586b5b375b265)) = box12157_7_gram5_run0 := by decide +kernel

private def box12157_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_gram5_run0.bind (run row12157Orientation.signs 8 0x8092908290414031431090b640b68265))).map Grid.toRows)
private def box12157_7_gram5_run32 : Option (Grid 12) := box12157_7_gram5_run32Rows.map Grid.ofRows
private theorem box12157_7_gram5_run32_eq : (box12157_7_gram5_run0.bind (run row12157Orientation.signs 8 0x8092908290414031431090b640b68265)) = box12157_7_gram5_run32 := by decide +kernel

private theorem box12157_7_gram5_run : box12157_7_gram4_left.bind (run row12157Orientation.signs 40 0x8092908290414031431090b640b68265b083b0737063865391b26082b36290626352638086303210b183708381736082635260522130321087a586a5b2a5a2855083213053b832b8a8b586b5b375b265) = box12157_7_gram5_run32 :=
  run_from_eq row12157Orientation.signs 32 8 0x8092908290414031431090b640b68265b083b0737063865391b26082b36290626352638086303210b183708381736082635260522130321087a586a5b2a5a2855083213053b832b8a8b586b5b375b265 box12157_7_gram5_run0_eq (box12157_7_gram5_run32_eq)

def box12157_7_gram5 : Tree 12 := .close 40 0x8092908290414031431090b640b68265b083b0737063865391b26082b36290626352638086303210b183708381736082635260522130321087a586a5b2a5a2855083213053b832b8a8b586b5b375b265
private theorem box12157_7_gram5_checked : box12157_7_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box12157_7_gram5_run (by decide +kernel)

private def box12157_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_gram4_right.bind (run row12157Orientation.signs 31 0x321021b932b892b5b293b183b1738173b3929382917293626352321053b887a5b3626352213032106392213032102130329893b5b295936595baa8b5b265))).map Grid.toRows)
private def box12157_7_gram6_run0 : Option (Grid 12) := box12157_7_gram6_run0Rows.map Grid.ofRows
private theorem box12157_7_gram6_run0_eq : (box12157_7_gram4_right.bind (run row12157Orientation.signs 31 0x321021b932b892b5b293b183b1738173b3929382917293626352321053b887a5b3626352213032106392213032102130329893b5b295936595baa8b5b265)) = box12157_7_gram6_run0 := by decide +kernel

private theorem box12157_7_gram6_run : box12157_7_gram4_right.bind (run row12157Orientation.signs 31 0x321021b932b892b5b293b183b1738173b3929382917293626352321053b887a5b3626352213032106392213032102130329893b5b295936595baa8b5b265) = box12157_7_gram6_run0 :=
  box12157_7_gram6_run0_eq

def box12157_7_gram6 : Tree 12 := .close 31 0x321021b932b892b5b293b183b1738173b3929382917293626352321053b887a5b3626352213032106392213032102130329893b5b295936595baa8b5b265
private theorem box12157_7_gram6_checked : box12157_7_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_7_gram6_run (by decide +kernel)

def box12157_7_gram4 : Tree 12 := .split 3 0xb4a964a995b6 5 11 (-146030370245538) box12157_7_gram5 box12157_7_gram6
private theorem box12157_7_gram4_checked : box12157_7_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box12157_7_gram4_run box12157_7_gram4_left_eq box12157_7_gram4_right_eq box12157_7_gram5_checked box12157_7_gram6_checked

private def box12157_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_gram3_right.bind (run row12157Orientation.signs 32 0x3210329893a72197a9b6a7b697b6a3b6b9a697a693a67296b376a376a36592657263b36263522130321095baa6b9b6a963b72197a9b6a7b697b695b6b9a6b296b276))).map Grid.toRows)
private def box12157_7_gram7_run0 : Option (Grid 12) := box12157_7_gram7_run0Rows.map Grid.ofRows
private theorem box12157_7_gram7_run0_eq : (box12157_7_gram3_right.bind (run row12157Orientation.signs 32 0x3210329893a72197a9b6a7b697b6a3b6b9a697a693a67296b376a376a36592657263b36263522130321095baa6b9b6a963b72197a9b6a7b697b695b6b9a6b296b276)) = box12157_7_gram7_run0 := by decide +kernel

private def box12157_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_gram7_run0.bind (run row12157Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12157_7_gram7_run32 : Option (Grid 12) := box12157_7_gram7_run32Rows.map Grid.ofRows
private theorem box12157_7_gram7_run32_eq : (box12157_7_gram7_run0.bind (run row12157Orientation.signs 1 0x3210)) = box12157_7_gram7_run32 := by decide +kernel

private theorem box12157_7_gram7_run : box12157_7_gram3_right.bind (run row12157Orientation.signs 33 0x3210329893a72197a9b6a7b697b6a3b6b9a697a693a67296b376a376a36592657263b36263522130321095baa6b9b6a963b72197a9b6a7b697b695b6b9a6b296b276) = box12157_7_gram7_run32 :=
  run_from_eq row12157Orientation.signs 32 1 0x3210329893a72197a9b6a7b697b6a3b6b9a697a693a67296b376a376a36592657263b36263522130321095baa6b9b6a963b72197a9b6a7b697b695b6b9a6b296b276 box12157_7_gram7_run0_eq (box12157_7_gram7_run32_eq)

def box12157_7_gram7 : Tree 12 := .close 33 0x3210329893a72197a9b6a7b697b6a3b6b9a697a693a67296b376a376a36592657263b36263522130321095baa6b9b6a963b72197a9b6a7b697b695b6b9a6b296b276
private theorem box12157_7_gram7_checked : box12157_7_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box12157_7_gram7_run (by decide +kernel)

def box12157_7_gram3 : Tree 12 := .split 1 0x53b8 6 11 (57801715337282) box12157_7_gram4 box12157_7_gram7
private theorem box12157_7_gram3_checked : box12157_7_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12157_7_gram3_run box12157_7_gram3_left_eq box12157_7_gram3_right_eq box12157_7_gram4_checked box12157_7_gram7_checked

def box12157_7_gram1 : Tree 12 := .split 1 0xb375 5 11 (-166268036961684) box12157_7_gram2 box12157_7_gram3
private theorem box12157_7_gram1_checked : box12157_7_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_7_gram1_run box12157_7_gram1_left_eq box12157_7_gram1_right_eq box12157_7_gram2_checked box12157_7_gram3_checked

private def box12157_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_7_gram0_right.bind (run row12157Orientation.signs 13 0x219393829362635293212130321091722130329893b595ba95b8))).map Grid.toRows)
private def box12157_7_gram8_run0 : Option (Grid 12) := box12157_7_gram8_run0Rows.map Grid.ofRows
private theorem box12157_7_gram8_run0_eq : (box12157_7_gram0_right.bind (run row12157Orientation.signs 13 0x219393829362635293212130321091722130329893b595ba95b8)) = box12157_7_gram8_run0 := by decide +kernel

private theorem box12157_7_gram8_run : box12157_7_gram0_right.bind (run row12157Orientation.signs 13 0x219393829362635293212130321091722130329893b595ba95b8) = box12157_7_gram8_run0 :=
  box12157_7_gram8_run0_eq

def box12157_7_gram8 : Tree 12 := .close 13 0x219393829362635293212130321091722130329893b595ba95b8
private theorem box12157_7_gram8_checked : box12157_7_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_7_gram8_run (by decide +kernel)

def box12157_7_gram0 : Tree 12 := .split 19 0x506260523210b6a9a9b6729621303210b6a9a9b697b697a621303210a7b9b6a9b296a9644031 5 11 (-125792703529391) box12157_7_gram1 box12157_7_gram8
private theorem box12157_7_gram0_checked : box12157_7_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_7_start = true :=
  Tree.checkToFrom_split_eq box12157_7_gram0_run box12157_7_gram0_left_eq box12157_7_gram0_right_eq box12157_7_gram1_checked box12157_7_gram8_checked

def box12157_7 : CoherenceTree 12 := .box box12157_7_gram0

theorem box12157_7_checked : box12157_7.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12157_7_gram0)
    box12157_7_start_eq box12157_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
