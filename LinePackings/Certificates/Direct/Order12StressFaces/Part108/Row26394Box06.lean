module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26394 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26394_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26394Pattern row26394Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box26394_6_start : Option (Grid 12) := box26394_6_startRows.map Grid.ofRows
private theorem box26394_6_start_eq : (some (angleStart row26394Pattern row26394Cuts (208590549928640, 208959985835573))) = box26394_6_start := by decide +kernel

private def box26394_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_6_start.bind (run row26394Orientation.signs 9 0x92a38273807332107398216073a9a3989043))).map Grid.toRows)
private def box26394_6_gram0_run0 : Option (Grid 12) := box26394_6_gram0_run0Rows.map Grid.ofRows
private theorem box26394_6_gram0_run0_eq : (box26394_6_start.bind (run row26394Orientation.signs 9 0x92a38273807332107398216073a9a3989043)) = box26394_6_gram0_run0 := by decide +kernel

private theorem box26394_6_gram0_run : box26394_6_start.bind (run row26394Orientation.signs 9 0x92a38273807332107398216073a9a3989043) = box26394_6_gram0_run0 :=
  box26394_6_gram0_run0_eq

private def box26394_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_6_gram0_run0 0 0 4 8 (99792575358610) false).map Grid.toRows)
private def box26394_6_gram0_left : Option (Grid 12) := box26394_6_gram0_leftRows.map Grid.ofRows
private theorem box26394_6_gram0_left_eq : splitChild? row26394Orientation.signs box26394_6_gram0_run0 0 0 4 8 (99792575358610) false = box26394_6_gram0_left := by decide +kernel

private def box26394_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_6_gram0_run0 0 0 4 8 (99792575358610) true).map Grid.toRows)
private def box26394_6_gram0_right : Option (Grid 12) := box26394_6_gram0_rightRows.map Grid.ofRows
private theorem box26394_6_gram0_right_eq : splitChild? row26394Orientation.signs box26394_6_gram0_run0 0 0 4 8 (99792575358610) true = box26394_6_gram0_right := by decide +kernel

private def box26394_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_6_gram0_left.bind (run row26394Orientation.signs 10 0x9184827332a09140a098a0879084908370838043))).map Grid.toRows)
private def box26394_6_gram1_run0 : Option (Grid 12) := box26394_6_gram1_run0Rows.map Grid.ofRows
private theorem box26394_6_gram1_run0_eq : (box26394_6_gram0_left.bind (run row26394Orientation.signs 10 0x9184827332a09140a098a0879084908370838043)) = box26394_6_gram1_run0 := by decide +kernel

private theorem box26394_6_gram1_run : box26394_6_gram0_left.bind (run row26394Orientation.signs 10 0x9184827332a09140a098a0879084908370838043) = box26394_6_gram1_run0 :=
  box26394_6_gram1_run0_eq

private def box26394_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_6_gram1_run0 0 0 4 8 (67678179699285) false).map Grid.toRows)
private def box26394_6_gram1_left : Option (Grid 12) := box26394_6_gram1_leftRows.map Grid.ofRows
private theorem box26394_6_gram1_left_eq : splitChild? row26394Orientation.signs box26394_6_gram1_run0 0 0 4 8 (67678179699285) false = box26394_6_gram1_left := by decide +kernel

private def box26394_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_6_gram1_run0 0 0 4 8 (67678179699285) true).map Grid.toRows)
private def box26394_6_gram1_right : Option (Grid 12) := box26394_6_gram1_rightRows.map Grid.ofRows
private theorem box26394_6_gram1_right_eq : splitChild? row26394Orientation.signs box26394_6_gram1_run0 0 0 4 8 (67678179699285) true = box26394_6_gram1_right := by decide +kernel

private def box26394_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_6_gram1_left.bind (run row26394Orientation.signs 6 0x809490848043907292812130))).map Grid.toRows)
private def box26394_6_gram2_run0 : Option (Grid 12) := box26394_6_gram2_run0Rows.map Grid.ofRows
private theorem box26394_6_gram2_run0_eq : (box26394_6_gram1_left.bind (run row26394Orientation.signs 6 0x809490848043907292812130)) = box26394_6_gram2_run0 := by decide +kernel

private theorem box26394_6_gram2_run : box26394_6_gram1_left.bind (run row26394Orientation.signs 6 0x809490848043907292812130) = box26394_6_gram2_run0 :=
  box26394_6_gram2_run0_eq

def box26394_6_gram2 : Tree 12 := .close 6 0x809490848043907292812130
private theorem box26394_6_gram2_checked : box26394_6_gram2.checkToFrom row26394Orientation.signs (fun _ => false) box26394_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box26394_6_gram2_run (by decide +kernel)

private def box26394_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_6_gram1_right.bind (run row26394Orientation.signs 14 0x82102198829780949072928182712180713070989087908481438043))).map Grid.toRows)
private def box26394_6_gram3_run0 : Option (Grid 12) := box26394_6_gram3_run0Rows.map Grid.ofRows
private theorem box26394_6_gram3_run0_eq : (box26394_6_gram1_right.bind (run row26394Orientation.signs 14 0x82102198829780949072928182712180713070989087908481438043)) = box26394_6_gram3_run0 := by decide +kernel

private theorem box26394_6_gram3_run : box26394_6_gram1_right.bind (run row26394Orientation.signs 14 0x82102198829780949072928182712180713070989087908481438043) = box26394_6_gram3_run0 :=
  box26394_6_gram3_run0_eq

def box26394_6_gram3 : Tree 12 := .close 14 0x82102198829780949072928182712180713070989087908481438043
private theorem box26394_6_gram3_checked : box26394_6_gram3.checkToFrom row26394Orientation.signs (fun _ => false) box26394_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box26394_6_gram3_run (by decide +kernel)

def box26394_6_gram1 : Tree 12 := .split 10 0x9184827332a09140a098a0879084908370838043 4 8 (67678179699285) box26394_6_gram2 box26394_6_gram3
private theorem box26394_6_gram1_checked : box26394_6_gram1.checkToFrom row26394Orientation.signs (fun _ => false) box26394_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26394_6_gram1_run box26394_6_gram1_left_eq box26394_6_gram1_right_eq box26394_6_gram2_checked box26394_6_gram3_checked

private def box26394_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_6_gram0_right.bind (run row26394Orientation.signs 18 0x8297908292808297928082979082928082979280829792808297804384a7748390838043))).map Grid.toRows)
private def box26394_6_gram4_run0 : Option (Grid 12) := box26394_6_gram4_run0Rows.map Grid.ofRows
private theorem box26394_6_gram4_run0_eq : (box26394_6_gram0_right.bind (run row26394Orientation.signs 18 0x8297908292808297928082979082928082979280829792808297804384a7748390838043)) = box26394_6_gram4_run0 := by decide +kernel

private theorem box26394_6_gram4_run : box26394_6_gram0_right.bind (run row26394Orientation.signs 18 0x8297908292808297928082979082928082979280829792808297804384a7748390838043) = box26394_6_gram4_run0 :=
  box26394_6_gram4_run0_eq

private def box26394_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_6_gram4_run0 0 0 4 8 (133122787145268) false).map Grid.toRows)
private def box26394_6_gram4_left : Option (Grid 12) := box26394_6_gram4_leftRows.map Grid.ofRows
private theorem box26394_6_gram4_left_eq : splitChild? row26394Orientation.signs box26394_6_gram4_run0 0 0 4 8 (133122787145268) false = box26394_6_gram4_left := by decide +kernel

private def box26394_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_6_gram4_run0 0 0 4 8 (133122787145268) true).map Grid.toRows)
private def box26394_6_gram4_right : Option (Grid 12) := box26394_6_gram4_rightRows.map Grid.ofRows
private theorem box26394_6_gram4_right_eq : splitChild? row26394Orientation.signs box26394_6_gram4_run0 0 0 4 8 (133122787145268) true = box26394_6_gram4_right := by decide +kernel

private def box26394_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_6_gram4_left.bind (run row26394Orientation.signs 32 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba21862176219280428021807198a2979287b1a561846084a182918286b1b2818271b2618261ba2186219280218071989287b1a56184a182918286b1b2818271b2618261862121807198b1a56184a182918286b18261b1a5618486b1ba818621b1a56184a18286b1ba8186218297b1a56184a18286b1ba81862192808297b1a56184a18286b1ba819041862192808297b1a56184a1829182ba8190418621928021808297a1829182908286b1928021808297b17571847483718370838143804390829280))).map Grid.toRows)
private def box26394_6_gram5_run0 : Option (Grid 12) := box26394_6_gram5_run0Rows.map Grid.ofRows
private theorem box26394_6_gram5_run0_eq : (box26394_6_gram4_left.bind (run row26394Orientation.signs 32 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba21862176219280428021807198a2979287b1a561846084a182918286b1b2818271b2618261ba2186219280218071989287b1a56184a182918286b1b2818271b2618261862121807198b1a56184a182918286b18261b1a5618486b1ba818621b1a56184a18286b1ba8186218297b1a56184a18286b1ba81862192808297b1a56184a18286b1ba819041862192808297b1a56184a1829182ba8190418621928021808297a1829182908286b1928021808297b17571847483718370838143804390829280)) = box26394_6_gram5_run0 := by decide +kernel

private def box26394_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_6_gram5_run0.bind (run row26394Orientation.signs 32 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba21862176219280428021807198a2979287b1a561846084a182918286b1b2818271b2618261ba2186219280218071989287b1a56184a182918286b1b2818271b2618261862121807198b1a56184a182918286b18261b1a5618486b1ba818621b1a56184a18286b1ba8186218297b1a56184a18286b1ba81862192808297b1a56184a182))).map Grid.toRows)
private def box26394_6_gram5_run32 : Option (Grid 12) := box26394_6_gram5_run32Rows.map Grid.ofRows
private theorem box26394_6_gram5_run32_eq : (box26394_6_gram5_run0.bind (run row26394Orientation.signs 32 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba21862176219280428021807198a2979287b1a561846084a182918286b1b2818271b2618261ba2186219280218071989287b1a56184a182918286b1b2818271b2618261862121807198b1a56184a182918286b18261b1a5618486b1ba818621b1a56184a18286b1ba8186218297b1a56184a18286b1ba81862192808297b1a56184a182)) = box26394_6_gram5_run32 := by decide +kernel

private def box26394_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_6_gram5_run32.bind (run row26394Orientation.signs 32 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba21862176219280428021807198a2979287b1a561846084a182918286b1b2818271b2618261ba2186219280218071989287b1a56184a182918286b1b2818271b2618261))).map Grid.toRows)
private def box26394_6_gram5_run64 : Option (Grid 12) := box26394_6_gram5_run64Rows.map Grid.ofRows
private theorem box26394_6_gram5_run64_eq : (box26394_6_gram5_run32.bind (run row26394Orientation.signs 32 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba21862176219280428021807198a2979287b1a561846084a182918286b1b2818271b2618261ba2186219280218071989287b1a56184a182918286b1b2818271b2618261)) = box26394_6_gram5_run64 := by decide +kernel

private def box26394_6_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_6_gram5_run64.bind (run row26394Orientation.signs 32 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba218621))).map Grid.toRows)
private def box26394_6_gram5_run96 : Option (Grid 12) := box26394_6_gram5_run96Rows.map Grid.ofRows
private theorem box26394_6_gram5_run96_eq : (box26394_6_gram5_run64.bind (run row26394Orientation.signs 32 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba218621)) = box26394_6_gram5_run96 := by decide +kernel

private def box26394_6_gram5_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_6_gram5_run96.bind (run row26394Orientation.signs 2 0xb1766174))).map Grid.toRows)
private def box26394_6_gram5_run128 : Option (Grid 12) := box26394_6_gram5_run128Rows.map Grid.ofRows
private theorem box26394_6_gram5_run128_eq : (box26394_6_gram5_run96.bind (run row26394Orientation.signs 2 0xb1766174)) = box26394_6_gram5_run128 := by decide +kernel

private theorem box26394_6_gram5_run : box26394_6_gram4_left.bind (run row26394Orientation.signs 130 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba21862176219280428021807198a2979287b1a561846084a182918286b1b2818271b2618261ba2186219280218071989287b1a56184a182918286b1b2818271b2618261862121807198b1a56184a182918286b18261b1a5618486b1ba818621b1a56184a18286b1ba8186218297b1a56184a18286b1ba81862192808297b1a56184a18286b1ba819041862192808297b1a56184a1829182ba8190418621928021808297a1829182908286b1928021808297b17571847483718370838143804390829280) = box26394_6_gram5_run128 :=
  run_from_eq row26394Orientation.signs 32 98 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba21862176219280428021807198a2979287b1a561846084a182918286b1b2818271b2618261ba2186219280218071989287b1a56184a182918286b1b2818271b2618261862121807198b1a56184a182918286b18261b1a5618486b1ba818621b1a56184a18286b1ba8186218297b1a56184a18286b1ba81862192808297b1a56184a18286b1ba819041862192808297b1a56184a1829182ba8190418621928021808297a1829182908286b1928021808297b17571847483718370838143804390829280 box26394_6_gram5_run0_eq (run_from_eq row26394Orientation.signs 32 66 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba21862176219280428021807198a2979287b1a561846084a182918286b1b2818271b2618261ba2186219280218071989287b1a56184a182918286b1b2818271b2618261862121807198b1a56184a182918286b18261b1a5618486b1ba818621b1a56184a18286b1ba8186218297b1a56184a18286b1ba81862192808297b1a56184a182 box26394_6_gram5_run32_eq (run_from_eq row26394Orientation.signs 32 34 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba21862176219280428021807198a2979287b1a561846084a182918286b1b2818271b2618261ba2186219280218071989287b1a56184a182918286b1b2818271b2618261 box26394_6_gram5_run64_eq (run_from_eq row26394Orientation.signs 32 2 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba218621 box26394_6_gram5_run96_eq (box26394_6_gram5_run128_eq))))

def box26394_6_gram5 : Tree 12 := .close 130 0xb176617474b271b2b172714276b1b261b721762142802180714071988297928742b6b476b1a56184a1829182b462706286b176b182b1b481b2818271b2618261ba21862176219280428021807198a2979287b1a561846084a182918286b1b2818271b2618261ba2186219280218071989287b1a56184a182918286b1b2818271b2618261862121807198b1a56184a182918286b18261b1a5618486b1ba818621b1a56184a18286b1ba8186218297b1a56184a18286b1ba81862192808297b1a56184a18286b1ba819041862192808297b1a56184a1829182ba8190418621928021808297a1829182908286b1928021808297b17571847483718370838143804390829280
private theorem box26394_6_gram5_checked : box26394_6_gram5.checkToFrom row26394Orientation.signs (fun _ => false) box26394_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box26394_6_gram5_run (by decide +kernel)

private def box26394_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_6_gram4_right.bind (run row26394Orientation.signs 1 0x9084))).map Grid.toRows)
private def box26394_6_gram6_run0 : Option (Grid 12) := box26394_6_gram6_run0Rows.map Grid.ofRows
private theorem box26394_6_gram6_run0_eq : (box26394_6_gram4_right.bind (run row26394Orientation.signs 1 0x9084)) = box26394_6_gram6_run0 := by decide +kernel

private theorem box26394_6_gram6_run : box26394_6_gram4_right.bind (run row26394Orientation.signs 1 0x9084) = box26394_6_gram6_run0 :=
  box26394_6_gram6_run0_eq

def box26394_6_gram6 : Tree 12 := .close 1 0x9084
private theorem box26394_6_gram6_checked : box26394_6_gram6.checkToFrom row26394Orientation.signs (fun _ => false) box26394_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box26394_6_gram6_run (by decide +kernel)

def box26394_6_gram4 : Tree 12 := .split 18 0x8297908292808297928082979082928082979280829792808297804384a7748390838043 4 8 (133122787145268) box26394_6_gram5 box26394_6_gram6
private theorem box26394_6_gram4_checked : box26394_6_gram4.checkToFrom row26394Orientation.signs (fun _ => false) box26394_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26394_6_gram4_run box26394_6_gram4_left_eq box26394_6_gram4_right_eq box26394_6_gram5_checked box26394_6_gram6_checked

def box26394_6_gram0 : Tree 12 := .split 9 0x92a38273807332107398216073a9a3989043 4 8 (99792575358610) box26394_6_gram1 box26394_6_gram4
private theorem box26394_6_gram0_checked : box26394_6_gram0.checkToFrom row26394Orientation.signs (fun _ => false) box26394_6_start = true :=
  Tree.checkToFrom_split_eq box26394_6_gram0_run box26394_6_gram0_left_eq box26394_6_gram0_right_eq box26394_6_gram1_checked box26394_6_gram4_checked

def box26394_6 : CoherenceTree 12 := .box box26394_6_gram0

theorem box26394_6_checked : box26394_6.withAngles row26394Pattern row26394Orientation.signs row26394Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26394Pattern) (s := row26394Orientation.signs) (cuts := row26394Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26394_6_gram0)
    box26394_6_start_eq box26394_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
