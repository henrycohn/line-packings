module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12431 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12431_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12431Pattern row12431Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12431_3_start : Option (Grid 12) := box12431_3_startRows.map Grid.ofRows
private theorem box12431_3_start_eq : (some (angleStart row12431Pattern row12431Cuts (206743370393976, 207112806300908))) = box12431_3_start := by decide +kernel

private def box12431_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_3_start.bind (run row12431Orientation.signs 8 0x2130b1a7a5b461a4a564875363723270))).map Grid.toRows)
private def box12431_3_gram0_run0 : Option (Grid 12) := box12431_3_gram0_run0Rows.map Grid.ofRows
private theorem box12431_3_gram0_run0_eq : (box12431_3_start.bind (run row12431Orientation.signs 8 0x2130b1a7a5b461a4a564875363723270)) = box12431_3_gram0_run0 := by decide +kernel

private theorem box12431_3_gram0_run : box12431_3_start.bind (run row12431Orientation.signs 8 0x2130b1a7a5b461a4a564875363723270) = box12431_3_gram0_run0 :=
  box12431_3_gram0_run0_eq

private def box12431_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_3_gram0_run0 0 0 5 10 (113092620262337) false).map Grid.toRows)
private def box12431_3_gram0_left : Option (Grid 12) := box12431_3_gram0_leftRows.map Grid.ofRows
private theorem box12431_3_gram0_left_eq : splitChild? row12431Orientation.signs box12431_3_gram0_run0 0 0 5 10 (113092620262337) false = box12431_3_gram0_left := by decide +kernel

private def box12431_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_3_gram0_run0 0 0 5 10 (113092620262337) true).map Grid.toRows)
private def box12431_3_gram0_right : Option (Grid 12) := box12431_3_gram0_rightRows.map Grid.ofRows
private theorem box12431_3_gram0_right_eq : splitChild? row12431Orientation.signs box12431_3_gram0_run0 0 0 5 10 (113092620262337) true = box12431_3_gram0_right := by decide +kernel

private def box12431_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_3_gram0_left.bind (run row12431Orientation.signs 32 0x3210329792a621a6a2b56152b271a2612130321065a993b8b1a8b19851a791a6a2762176b3a5b1a581a5a395b97576a495a4a164a3546152a57185ba65a993b885b753a751a774a5b3a57695b97595a451a4a354))).map Grid.toRows)
private def box12431_3_gram1_run0 : Option (Grid 12) := box12431_3_gram1_run0Rows.map Grid.ofRows
private theorem box12431_3_gram1_run0_eq : (box12431_3_gram0_left.bind (run row12431Orientation.signs 32 0x3210329792a621a6a2b56152b271a2612130321065a993b8b1a8b19851a791a6a2762176b3a5b1a581a5a395b97576a495a4a164a3546152a57185ba65a993b885b753a751a774a5b3a57695b97595a451a4a354)) = box12431_3_gram1_run0 := by decide +kernel

private def box12431_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_3_gram1_run0.bind (run row12431Orientation.signs 10 0x3210329792a621a6a2b56152b271a26121303210))).map Grid.toRows)
private def box12431_3_gram1_run32 : Option (Grid 12) := box12431_3_gram1_run32Rows.map Grid.ofRows
private theorem box12431_3_gram1_run32_eq : (box12431_3_gram1_run0.bind (run row12431Orientation.signs 10 0x3210329792a621a6a2b56152b271a26121303210)) = box12431_3_gram1_run32 := by decide +kernel

private theorem box12431_3_gram1_run : box12431_3_gram0_left.bind (run row12431Orientation.signs 42 0x3210329792a621a6a2b56152b271a2612130321065a993b8b1a8b19851a791a6a2762176b3a5b1a581a5a395b97576a495a4a164a3546152a57185ba65a993b885b753a751a774a5b3a57695b97595a451a4a354) = box12431_3_gram1_run32 :=
  run_from_eq row12431Orientation.signs 32 10 0x3210329792a621a6a2b56152b271a2612130321065a993b8b1a8b19851a791a6a2762176b3a5b1a581a5a395b97576a495a4a164a3546152a57185ba65a993b885b753a751a774a5b3a57695b97595a451a4a354 box12431_3_gram1_run0_eq (box12431_3_gram1_run32_eq)

def box12431_3_gram1 : Tree 12 := .close 42 0x3210329792a621a6a2b56152b271a2612130321065a993b8b1a8b19851a791a6a2762176b3a5b1a581a5a395b97576a495a4a164a3546152a57185ba65a993b885b753a751a774a5b3a57695b97595a451a4a354
private theorem box12431_3_gram1_checked : box12431_3_gram1.checkToFrom row12431Orientation.signs (fun _ => false) box12431_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box12431_3_gram1_run (by decide +kernel)

private def box12431_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_3_gram0_right.bind (run row12431Orientation.signs 3 0x85b787b585b7))).map Grid.toRows)
private def box12431_3_gram2_run0 : Option (Grid 12) := box12431_3_gram2_run0Rows.map Grid.ofRows
private theorem box12431_3_gram2_run0_eq : (box12431_3_gram0_right.bind (run row12431Orientation.signs 3 0x85b787b585b7)) = box12431_3_gram2_run0 := by decide +kernel

private theorem box12431_3_gram2_run : box12431_3_gram0_right.bind (run row12431Orientation.signs 3 0x85b787b585b7) = box12431_3_gram2_run0 :=
  box12431_3_gram2_run0_eq

private def box12431_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_3_gram2_run0 0 0 5 10 (143829313395112) false).map Grid.toRows)
private def box12431_3_gram2_left : Option (Grid 12) := box12431_3_gram2_leftRows.map Grid.ofRows
private theorem box12431_3_gram2_left_eq : splitChild? row12431Orientation.signs box12431_3_gram2_run0 0 0 5 10 (143829313395112) false = box12431_3_gram2_left := by decide +kernel

private def box12431_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_3_gram2_run0 0 0 5 10 (143829313395112) true).map Grid.toRows)
private def box12431_3_gram2_right : Option (Grid 12) := box12431_3_gram2_rightRows.map Grid.ofRows
private theorem box12431_3_gram2_right_eq : splitChild? row12431Orientation.signs box12431_3_gram2_run0 0 0 5 10 (143829313395112) true = box12431_3_gram2_right := by decide +kernel

private def box12431_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_3_gram2_left.bind (run row12431Orientation.signs 11 0x3120218787b582953295938585baba75926595a465a4))).map Grid.toRows)
private def box12431_3_gram3_run0 : Option (Grid 12) := box12431_3_gram3_run0Rows.map Grid.ofRows
private theorem box12431_3_gram3_run0_eq : (box12431_3_gram2_left.bind (run row12431Orientation.signs 11 0x3120218787b582953295938585baba75926595a465a4)) = box12431_3_gram3_run0 := by decide +kernel

private theorem box12431_3_gram3_run : box12431_3_gram2_left.bind (run row12431Orientation.signs 11 0x3120218787b582953295938585baba75926595a465a4) = box12431_3_gram3_run0 :=
  box12431_3_gram3_run0_eq

def box12431_3_gram3 : Tree 12 := .close 11 0x3120218787b582953295938585baba75926595a465a4
private theorem box12431_3_gram3_checked : box12431_3_gram3.checkToFrom row12431Orientation.signs (fun _ => false) box12431_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box12431_3_gram3_run (by decide +kernel)

private def box12431_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_3_gram2_right.bind (run row12431Orientation.signs 32 0x71636372716276a17621632121306120321021bab1a8a28686b586958295ba75a594659481949164a15461549172b1626152603121306120321095b885b751a792a6a28687b586b58795b695869563958295b9856085b265b165b9a4b6a4a1546154215482a184ba95b885b751a7509787b58795b6958695b975b475427597a4a154908385ba93b885b7b1a751a7b39792a687b582b574a5b2a57495ba75b975a27595a465a4))).map Grid.toRows)
private def box12431_3_gram4_run0 : Option (Grid 12) := box12431_3_gram4_run0Rows.map Grid.ofRows
private theorem box12431_3_gram4_run0_eq : (box12431_3_gram2_right.bind (run row12431Orientation.signs 32 0x71636372716276a17621632121306120321021bab1a8a28686b586958295ba75a594659481949164a15461549172b1626152603121306120321095b885b751a792a6a28687b586b58795b695869563958295b9856085b265b165b9a4b6a4a1546154215482a184ba95b885b751a7509787b58795b6958695b975b475427597a4a154908385ba93b885b7b1a751a7b39792a687b582b574a5b2a57495ba75b975a27595a465a4)) = box12431_3_gram4_run0 := by decide +kernel

private def box12431_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_3_gram4_run0.bind (run row12431Orientation.signs 32 0x71636372716276a17621632121306120321021bab1a8a28686b586958295ba75a594659481949164a15461549172b1626152603121306120321095b885b751a792a6a28687b586b58795b695869563958295b9856085b265b165b9a4b6a4a1546154215482a1))).map Grid.toRows)
private def box12431_3_gram4_run32 : Option (Grid 12) := box12431_3_gram4_run32Rows.map Grid.ofRows
private theorem box12431_3_gram4_run32_eq : (box12431_3_gram4_run0.bind (run row12431Orientation.signs 32 0x71636372716276a17621632121306120321021bab1a8a28686b586958295ba75a594659481949164a15461549172b1626152603121306120321095b885b751a792a6a28687b586b58795b695869563958295b9856085b265b165b9a4b6a4a1546154215482a1)) = box12431_3_gram4_run32 := by decide +kernel

private def box12431_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_3_gram4_run32.bind (run row12431Orientation.signs 19 0x71636372716276a17621632121306120321021bab1a8a28686b586958295ba75a59465948194))).map Grid.toRows)
private def box12431_3_gram4_run64 : Option (Grid 12) := box12431_3_gram4_run64Rows.map Grid.ofRows
private theorem box12431_3_gram4_run64_eq : (box12431_3_gram4_run32.bind (run row12431Orientation.signs 19 0x71636372716276a17621632121306120321021bab1a8a28686b586958295ba75a59465948194)) = box12431_3_gram4_run64 := by decide +kernel

private theorem box12431_3_gram4_run : box12431_3_gram2_right.bind (run row12431Orientation.signs 83 0x71636372716276a17621632121306120321021bab1a8a28686b586958295ba75a594659481949164a15461549172b1626152603121306120321095b885b751a792a6a28687b586b58795b695869563958295b9856085b265b165b9a4b6a4a1546154215482a184ba95b885b751a7509787b58795b6958695b975b475427597a4a154908385ba93b885b7b1a751a7b39792a687b582b574a5b2a57495ba75b975a27595a465a4) = box12431_3_gram4_run64 :=
  run_from_eq row12431Orientation.signs 32 51 0x71636372716276a17621632121306120321021bab1a8a28686b586958295ba75a594659481949164a15461549172b1626152603121306120321095b885b751a792a6a28687b586b58795b695869563958295b9856085b265b165b9a4b6a4a1546154215482a184ba95b885b751a7509787b58795b6958695b975b475427597a4a154908385ba93b885b7b1a751a7b39792a687b582b574a5b2a57495ba75b975a27595a465a4 box12431_3_gram4_run0_eq (run_from_eq row12431Orientation.signs 32 19 0x71636372716276a17621632121306120321021bab1a8a28686b586958295ba75a594659481949164a15461549172b1626152603121306120321095b885b751a792a6a28687b586b58795b695869563958295b9856085b265b165b9a4b6a4a1546154215482a1 box12431_3_gram4_run32_eq (box12431_3_gram4_run64_eq))

def box12431_3_gram4 : Tree 12 := .close 83 0x71636372716276a17621632121306120321021bab1a8a28686b586958295ba75a594659481949164a15461549172b1626152603121306120321095b885b751a792a6a28687b586b58795b695869563958295b9856085b265b165b9a4b6a4a1546154215482a184ba95b885b751a7509787b58795b6958695b975b475427597a4a154908385ba93b885b7b1a751a7b39792a687b582b574a5b2a57495ba75b975a27595a465a4
private theorem box12431_3_gram4_checked : box12431_3_gram4.checkToFrom row12431Orientation.signs (fun _ => false) box12431_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box12431_3_gram4_run (by decide +kernel)

def box12431_3_gram2 : Tree 12 := .split 3 0x85b787b585b7 5 10 (143829313395112) box12431_3_gram3 box12431_3_gram4
private theorem box12431_3_gram2_checked : box12431_3_gram2.checkToFrom row12431Orientation.signs (fun _ => false) box12431_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12431_3_gram2_run box12431_3_gram2_left_eq box12431_3_gram2_right_eq box12431_3_gram3_checked box12431_3_gram4_checked

def box12431_3_gram0 : Tree 12 := .split 8 0x2130b1a7a5b461a4a564875363723270 5 10 (113092620262337) box12431_3_gram1 box12431_3_gram2
private theorem box12431_3_gram0_checked : box12431_3_gram0.checkToFrom row12431Orientation.signs (fun _ => false) box12431_3_start = true :=
  Tree.checkToFrom_split_eq box12431_3_gram0_run box12431_3_gram0_left_eq box12431_3_gram0_right_eq box12431_3_gram1_checked box12431_3_gram2_checked

def box12431_3 : CoherenceTree 12 := .box box12431_3_gram0

theorem box12431_3_checked : box12431_3.withAngles row12431Pattern row12431Orientation.signs row12431Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12431Pattern) (s := row12431Orientation.signs) (cuts := row12431Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12431_3_gram0)
    box12431_3_start_eq box12431_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
