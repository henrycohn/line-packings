module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05.Bounds

/-! # Gram checks for row 30498 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram3_right.bind (run row30498Orientation.signs 27 0xa27676a2a27676a2a27676a2a120a27676a2a082a27676a2215065a7a27676a250a2a08270a6a27676a2a082876242a7a27676a2a062))).map Grid.toRows)
private def box30498_5_gram41_run0 : Option (Grid 12) := box30498_5_gram41_run0Rows.map Grid.ofRows
private theorem box30498_5_gram41_run0_eq : (box30498_5_gram3_right.bind (run row30498Orientation.signs 27 0xa27676a2a27676a2a27676a2a120a27676a2a082a27676a2215065a7a27676a250a2a08270a6a27676a2a082876242a7a27676a2a062)) = box30498_5_gram41_run0 := by decide +kernel

private theorem box30498_5_gram41_run : box30498_5_gram3_right.bind (run row30498Orientation.signs 27 0xa27676a2a27676a2a27676a2a120a27676a2a082a27676a2215065a7a27676a250a2a08270a6a27676a2a082876242a7a27676a2a062) = box30498_5_gram41_run0 :=
  box30498_5_gram41_run0_eq

private def box30498_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram41_run0 0 0 5 10 (59833064686868) false).map Grid.toRows)
private def box30498_5_gram41_left : Option (Grid 12) := box30498_5_gram41_leftRows.map Grid.ofRows
private theorem box30498_5_gram41_left_eq : splitChild? row30498Orientation.signs box30498_5_gram41_run0 0 0 5 10 (59833064686868) false = box30498_5_gram41_left := by decide +kernel

private def box30498_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram41_run0 0 0 5 10 (59833064686868) true).map Grid.toRows)
private def box30498_5_gram41_right : Option (Grid 12) := box30498_5_gram41_rightRows.map Grid.ofRows
private theorem box30498_5_gram41_right_eq : splitChild? row30498Orientation.signs box30498_5_gram41_run0 0 0 5 10 (59833064686868) true = box30498_5_gram41_right := by decide +kernel

private def box30498_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram41_left.bind (run row30498Orientation.signs 32 0x927697b596b5b76596a492a495749274a95465a264a254a264524251a54195b7549774a542a5a9759275a1545471b761712095b7b7a6b765ba62b7627562a15261522150b26565a270a250a2a08265a0))).map Grid.toRows)
private def box30498_5_gram42_run0 : Option (Grid 12) := box30498_5_gram42_run0Rows.map Grid.ofRows
private theorem box30498_5_gram42_run0_eq : (box30498_5_gram41_left.bind (run row30498Orientation.signs 32 0x927697b596b5b76596a492a495749274a95465a264a254a264524251a54195b7549774a542a5a9759275a1545471b761712095b7b7a6b765ba62b7627562a15261522150b26565a270a250a2a08265a0)) = box30498_5_gram42_run0 := by decide +kernel

private def box30498_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram42_run0.bind (run row30498Orientation.signs 8 0x927697b596b5b76596a492a495749274))).map Grid.toRows)
private def box30498_5_gram42_run32 : Option (Grid 12) := box30498_5_gram42_run32Rows.map Grid.ofRows
private theorem box30498_5_gram42_run32_eq : (box30498_5_gram42_run0.bind (run row30498Orientation.signs 8 0x927697b596b5b76596a492a495749274)) = box30498_5_gram42_run32 := by decide +kernel

private theorem box30498_5_gram42_run : box30498_5_gram41_left.bind (run row30498Orientation.signs 40 0x927697b596b5b76596a492a495749274a95465a264a254a264524251a54195b7549774a542a5a9759275a1545471b761712095b7b7a6b765ba62b7627562a15261522150b26565a270a250a2a08265a0) = box30498_5_gram42_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0x927697b596b5b76596a492a495749274a95465a264a254a264524251a54195b7549774a542a5a9759275a1545471b761712095b7b7a6b765ba62b7627562a15261522150b26565a270a250a2a08265a0 box30498_5_gram42_run0_eq (box30498_5_gram42_run32_eq)

def box30498_5_gram42 : Tree 12 := .close 40 0x927697b596b5b76596a492a495749274a95465a264a254a264524251a54195b7549774a542a5a9759275a1545471b761712095b7b7a6b765ba62b7627562a15261522150b26565a270a250a2a08265a0
private theorem box30498_5_gram42_checked : box30498_5_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram42_run (by decide +kernel)

private def box30498_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram41_right.bind (run row30498Orientation.signs 14 0xa152712095b7b765807387a2b76275622150b26565a270a250a2a082))).map Grid.toRows)
private def box30498_5_gram43_run0 : Option (Grid 12) := box30498_5_gram43_run0Rows.map Grid.ofRows
private theorem box30498_5_gram43_run0_eq : (box30498_5_gram41_right.bind (run row30498Orientation.signs 14 0xa152712095b7b765807387a2b76275622150b26565a270a250a2a082)) = box30498_5_gram43_run0 := by decide +kernel

private theorem box30498_5_gram43_run : box30498_5_gram41_right.bind (run row30498Orientation.signs 14 0xa152712095b7b765807387a2b76275622150b26565a270a250a2a082) = box30498_5_gram43_run0 :=
  box30498_5_gram43_run0_eq

private def box30498_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram43_run0 0 0 5 10 (80257819911459) false).map Grid.toRows)
private def box30498_5_gram43_left : Option (Grid 12) := box30498_5_gram43_leftRows.map Grid.ofRows
private theorem box30498_5_gram43_left_eq : splitChild? row30498Orientation.signs box30498_5_gram43_run0 0 0 5 10 (80257819911459) false = box30498_5_gram43_left := by decide +kernel

private def box30498_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram43_run0 0 0 5 10 (80257819911459) true).map Grid.toRows)
private def box30498_5_gram43_right : Option (Grid 12) := box30498_5_gram43_rightRows.map Grid.ofRows
private theorem box30498_5_gram43_right_eq : splitChild? row30498Orientation.signs box30498_5_gram43_run0 0 0 5 10 (80257819911459) true = box30498_5_gram43_right := by decide +kernel

private def box30498_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram43_left.bind (run row30498Orientation.signs 16 0x71a57195917591a4a154a1525471215095b754b7b497a975b76565a250a254a1))).map Grid.toRows)
private def box30498_5_gram44_run0 : Option (Grid 12) := box30498_5_gram44_run0Rows.map Grid.ofRows
private theorem box30498_5_gram44_run0_eq : (box30498_5_gram43_left.bind (run row30498Orientation.signs 16 0x71a57195917591a4a154a1525471215095b754b7b497a975b76565a250a254a1)) = box30498_5_gram44_run0 := by decide +kernel

private theorem box30498_5_gram44_run : box30498_5_gram43_left.bind (run row30498Orientation.signs 16 0x71a57195917591a4a154a1525471215095b754b7b497a975b76565a250a254a1) = box30498_5_gram44_run0 :=
  box30498_5_gram44_run0_eq

def box30498_5_gram44 : Tree 12 := .close 16 0x71a57195917591a4a154a1525471215095b754b7b497a975b76565a250a254a1
private theorem box30498_5_gram44_checked : box30498_5_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram44_run (by decide +kernel)

private def box30498_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram43_right.bind (run row30498Orientation.signs 32 0xa0424251405154a02150541042ba40ba50a8b4975497b765a0b4807387a2b0a270a250a2a082ba627562b052b471405195b754b7b49782a540a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_5_gram45_run0 : Option (Grid 12) := box30498_5_gram45_run0Rows.map Grid.ofRows
private theorem box30498_5_gram45_run0_eq : (box30498_5_gram43_right.bind (run row30498Orientation.signs 32 0xa0424251405154a02150541042ba40ba50a8b4975497b765a0b4807387a2b0a270a250a2a082ba627562b052b471405195b754b7b49782a540a5b765b26575a265a250a2)) = box30498_5_gram45_run0 := by decide +kernel

private def box30498_5_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram45_run0.bind (run row30498Orientation.signs 2 0xa0424251))).map Grid.toRows)
private def box30498_5_gram45_run32 : Option (Grid 12) := box30498_5_gram45_run32Rows.map Grid.ofRows
private theorem box30498_5_gram45_run32_eq : (box30498_5_gram45_run0.bind (run row30498Orientation.signs 2 0xa0424251)) = box30498_5_gram45_run32 := by decide +kernel

private theorem box30498_5_gram45_run : box30498_5_gram43_right.bind (run row30498Orientation.signs 34 0xa0424251405154a02150541042ba40ba50a8b4975497b765a0b4807387a2b0a270a250a2a082ba627562b052b471405195b754b7b49782a540a5b765b26575a265a250a2) = box30498_5_gram45_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0xa0424251405154a02150541042ba40ba50a8b4975497b765a0b4807387a2b0a270a250a2a082ba627562b052b471405195b754b7b49782a540a5b765b26575a265a250a2 box30498_5_gram45_run0_eq (box30498_5_gram45_run32_eq)

def box30498_5_gram45 : Tree 12 := .close 34 0xa0424251405154a02150541042ba40ba50a8b4975497b765a0b4807387a2b0a270a250a2a082ba627562b052b471405195b754b7b49782a540a5b765b26575a265a250a2
private theorem box30498_5_gram45_checked : box30498_5_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram45_run (by decide +kernel)

def box30498_5_gram43 : Tree 12 := .split 14 0xa152712095b7b765807387a2b76275622150b26565a270a250a2a082 5 10 (80257819911459) box30498_5_gram44 box30498_5_gram45
private theorem box30498_5_gram43_checked : box30498_5_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram43_run box30498_5_gram43_left_eq box30498_5_gram43_right_eq box30498_5_gram44_checked box30498_5_gram45_checked

def box30498_5_gram41 : Tree 12 := .split 27 0xa27676a2a27676a2a27676a2a120a27676a2a082a27676a2215065a7a27676a250a2a08270a6a27676a2a082876242a7a27676a2a062 5 10 (59833064686868) box30498_5_gram42 box30498_5_gram43
theorem box30498_5_gram41_checked : box30498_5_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram41_run box30498_5_gram41_left_eq box30498_5_gram41_right_eq box30498_5_gram42_checked box30498_5_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
