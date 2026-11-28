module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29286 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29286_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29286Pattern row29286Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box29286_1_start : Option (Grid 12) := box29286_1_startRows.map Grid.ofRows
private theorem box29286_1_start_eq : (some (angleStart row29286Pattern row29286Cuts (206743370393976, 207482242207841))) = box29286_1_start := by decide +kernel

private def box29286_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_1_start.bind (run row29286Orientation.signs 15 0xb3a9a586ba939740b3a94097ba93b3a9b3a87194b0945083a4907190a470))).map Grid.toRows)
private def box29286_1_gram0_run0 : Option (Grid 12) := box29286_1_gram0_run0Rows.map Grid.ofRows
private theorem box29286_1_gram0_run0_eq : (box29286_1_start.bind (run row29286Orientation.signs 15 0xb3a9a586ba939740b3a94097ba93b3a9b3a87194b0945083a4907190a470)) = box29286_1_gram0_run0 := by decide +kernel

private theorem box29286_1_gram0_run : box29286_1_start.bind (run row29286Orientation.signs 15 0xb3a9a586ba939740b3a94097ba93b3a9b3a87194b0945083a4907190a470) = box29286_1_gram0_run0 :=
  box29286_1_gram0_run0_eq

private def box29286_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_1_gram0_run0 0 0 1 11 (102436837341666) false).map Grid.toRows)
private def box29286_1_gram0_left : Option (Grid 12) := box29286_1_gram0_leftRows.map Grid.ofRows
private theorem box29286_1_gram0_left_eq : splitChild? row29286Orientation.signs box29286_1_gram0_run0 0 0 1 11 (102436837341666) false = box29286_1_gram0_left := by decide +kernel

private def box29286_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_1_gram0_run0 0 0 1 11 (102436837341666) true).map Grid.toRows)
private def box29286_1_gram0_right : Option (Grid 12) := box29286_1_gram0_rightRows.map Grid.ofRows
private theorem box29286_1_gram0_right_eq : splitChild? row29286Orientation.signs box29286_1_gram0_run0 0 0 1 11 (102436837341666) true = box29286_1_gram0_right := by decide +kernel

private def box29286_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_1_gram0_left.bind (run row29286Orientation.signs 4 0xb3a9ba93b790b0a8))).map Grid.toRows)
private def box29286_1_gram1_run0 : Option (Grid 12) := box29286_1_gram1_run0Rows.map Grid.ofRows
private theorem box29286_1_gram1_run0_eq : (box29286_1_gram0_left.bind (run row29286Orientation.signs 4 0xb3a9ba93b790b0a8)) = box29286_1_gram1_run0 := by decide +kernel

private theorem box29286_1_gram1_run : box29286_1_gram0_left.bind (run row29286Orientation.signs 4 0xb3a9ba93b790b0a8) = box29286_1_gram1_run0 :=
  box29286_1_gram1_run0_eq

private def box29286_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_1_gram1_run0 0 0 3 11 (-91164793815105) false).map Grid.toRows)
private def box29286_1_gram1_left : Option (Grid 12) := box29286_1_gram1_leftRows.map Grid.ofRows
private theorem box29286_1_gram1_left_eq : splitChild? row29286Orientation.signs box29286_1_gram1_run0 0 0 3 11 (-91164793815105) false = box29286_1_gram1_left := by decide +kernel

private def box29286_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_1_gram1_run0 0 0 3 11 (-91164793815105) true).map Grid.toRows)
private def box29286_1_gram1_right : Option (Grid 12) := box29286_1_gram1_rightRows.map Grid.ofRows
private theorem box29286_1_gram1_right_eq : splitChild? row29286Orientation.signs box29286_1_gram1_run0 0 0 3 11 (-91164793815105) true = box29286_1_gram1_right := by decide +kernel

private def box29286_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_1_gram1_left.bind (run row29286Orientation.signs 10 0xb0a7a0b4b0a4b0a3ba93b740b3a9b0a8b0a3ba93))).map Grid.toRows)
private def box29286_1_gram2_run0 : Option (Grid 12) := box29286_1_gram2_run0Rows.map Grid.ofRows
private theorem box29286_1_gram2_run0_eq : (box29286_1_gram1_left.bind (run row29286Orientation.signs 10 0xb0a7a0b4b0a4b0a3ba93b740b3a9b0a8b0a3ba93)) = box29286_1_gram2_run0 := by decide +kernel

private theorem box29286_1_gram2_run : box29286_1_gram1_left.bind (run row29286Orientation.signs 10 0xb0a7a0b4b0a4b0a3ba93b740b3a9b0a8b0a3ba93) = box29286_1_gram2_run0 :=
  box29286_1_gram2_run0_eq

def box29286_1_gram2 : Tree 12 := .close 10 0xb0a7a0b4b0a4b0a3ba93b740b3a9b0a8b0a3ba93
private theorem box29286_1_gram2_checked : box29286_1_gram2.checkToFrom row29286Orientation.signs (fun _ => false) box29286_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box29286_1_gram2_run (by decide +kernel)

private def box29286_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_1_gram1_right.bind (run row29286Orientation.signs 13 0xb041b031b0974097b1a3908398b1b091b051b741a1b5b1a3ba83))).map Grid.toRows)
private def box29286_1_gram3_run0 : Option (Grid 12) := box29286_1_gram3_run0Rows.map Grid.ofRows
private theorem box29286_1_gram3_run0_eq : (box29286_1_gram1_right.bind (run row29286Orientation.signs 13 0xb041b031b0974097b1a3908398b1b091b051b741a1b5b1a3ba83)) = box29286_1_gram3_run0 := by decide +kernel

private theorem box29286_1_gram3_run : box29286_1_gram1_right.bind (run row29286Orientation.signs 13 0xb041b031b0974097b1a3908398b1b091b051b741a1b5b1a3ba83) = box29286_1_gram3_run0 :=
  box29286_1_gram3_run0_eq

def box29286_1_gram3 : Tree 12 := .close 13 0xb041b031b0974097b1a3908398b1b091b051b741a1b5b1a3ba83
private theorem box29286_1_gram3_checked : box29286_1_gram3.checkToFrom row29286Orientation.signs (fun _ => false) box29286_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box29286_1_gram3_run (by decide +kernel)

def box29286_1_gram1 : Tree 12 := .split 4 0xb3a9ba93b790b0a8 3 11 (-91164793815105) box29286_1_gram2 box29286_1_gram3
private theorem box29286_1_gram1_checked : box29286_1_gram1.checkToFrom row29286Orientation.signs (fun _ => false) box29286_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box29286_1_gram1_run box29286_1_gram1_left_eq box29286_1_gram1_right_eq box29286_1_gram2_checked box29286_1_gram3_checked

private def box29286_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_1_gram0_right.bind (run row29286Orientation.signs 20 0x21303210719491a3719094702130a1b591a3ba937091328121303210b3a9a1b5b1a3ba93b3a9ba93))).map Grid.toRows)
private def box29286_1_gram4_run0 : Option (Grid 12) := box29286_1_gram4_run0Rows.map Grid.ofRows
private theorem box29286_1_gram4_run0_eq : (box29286_1_gram0_right.bind (run row29286Orientation.signs 20 0x21303210719491a3719094702130a1b591a3ba937091328121303210b3a9a1b5b1a3ba93b3a9ba93)) = box29286_1_gram4_run0 := by decide +kernel

private theorem box29286_1_gram4_run : box29286_1_gram0_right.bind (run row29286Orientation.signs 20 0x21303210719491a3719094702130a1b591a3ba937091328121303210b3a9a1b5b1a3ba93b3a9ba93) = box29286_1_gram4_run0 :=
  box29286_1_gram4_run0_eq

private def box29286_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_1_gram4_run0 0 0 3 11 (-91164793815105) false).map Grid.toRows)
private def box29286_1_gram4_left : Option (Grid 12) := box29286_1_gram4_leftRows.map Grid.ofRows
private theorem box29286_1_gram4_left_eq : splitChild? row29286Orientation.signs box29286_1_gram4_run0 0 0 3 11 (-91164793815105) false = box29286_1_gram4_left := by decide +kernel

private def box29286_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_1_gram4_run0 0 0 3 11 (-91164793815105) true).map Grid.toRows)
private def box29286_1_gram4_right : Option (Grid 12) := box29286_1_gram4_rightRows.map Grid.ofRows
private theorem box29286_1_gram4_right_eq : splitChild? row29286Orientation.signs box29286_1_gram4_run0 0 0 3 11 (-91164793815105) true = box29286_1_gram4_right := by decide +kernel

private def box29286_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_1_gram4_left.bind (run row29286Orientation.signs 9 0xb097b0a4b0a3ba93b083b741b3a9b1a3ba93))).map Grid.toRows)
private def box29286_1_gram5_run0 : Option (Grid 12) := box29286_1_gram5_run0Rows.map Grid.ofRows
private theorem box29286_1_gram5_run0_eq : (box29286_1_gram4_left.bind (run row29286Orientation.signs 9 0xb097b0a4b0a3ba93b083b741b3a9b1a3ba93)) = box29286_1_gram5_run0 := by decide +kernel

private theorem box29286_1_gram5_run : box29286_1_gram4_left.bind (run row29286Orientation.signs 9 0xb097b0a4b0a3ba93b083b741b3a9b1a3ba93) = box29286_1_gram5_run0 :=
  box29286_1_gram5_run0_eq

def box29286_1_gram5 : Tree 12 := .close 9 0xb097b0a4b0a3ba93b083b741b3a9b1a3ba93
private theorem box29286_1_gram5_checked : box29286_1_gram5.checkToFrom row29286Orientation.signs (fun _ => false) box29286_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box29286_1_gram5_run (by decide +kernel)

private def box29286_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_1_gram4_right.bind (run row29286Orientation.signs 32 0x732121307310321073a92197719491a370919281328194709740213032102197a1b5719498b391a3ba934091928132817190219073bab3a8a586a1b591a3a89373a19281b74192b8a586a1b5a8b398b3b1a3ba83))).map Grid.toRows)
private def box29286_1_gram6_run0 : Option (Grid 12) := box29286_1_gram6_run0Rows.map Grid.ofRows
private theorem box29286_1_gram6_run0_eq : (box29286_1_gram4_right.bind (run row29286Orientation.signs 32 0x732121307310321073a92197719491a370919281328194709740213032102197a1b5719498b391a3ba934091928132817190219073bab3a8a586a1b591a3a89373a19281b74192b8a586a1b5a8b398b3b1a3ba83)) = box29286_1_gram6_run0 := by decide +kernel

private def box29286_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_1_gram6_run0.bind (run row29286Orientation.signs 10 0x732121307310321073a92197719491a370919281))).map Grid.toRows)
private def box29286_1_gram6_run32 : Option (Grid 12) := box29286_1_gram6_run32Rows.map Grid.ofRows
private theorem box29286_1_gram6_run32_eq : (box29286_1_gram6_run0.bind (run row29286Orientation.signs 10 0x732121307310321073a92197719491a370919281)) = box29286_1_gram6_run32 := by decide +kernel

private theorem box29286_1_gram6_run : box29286_1_gram4_right.bind (run row29286Orientation.signs 42 0x732121307310321073a92197719491a370919281328194709740213032102197a1b5719498b391a3ba934091928132817190219073bab3a8a586a1b591a3a89373a19281b74192b8a586a1b5a8b398b3b1a3ba83) = box29286_1_gram6_run32 :=
  run_from_eq row29286Orientation.signs 32 10 0x732121307310321073a92197719491a370919281328194709740213032102197a1b5719498b391a3ba934091928132817190219073bab3a8a586a1b591a3a89373a19281b74192b8a586a1b5a8b398b3b1a3ba83 box29286_1_gram6_run0_eq (box29286_1_gram6_run32_eq)

def box29286_1_gram6 : Tree 12 := .close 42 0x732121307310321073a92197719491a370919281328194709740213032102197a1b5719498b391a3ba934091928132817190219073bab3a8a586a1b591a3a89373a19281b74192b8a586a1b5a8b398b3b1a3ba83
private theorem box29286_1_gram6_checked : box29286_1_gram6.checkToFrom row29286Orientation.signs (fun _ => false) box29286_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box29286_1_gram6_run (by decide +kernel)

def box29286_1_gram4 : Tree 12 := .split 20 0x21303210719491a3719094702130a1b591a3ba937091328121303210b3a9a1b5b1a3ba93b3a9ba93 3 11 (-91164793815105) box29286_1_gram5 box29286_1_gram6
private theorem box29286_1_gram4_checked : box29286_1_gram4.checkToFrom row29286Orientation.signs (fun _ => false) box29286_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box29286_1_gram4_run box29286_1_gram4_left_eq box29286_1_gram4_right_eq box29286_1_gram5_checked box29286_1_gram6_checked

def box29286_1_gram0 : Tree 12 := .split 15 0xb3a9a586ba939740b3a94097ba93b3a9b3a87194b0945083a4907190a470 1 11 (102436837341666) box29286_1_gram1 box29286_1_gram4
private theorem box29286_1_gram0_checked : box29286_1_gram0.checkToFrom row29286Orientation.signs (fun _ => false) box29286_1_start = true :=
  Tree.checkToFrom_split_eq box29286_1_gram0_run box29286_1_gram0_left_eq box29286_1_gram0_right_eq box29286_1_gram1_checked box29286_1_gram4_checked

def box29286_1 : CoherenceTree 12 := .box box29286_1_gram0

theorem box29286_1_checked : box29286_1.withAngles row29286Pattern row29286Orientation.signs row29286Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29286Pattern) (s := row29286Orientation.signs) (cuts := row29286Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box29286_1_gram0)
    box29286_1_start_eq box29286_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
