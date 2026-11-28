module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

/-! # Gram checks for row 19941 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_0_gram61_run0 : Option (Grid 12) := box19941_0_gram61_run0Rows.map Grid.ofRows
private theorem box19941_0_gram61_run0_eq : (box19941_0_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_0_gram61_run0 := by decide +kernel

private theorem box19941_0_gram61_run : box19941_0_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_0_gram61_run0 :=
  box19941_0_gram61_run0_eq

private def box19941_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram61_run0 0 0 4 11 (61200558828427) false).map Grid.toRows)
private def box19941_0_gram61_left : Option (Grid 12) := box19941_0_gram61_leftRows.map Grid.ofRows
private theorem box19941_0_gram61_left_eq : splitChild? row19941Orientation.signs box19941_0_gram61_run0 0 0 4 11 (61200558828427) false = box19941_0_gram61_left := by decide +kernel

private def box19941_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram61_run0 0 0 4 11 (61200558828427) true).map Grid.toRows)
private def box19941_0_gram61_right : Option (Grid 12) := box19941_0_gram61_rightRows.map Grid.ofRows
private theorem box19941_0_gram61_right_eq : splitChild? row19941Orientation.signs box19941_0_gram61_run0 0 0 4 11 (61200558828427) true = box19941_0_gram61_right := by decide +kernel

private def box19941_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram61_left.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_0_gram62_run0 : Option (Grid 12) := box19941_0_gram62_run0Rows.map Grid.ofRows
private theorem box19941_0_gram62_run0_eq : (box19941_0_gram61_left.bind (run row19941Orientation.signs 1 0xb341)) = box19941_0_gram62_run0 := by decide +kernel

private theorem box19941_0_gram62_run : box19941_0_gram61_left.bind (run row19941Orientation.signs 1 0xb341) = box19941_0_gram62_run0 :=
  box19941_0_gram62_run0_eq

private def box19941_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram62_run0 0 0 3 11 (-140957424208315) false).map Grid.toRows)
private def box19941_0_gram62_left : Option (Grid 12) := box19941_0_gram62_leftRows.map Grid.ofRows
private theorem box19941_0_gram62_left_eq : splitChild? row19941Orientation.signs box19941_0_gram62_run0 0 0 3 11 (-140957424208315) false = box19941_0_gram62_left := by decide +kernel

private def box19941_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram62_run0 0 0 3 11 (-140957424208315) true).map Grid.toRows)
private def box19941_0_gram62_right : Option (Grid 12) := box19941_0_gram62_rightRows.map Grid.ofRows
private theorem box19941_0_gram62_right_eq : splitChild? row19941Orientation.signs box19941_0_gram62_run0 0 0 3 11 (-140957424208315) true = box19941_0_gram62_right := by decide +kernel

private def box19941_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram62_left.bind (run row19941Orientation.signs 20 0xb1837183817387b381b3b07343b1b341b731b031b183817387b381b3b341b1838173708187b381b3))).map Grid.toRows)
private def box19941_0_gram63_run0 : Option (Grid 12) := box19941_0_gram63_run0Rows.map Grid.ofRows
private theorem box19941_0_gram63_run0_eq : (box19941_0_gram62_left.bind (run row19941Orientation.signs 20 0xb1837183817387b381b3b07343b1b341b731b031b183817387b381b3b341b1838173708187b381b3)) = box19941_0_gram63_run0 := by decide +kernel

private theorem box19941_0_gram63_run : box19941_0_gram62_left.bind (run row19941Orientation.signs 20 0xb1837183817387b381b3b07343b1b341b731b031b183817387b381b3b341b1838173708187b381b3) = box19941_0_gram63_run0 :=
  box19941_0_gram63_run0_eq

private def box19941_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram63_run0 0 0 4 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram63_left : Option (Grid 12) := box19941_0_gram63_leftRows.map Grid.ofRows
private theorem box19941_0_gram63_left_eq : splitChild? row19941Orientation.signs box19941_0_gram63_run0 0 0 4 11 (37405218451168) false = box19941_0_gram63_left := by decide +kernel

private def box19941_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram63_run0 0 0 4 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram63_right : Option (Grid 12) := box19941_0_gram63_rightRows.map Grid.ofRows
private theorem box19941_0_gram63_right_eq : splitChild? row19941Orientation.signs box19941_0_gram63_run0 0 0 4 11 (37405218451168) true = box19941_0_gram63_right := by decide +kernel

private def box19941_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram63_left.bind (run row19941Orientation.signs 32 0x9341913093b89062b93192319031b94093b890629231b94093b890629231b94093b8918490626052923184b0b94050b4918481739062605292319031403184b093b850b4918487b381b3b07354b143b1b341b731b03184b0))).map Grid.toRows)
private def box19941_0_gram64_run0 : Option (Grid 12) := box19941_0_gram64_run0Rows.map Grid.ofRows
private theorem box19941_0_gram64_run0_eq : (box19941_0_gram63_left.bind (run row19941Orientation.signs 32 0x9341913093b89062b93192319031b94093b890629231b94093b890629231b94093b8918490626052923184b0b94050b4918481739062605292319031403184b093b850b4918487b381b3b07354b143b1b341b731b03184b0)) = box19941_0_gram64_run0 := by decide +kernel

private def box19941_0_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram64_run0.bind (run row19941Orientation.signs 12 0x9341913093b89062b93192319031b94093b890629231b940))).map Grid.toRows)
private def box19941_0_gram64_run32 : Option (Grid 12) := box19941_0_gram64_run32Rows.map Grid.ofRows
private theorem box19941_0_gram64_run32_eq : (box19941_0_gram64_run0.bind (run row19941Orientation.signs 12 0x9341913093b89062b93192319031b94093b890629231b940)) = box19941_0_gram64_run32 := by decide +kernel

private theorem box19941_0_gram64_run : box19941_0_gram63_left.bind (run row19941Orientation.signs 44 0x9341913093b89062b93192319031b94093b890629231b94093b890629231b94093b8918490626052923184b0b94050b4918481739062605292319031403184b093b850b4918487b381b3b07354b143b1b341b731b03184b0) = box19941_0_gram64_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x9341913093b89062b93192319031b94093b890629231b94093b890629231b94093b8918490626052923184b0b94050b4918481739062605292319031403184b093b850b4918487b381b3b07354b143b1b341b731b03184b0 box19941_0_gram64_run0_eq (box19941_0_gram64_run32_eq)

def box19941_0_gram64 : Tree 12 := .close 44 0x9341913093b89062b93192319031b94093b890629231b94093b890629231b94093b8918490626052923184b0b94050b4918481739062605292319031403184b093b850b4918487b381b3b07354b143b1b341b731b03184b0
private theorem box19941_0_gram64_checked : box19941_0_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram63_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram64_run (by decide +kernel)

private def box19941_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram63_right.bind (run row19941Orientation.signs 32 0xb680b6406498b6a786a78694a67487b3b073605274b150b18471b341b731b0318031403184b064b043b0b6a7a8b387b381b3b18371838173b073a653605243b1b3418031403143b074baa3b7a5b450b487b381b3b07354b1b671b341403143b0))).map Grid.toRows)
private def box19941_0_gram65_run0 : Option (Grid 12) := box19941_0_gram65_run0Rows.map Grid.ofRows
private theorem box19941_0_gram65_run0_eq : (box19941_0_gram63_right.bind (run row19941Orientation.signs 32 0xb680b6406498b6a786a78694a67487b3b073605274b150b18471b341b731b0318031403184b064b043b0b6a7a8b387b381b3b18371838173b073a653605243b1b3418031403143b074baa3b7a5b450b487b381b3b07354b1b671b341403143b0)) = box19941_0_gram65_run0 := by decide +kernel

private def box19941_0_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram65_run0.bind (run row19941Orientation.signs 16 0xb680b6406498b6a786a78694a67487b3b073605274b150b18471b341b731b031))).map Grid.toRows)
private def box19941_0_gram65_run32 : Option (Grid 12) := box19941_0_gram65_run32Rows.map Grid.ofRows
private theorem box19941_0_gram65_run32_eq : (box19941_0_gram65_run0.bind (run row19941Orientation.signs 16 0xb680b6406498b6a786a78694a67487b3b073605274b150b18471b341b731b031)) = box19941_0_gram65_run32 := by decide +kernel

private theorem box19941_0_gram65_run : box19941_0_gram63_right.bind (run row19941Orientation.signs 48 0xb680b6406498b6a786a78694a67487b3b073605274b150b18471b341b731b0318031403184b064b043b0b6a7a8b387b381b3b18371838173b073a653605243b1b3418031403143b074baa3b7a5b450b487b381b3b07354b1b671b341403143b0) = box19941_0_gram65_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0xb680b6406498b6a786a78694a67487b3b073605274b150b18471b341b731b0318031403184b064b043b0b6a7a8b387b381b3b18371838173b073a653605243b1b3418031403143b074baa3b7a5b450b487b381b3b07354b1b671b341403143b0 box19941_0_gram65_run0_eq (box19941_0_gram65_run32_eq)

def box19941_0_gram65 : Tree 12 := .close 48 0xb680b6406498b6a786a78694a67487b3b073605274b150b18471b341b731b0318031403184b064b043b0b6a7a8b387b381b3b18371838173b073a653605243b1b3418031403143b074baa3b7a5b450b487b381b3b07354b1b671b341403143b0
private theorem box19941_0_gram65_checked : box19941_0_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram65_run (by decide +kernel)

def box19941_0_gram63 : Tree 12 := .split 20 0xb1837183817387b381b3b07343b1b341b731b031b183817387b381b3b341b1838173708187b381b3 4 11 (37405218451168) box19941_0_gram64 box19941_0_gram65
private theorem box19941_0_gram63_checked : box19941_0_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram62_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram63_run box19941_0_gram63_left_eq box19941_0_gram63_right_eq box19941_0_gram64_checked box19941_0_gram65_checked

private theorem box19941_0_gram66_run : box19941_0_gram62_right.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram62_right :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram62_right

private def box19941_0_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram62_right 0 0 1 11 (84995899205686) false).map Grid.toRows)
private def box19941_0_gram66_left : Option (Grid 12) := box19941_0_gram66_leftRows.map Grid.ofRows
private theorem box19941_0_gram66_left_eq : splitChild? row19941Orientation.signs box19941_0_gram62_right 0 0 1 11 (84995899205686) false = box19941_0_gram66_left := by decide +kernel

private def box19941_0_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram62_right 0 0 1 11 (84995899205686) true).map Grid.toRows)
private def box19941_0_gram66_right : Option (Grid 12) := box19941_0_gram66_rightRows.map Grid.ofRows
private theorem box19941_0_gram66_right_eq : splitChild? row19941Orientation.signs box19941_0_gram62_right 0 0 1 11 (84995899205686) true = box19941_0_gram66_right := by decide +kernel

private def box19941_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram66_left.bind (run row19941Orientation.signs 3 0xb251b051b731))).map Grid.toRows)
private def box19941_0_gram67_run0 : Option (Grid 12) := box19941_0_gram67_run0Rows.map Grid.ofRows
private theorem box19941_0_gram67_run0_eq : (box19941_0_gram66_left.bind (run row19941Orientation.signs 3 0xb251b051b731)) = box19941_0_gram67_run0 := by decide +kernel

private theorem box19941_0_gram67_run : box19941_0_gram66_left.bind (run row19941Orientation.signs 3 0xb251b051b731) = box19941_0_gram67_run0 :=
  box19941_0_gram67_run0_eq

private def box19941_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram67_run0 0 0 4 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram67_left : Option (Grid 12) := box19941_0_gram67_leftRows.map Grid.ofRows
private theorem box19941_0_gram67_left_eq : splitChild? row19941Orientation.signs box19941_0_gram67_run0 0 0 4 11 (37405218451168) false = box19941_0_gram67_left := by decide +kernel

private def box19941_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram67_run0 0 0 4 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram67_right : Option (Grid 12) := box19941_0_gram67_rightRows.map Grid.ofRows
private theorem box19941_0_gram67_right_eq : splitChild? row19941Orientation.signs box19941_0_gram67_run0 0 0 4 11 (37405218451168) true = box19941_0_gram67_right := by decide +kernel

private def box19941_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram67_left.bind (run row19941Orientation.signs 6 0xa3414351a2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_0_gram68_run0 : Option (Grid 12) := box19941_0_gram68_run0Rows.map Grid.ofRows
private theorem box19941_0_gram68_run0_eq : (box19941_0_gram67_left.bind (run row19941Orientation.signs 6 0xa3414351a2b5a5b4a1b454b1)) = box19941_0_gram68_run0 := by decide +kernel

private theorem box19941_0_gram68_run : box19941_0_gram67_left.bind (run row19941Orientation.signs 6 0xa3414351a2b5a5b4a1b454b1) = box19941_0_gram68_run0 :=
  box19941_0_gram68_run0_eq

private def box19941_0_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram68_run0 0 0 3 11 (-124874331895630) false).map Grid.toRows)
private def box19941_0_gram68_left : Option (Grid 12) := box19941_0_gram68_leftRows.map Grid.ofRows
private theorem box19941_0_gram68_left_eq : splitChild? row19941Orientation.signs box19941_0_gram68_run0 0 0 3 11 (-124874331895630) false = box19941_0_gram68_left := by decide +kernel

private def box19941_0_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram68_run0 0 0 3 11 (-124874331895630) true).map Grid.toRows)
private def box19941_0_gram68_right : Option (Grid 12) := box19941_0_gram68_rightRows.map Grid.ofRows
private theorem box19941_0_gram68_right_eq : splitChild? row19941Orientation.signs box19941_0_gram68_run0 0 0 3 11 (-124874331895630) true = box19941_0_gram68_right := by decide +kernel

private def box19941_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram68_left.bind (run row19941Orientation.signs 30 0xb6a7a671612060b4b671b6a7a67164b0612060b4b67164b06120b6a7a65365326320605250b184b0b07370b171838173b073708193b887b381b3b731))).map Grid.toRows)
private def box19941_0_gram69_run0 : Option (Grid 12) := box19941_0_gram69_run0Rows.map Grid.ofRows
private theorem box19941_0_gram69_run0_eq : (box19941_0_gram68_left.bind (run row19941Orientation.signs 30 0xb6a7a671612060b4b671b6a7a67164b0612060b4b67164b06120b6a7a65365326320605250b184b0b07370b171838173b073708193b887b381b3b731)) = box19941_0_gram69_run0 := by decide +kernel

private theorem box19941_0_gram69_run : box19941_0_gram68_left.bind (run row19941Orientation.signs 30 0xb6a7a671612060b4b671b6a7a67164b0612060b4b67164b06120b6a7a65365326320605250b184b0b07370b171838173b073708193b887b381b3b731) = box19941_0_gram69_run0 :=
  box19941_0_gram69_run0_eq

private def box19941_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram69_run0 0 0 1 11 (73098229017056) false).map Grid.toRows)
private def box19941_0_gram69_left : Option (Grid 12) := box19941_0_gram69_leftRows.map Grid.ofRows
private theorem box19941_0_gram69_left_eq : splitChild? row19941Orientation.signs box19941_0_gram69_run0 0 0 1 11 (73098229017056) false = box19941_0_gram69_left := by decide +kernel

private def box19941_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram69_run0 0 0 1 11 (73098229017056) true).map Grid.toRows)
private def box19941_0_gram69_right : Option (Grid 12) := box19941_0_gram69_rightRows.map Grid.ofRows
private theorem box19941_0_gram69_right_eq : splitChild? row19941Orientation.signs box19941_0_gram69_run0 0 0 1 11 (73098229017056) true = box19941_0_gram69_right := by decide +kernel

private def box19941_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram69_left.bind (run row19941Orientation.signs 18 0x30b8809490629231903160b49184b67184b0b68061b48694605250b140b1b671b051b731))).map Grid.toRows)
private def box19941_0_gram70_run0 : Option (Grid 12) := box19941_0_gram70_run0Rows.map Grid.ofRows
private theorem box19941_0_gram70_run0_eq : (box19941_0_gram69_left.bind (run row19941Orientation.signs 18 0x30b8809490629231903160b49184b67184b0b68061b48694605250b140b1b671b051b731)) = box19941_0_gram70_run0 := by decide +kernel

private theorem box19941_0_gram70_run : box19941_0_gram69_left.bind (run row19941Orientation.signs 18 0x30b8809490629231903160b49184b67184b0b68061b48694605250b140b1b671b051b731) = box19941_0_gram70_run0 :=
  box19941_0_gram70_run0_eq

def box19941_0_gram70 : Tree 12 := .close 18 0x30b8809490629231903160b49184b67184b0b68061b48694605250b140b1b671b051b731
private theorem box19941_0_gram70_checked : box19941_0_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram69_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram70_run (by decide +kernel)

private def box19941_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram69_right.bind (run row19941Orientation.signs 22 0x30b8809490626052653250b140b19231903184b0632060b49184b65481b3b073605250b140b1b671b051b731))).map Grid.toRows)
private def box19941_0_gram71_run0 : Option (Grid 12) := box19941_0_gram71_run0Rows.map Grid.ofRows
private theorem box19941_0_gram71_run0_eq : (box19941_0_gram69_right.bind (run row19941Orientation.signs 22 0x30b8809490626052653250b140b19231903184b0632060b49184b65481b3b073605250b140b1b671b051b731)) = box19941_0_gram71_run0 := by decide +kernel

private theorem box19941_0_gram71_run : box19941_0_gram69_right.bind (run row19941Orientation.signs 22 0x30b8809490626052653250b140b19231903184b0632060b49184b65481b3b073605250b140b1b671b051b731) = box19941_0_gram71_run0 :=
  box19941_0_gram71_run0_eq

def box19941_0_gram71 : Tree 12 := .close 22 0x30b8809490626052653250b140b19231903184b0632060b49184b65481b3b073605250b140b1b671b051b731
private theorem box19941_0_gram71_checked : box19941_0_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram69_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram71_run (by decide +kernel)

def box19941_0_gram69 : Tree 12 := .split 30 0xb6a7a671612060b4b671b6a7a67164b0612060b4b67164b06120b6a7a65365326320605250b184b0b07370b171838173b073708193b887b381b3b731 1 11 (73098229017056) box19941_0_gram70 box19941_0_gram71
private theorem box19941_0_gram69_checked : box19941_0_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram68_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram69_run box19941_0_gram69_left_eq box19941_0_gram69_right_eq box19941_0_gram70_checked box19941_0_gram71_checked

private def box19941_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram68_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_0_gram72_run0 : Option (Grid 12) := box19941_0_gram72_run0Rows.map Grid.ofRows
private theorem box19941_0_gram72_run0_eq : (box19941_0_gram68_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_0_gram72_run0 := by decide +kernel

private theorem box19941_0_gram72_run : box19941_0_gram68_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_0_gram72_run0 :=
  box19941_0_gram72_run0_eq

private def box19941_0_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram72_run0 0 0 1 11 (73098229017056) false).map Grid.toRows)
private def box19941_0_gram72_left : Option (Grid 12) := box19941_0_gram72_leftRows.map Grid.ofRows
private theorem box19941_0_gram72_left_eq : splitChild? row19941Orientation.signs box19941_0_gram72_run0 0 0 1 11 (73098229017056) false = box19941_0_gram72_left := by decide +kernel

private def box19941_0_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram72_run0 0 0 1 11 (73098229017056) true).map Grid.toRows)
private def box19941_0_gram72_right : Option (Grid 12) := box19941_0_gram72_rightRows.map Grid.ofRows
private theorem box19941_0_gram72_right_eq : splitChild? row19941Orientation.signs box19941_0_gram72_run0 0 0 1 11 (73098229017056) true = box19941_0_gram72_right := by decide +kernel

private def box19941_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram72_left.bind (run row19941Orientation.signs 3 0x10b3b051b031))).map Grid.toRows)
private def box19941_0_gram73_run0 : Option (Grid 12) := box19941_0_gram73_run0Rows.map Grid.ofRows
private theorem box19941_0_gram73_run0_eq : (box19941_0_gram72_left.bind (run row19941Orientation.signs 3 0x10b3b051b031)) = box19941_0_gram73_run0 := by decide +kernel

private theorem box19941_0_gram73_run : box19941_0_gram72_left.bind (run row19941Orientation.signs 3 0x10b3b051b031) = box19941_0_gram73_run0 :=
  box19941_0_gram73_run0_eq

def box19941_0_gram73 : Tree 12 := .close 3 0x10b3b051b031
private theorem box19941_0_gram73_checked : box19941_0_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram72_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram73_run (by decide +kernel)

private def box19941_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram72_right.bind (run row19941Orientation.signs 32 0xa362a632a34163b0a2b3b073b25353626052b632653250b1b671b251b0515031b730632061203210b6a721b5b754b073a6537453b253a253536260526532603270b150b143517051a34143b021306320321075ba21b5a5b4b073b25354b1b251b051b731))).map Grid.toRows)
private def box19941_0_gram74_run0 : Option (Grid 12) := box19941_0_gram74_run0Rows.map Grid.ofRows
private theorem box19941_0_gram74_run0_eq : (box19941_0_gram72_right.bind (run row19941Orientation.signs 32 0xa362a632a34163b0a2b3b073b25353626052b632653250b1b671b251b0515031b730632061203210b6a721b5b754b073a6537453b253a253536260526532603270b150b143517051a34143b021306320321075ba21b5a5b4b073b25354b1b251b051b731)) = box19941_0_gram74_run0 := by decide +kernel

private def box19941_0_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram74_run0.bind (run row19941Orientation.signs 18 0xa362a632a34163b0a2b3b073b25353626052b632653250b1b671b251b0515031b7306320))).map Grid.toRows)
private def box19941_0_gram74_run32 : Option (Grid 12) := box19941_0_gram74_run32Rows.map Grid.ofRows
private theorem box19941_0_gram74_run32_eq : (box19941_0_gram74_run0.bind (run row19941Orientation.signs 18 0xa362a632a34163b0a2b3b073b25353626052b632653250b1b671b251b0515031b7306320)) = box19941_0_gram74_run32 := by decide +kernel

private theorem box19941_0_gram74_run : box19941_0_gram72_right.bind (run row19941Orientation.signs 50 0xa362a632a34163b0a2b3b073b25353626052b632653250b1b671b251b0515031b730632061203210b6a721b5b754b073a6537453b253a253536260526532603270b150b143517051a34143b021306320321075ba21b5a5b4b073b25354b1b251b051b731) = box19941_0_gram74_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0xa362a632a34163b0a2b3b073b25353626052b632653250b1b671b251b0515031b730632061203210b6a721b5b754b073a6537453b253a253536260526532603270b150b143517051a34143b021306320321075ba21b5a5b4b073b25354b1b251b051b731 box19941_0_gram74_run0_eq (box19941_0_gram74_run32_eq)

def box19941_0_gram74 : Tree 12 := .close 50 0xa362a632a34163b0a2b3b073b25353626052b632653250b1b671b251b0515031b730632061203210b6a721b5b754b073a6537453b253a253536260526532603270b150b143517051a34143b021306320321075ba21b5a5b4b073b25354b1b251b051b731
private theorem box19941_0_gram74_checked : box19941_0_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram72_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram74_run (by decide +kernel)

def box19941_0_gram72 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (73098229017056) box19941_0_gram73 box19941_0_gram74
private theorem box19941_0_gram72_checked : box19941_0_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram68_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram72_run box19941_0_gram72_left_eq box19941_0_gram72_right_eq box19941_0_gram73_checked box19941_0_gram74_checked

def box19941_0_gram68 : Tree 12 := .split 6 0xa3414351a2b5a5b4a1b454b1 3 11 (-124874331895630) box19941_0_gram69 box19941_0_gram72
private theorem box19941_0_gram68_checked : box19941_0_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram67_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram68_run box19941_0_gram68_left_eq box19941_0_gram68_right_eq box19941_0_gram69_checked box19941_0_gram72_checked

private def box19941_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram67_right.bind (run row19941Orientation.signs 32 0xb6a761b460b4b6546532a6b164b1b680b6a7637561b460b48694a65361526052653264b150b1b67184b0b6a7637575b461b4b754b073a6536152653264b140b1b67174bab6a76375b754b073a65361526532637575b4653274ba637575b4b7546532632074ba75b4b754605250b174ba71ba75b4b7548173b07374ba75b4b75487b374bab754a341703175ba74ba71bab7544351705175ba74baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_0_gram75_run0 : Option (Grid 12) := box19941_0_gram75_run0Rows.map Grid.ofRows
private theorem box19941_0_gram75_run0_eq : (box19941_0_gram67_right.bind (run row19941Orientation.signs 32 0xb6a761b460b4b6546532a6b164b1b680b6a7637561b460b48694a65361526052653264b150b1b67184b0b6a7637575b461b4b754b073a6536152653264b140b1b67174bab6a76375b754b073a65361526532637575b4653274ba637575b4b7546532632074ba75b4b754605250b174ba71ba75b4b7548173b07374ba75b4b75487b374bab754a341703175ba74ba71bab7544351705175ba74baa5b4a1b474b154b1)) = box19941_0_gram75_run0 := by decide +kernel

private def box19941_0_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram75_run0.bind (run row19941Orientation.signs 32 0xb6a761b460b4b6546532a6b164b1b680b6a7637561b460b48694a65361526052653264b150b1b67184b0b6a7637575b461b4b754b073a6536152653264b140b1b67174bab6a76375b754b073a65361526532637575b4653274ba637575b4b7546532))).map Grid.toRows)
private def box19941_0_gram75_run32 : Option (Grid 12) := box19941_0_gram75_run32Rows.map Grid.ofRows
private theorem box19941_0_gram75_run32_eq : (box19941_0_gram75_run0.bind (run row19941Orientation.signs 32 0xb6a761b460b4b6546532a6b164b1b680b6a7637561b460b48694a65361526052653264b150b1b67184b0b6a7637575b461b4b754b073a6536152653264b140b1b67174bab6a76375b754b073a65361526532637575b4653274ba637575b4b7546532)) = box19941_0_gram75_run32 := by decide +kernel

private def box19941_0_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram75_run32.bind (run row19941Orientation.signs 17 0xb6a761b460b4b6546532a6b164b1b680b6a7637561b460b48694a653615260526532))).map Grid.toRows)
private def box19941_0_gram75_run64 : Option (Grid 12) := box19941_0_gram75_run64Rows.map Grid.ofRows
private theorem box19941_0_gram75_run64_eq : (box19941_0_gram75_run32.bind (run row19941Orientation.signs 17 0xb6a761b460b4b6546532a6b164b1b680b6a7637561b460b48694a653615260526532)) = box19941_0_gram75_run64 := by decide +kernel

private theorem box19941_0_gram75_run : box19941_0_gram67_right.bind (run row19941Orientation.signs 81 0xb6a761b460b4b6546532a6b164b1b680b6a7637561b460b48694a65361526052653264b150b1b67184b0b6a7637575b461b4b754b073a6536152653264b140b1b67174bab6a76375b754b073a65361526532637575b4653274ba637575b4b7546532632074ba75b4b754605250b174ba71ba75b4b7548173b07374ba75b4b75487b374bab754a341703175ba74ba71bab7544351705175ba74baa5b4a1b474b154b1) = box19941_0_gram75_run64 :=
  run_from_eq row19941Orientation.signs 32 49 0xb6a761b460b4b6546532a6b164b1b680b6a7637561b460b48694a65361526052653264b150b1b67184b0b6a7637575b461b4b754b073a6536152653264b140b1b67174bab6a76375b754b073a65361526532637575b4653274ba637575b4b7546532632074ba75b4b754605250b174ba71ba75b4b7548173b07374ba75b4b75487b374bab754a341703175ba74ba71bab7544351705175ba74baa5b4a1b474b154b1 box19941_0_gram75_run0_eq (run_from_eq row19941Orientation.signs 32 17 0xb6a761b460b4b6546532a6b164b1b680b6a7637561b460b48694a65361526052653264b150b1b67184b0b6a7637575b461b4b754b073a6536152653264b140b1b67174bab6a76375b754b073a65361526532637575b4653274ba637575b4b7546532 box19941_0_gram75_run32_eq (box19941_0_gram75_run64_eq))

private def box19941_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram75_run64 0 0 3 11 (-124874331895630) false).map Grid.toRows)
private def box19941_0_gram75_left : Option (Grid 12) := box19941_0_gram75_leftRows.map Grid.ofRows
private theorem box19941_0_gram75_left_eq : splitChild? row19941Orientation.signs box19941_0_gram75_run64 0 0 3 11 (-124874331895630) false = box19941_0_gram75_left := by decide +kernel

private def box19941_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram75_run64 0 0 3 11 (-124874331895630) true).map Grid.toRows)
private def box19941_0_gram75_right : Option (Grid 12) := box19941_0_gram75_rightRows.map Grid.ofRows
private theorem box19941_0_gram75_right_eq : splitChild? row19941Orientation.signs box19941_0_gram75_run64 0 0 3 11 (-124874331895630) true = box19941_0_gram75_right := by decide +kernel

private def box19941_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram75_left.bind (run row19941Orientation.signs 20 0x809480b39062605250b140b192717261b051903184b093b891849764b05481b3b0737253506264b1))).map Grid.toRows)
private def box19941_0_gram76_run0 : Option (Grid 12) := box19941_0_gram76_run0Rows.map Grid.ofRows
private theorem box19941_0_gram76_run0_eq : (box19941_0_gram75_left.bind (run row19941Orientation.signs 20 0x809480b39062605250b140b192717261b051903184b093b891849764b05481b3b0737253506264b1)) = box19941_0_gram76_run0 := by decide +kernel

private theorem box19941_0_gram76_run : box19941_0_gram75_left.bind (run row19941Orientation.signs 20 0x809480b39062605250b140b192717261b051903184b093b891849764b05481b3b0737253506264b1) = box19941_0_gram76_run0 :=
  box19941_0_gram76_run0_eq

def box19941_0_gram76 : Tree 12 := .close 20 0x809480b39062605250b140b192717261b051903184b093b891849764b05481b3b0737253506264b1
private theorem box19941_0_gram76_checked : box19941_0_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram75_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram76_run (by decide +kernel)

private def box19941_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram75_right.bind (run row19941Orientation.signs 26 0x6052653265b150b15061b651603163b061b0b610531061bab6a760b4b754b054a6b3b073b653756250626152653240b1726163b0))).map Grid.toRows)
private def box19941_0_gram77_run0 : Option (Grid 12) := box19941_0_gram77_run0Rows.map Grid.ofRows
private theorem box19941_0_gram77_run0_eq : (box19941_0_gram75_right.bind (run row19941Orientation.signs 26 0x6052653265b150b15061b651603163b061b0b610531061bab6a760b4b754b054a6b3b073b653756250626152653240b1726163b0)) = box19941_0_gram77_run0 := by decide +kernel

private theorem box19941_0_gram77_run : box19941_0_gram75_right.bind (run row19941Orientation.signs 26 0x6052653265b150b15061b651603163b061b0b610531061bab6a760b4b754b054a6b3b073b653756250626152653240b1726163b0) = box19941_0_gram77_run0 :=
  box19941_0_gram77_run0_eq

def box19941_0_gram77 : Tree 12 := .close 26 0x6052653265b150b15061b651603163b061b0b610531061bab6a760b4b754b054a6b3b073b653756250626152653240b1726163b0
private theorem box19941_0_gram77_checked : box19941_0_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram75_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram77_run (by decide +kernel)

def box19941_0_gram75 : Tree 12 := .split 81 0xb6a761b460b4b6546532a6b164b1b680b6a7637561b460b48694a65361526052653264b150b1b67184b0b6a7637575b461b4b754b073a6536152653264b140b1b67174bab6a76375b754b073a65361526532637575b4653274ba637575b4b7546532632074ba75b4b754605250b174ba71ba75b4b7548173b07374ba75b4b75487b374bab754a341703175ba74ba71bab7544351705175ba74baa5b4a1b474b154b1 3 11 (-124874331895630) box19941_0_gram76 box19941_0_gram77
private theorem box19941_0_gram75_checked : box19941_0_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram67_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram75_run box19941_0_gram75_left_eq box19941_0_gram75_right_eq box19941_0_gram76_checked box19941_0_gram77_checked

def box19941_0_gram67 : Tree 12 := .split 3 0xb251b051b731 4 11 (37405218451168) box19941_0_gram68 box19941_0_gram75
private theorem box19941_0_gram67_checked : box19941_0_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram66_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram67_run box19941_0_gram67_left_eq box19941_0_gram67_right_eq box19941_0_gram68_checked box19941_0_gram75_checked

private def box19941_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram66_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708187b381b3b051b731))).map Grid.toRows)
private def box19941_0_gram78_run0 : Option (Grid 12) := box19941_0_gram78_run0Rows.map Grid.ofRows
private theorem box19941_0_gram78_run0_eq : (box19941_0_gram66_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708187b381b3b051b731)) = box19941_0_gram78_run0 := by decide +kernel

private theorem box19941_0_gram78_run : box19941_0_gram66_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708187b381b3b051b731) = box19941_0_gram78_run0 :=
  box19941_0_gram78_run0_eq

private def box19941_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram78_run0 0 0 4 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram78_left : Option (Grid 12) := box19941_0_gram78_leftRows.map Grid.ofRows
private theorem box19941_0_gram78_left_eq : splitChild? row19941Orientation.signs box19941_0_gram78_run0 0 0 4 11 (37405218451168) false = box19941_0_gram78_left := by decide +kernel

private def box19941_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram78_run0 0 0 4 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram78_right : Option (Grid 12) := box19941_0_gram78_rightRows.map Grid.ofRows
private theorem box19941_0_gram78_right_eq : splitChild? row19941Orientation.signs box19941_0_gram78_run0 0 0 4 11 (37405218451168) true = box19941_0_gram78_right := by decide +kernel

private def box19941_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram78_left.bind (run row19941Orientation.signs 32 0xb421429642b521b5b26592659564b2a3a263a6536532954164b063b0b6a7637575b49184b654b054a6537453506284b081b0652060b4b054506260b4b654653264b0b6806320b6a775b486946052a632b67184b064b06320612060b450b4b07374536052b6a775b470b450b4b073a6537453a2536532b671a3416320612075b470b4745360524351a251a5b475b4a1b450b4745354b143b1))).map Grid.toRows)
private def box19941_0_gram79_run0 : Option (Grid 12) := box19941_0_gram79_run0Rows.map Grid.ofRows
private theorem box19941_0_gram79_run0_eq : (box19941_0_gram78_left.bind (run row19941Orientation.signs 32 0xb421429642b521b5b26592659564b2a3a263a6536532954164b063b0b6a7637575b49184b654b054a6537453506284b081b0652060b4b054506260b4b654653264b0b6806320b6a775b486946052a632b67184b064b06320612060b450b4b07374536052b6a775b470b450b4b073a6537453a2536532b671a3416320612075b470b4745360524351a251a5b475b4a1b450b4745354b143b1)) = box19941_0_gram79_run0 := by decide +kernel

private def box19941_0_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram79_run0.bind (run row19941Orientation.signs 32 0xb421429642b521b5b26592659564b2a3a263a6536532954164b063b0b6a7637575b49184b654b054a6537453506284b081b0652060b4b054506260b4b654653264b0b6806320b6a775b486946052a632b67184b064b06320))).map Grid.toRows)
private def box19941_0_gram79_run32 : Option (Grid 12) := box19941_0_gram79_run32Rows.map Grid.ofRows
private theorem box19941_0_gram79_run32_eq : (box19941_0_gram79_run0.bind (run row19941Orientation.signs 32 0xb421429642b521b5b26592659564b2a3a263a6536532954164b063b0b6a7637575b49184b654b054a6537453506284b081b0652060b4b054506260b4b654653264b0b6806320b6a775b486946052a632b67184b064b06320)) = box19941_0_gram79_run32 := by decide +kernel

private def box19941_0_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram79_run32.bind (run row19941Orientation.signs 12 0xb421429642b521b5b26592659564b2a3a263a65365329541))).map Grid.toRows)
private def box19941_0_gram79_run64 : Option (Grid 12) := box19941_0_gram79_run64Rows.map Grid.ofRows
private theorem box19941_0_gram79_run64_eq : (box19941_0_gram79_run32.bind (run row19941Orientation.signs 12 0xb421429642b521b5b26592659564b2a3a263a65365329541)) = box19941_0_gram79_run64 := by decide +kernel

private theorem box19941_0_gram79_run : box19941_0_gram78_left.bind (run row19941Orientation.signs 76 0xb421429642b521b5b26592659564b2a3a263a6536532954164b063b0b6a7637575b49184b654b054a6537453506284b081b0652060b4b054506260b4b654653264b0b6806320b6a775b486946052a632b67184b064b06320612060b450b4b07374536052b6a775b470b450b4b073a6537453a2536532b671a3416320612075b470b4745360524351a251a5b475b4a1b450b4745354b143b1) = box19941_0_gram79_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0xb421429642b521b5b26592659564b2a3a263a6536532954164b063b0b6a7637575b49184b654b054a6537453506284b081b0652060b4b054506260b4b654653264b0b6806320b6a775b486946052a632b67184b064b06320612060b450b4b07374536052b6a775b470b450b4b073a6537453a2536532b671a3416320612075b470b4745360524351a251a5b475b4a1b450b4745354b143b1 box19941_0_gram79_run0_eq (run_from_eq row19941Orientation.signs 32 12 0xb421429642b521b5b26592659564b2a3a263a6536532954164b063b0b6a7637575b49184b654b054a6537453506284b081b0652060b4b054506260b4b654653264b0b6806320b6a775b486946052a632b67184b064b06320 box19941_0_gram79_run32_eq (box19941_0_gram79_run64_eq))

def box19941_0_gram79 : Tree 12 := .close 76 0xb421429642b521b5b26592659564b2a3a263a6536532954164b063b0b6a7637575b49184b654b054a6537453506284b081b0652060b4b054506260b4b654653264b0b6806320b6a775b486946052a632b67184b064b06320612060b450b4b07374536052b6a775b470b450b4b073a6537453a2536532b671a3416320612075b470b4745360524351a251a5b475b4a1b450b4745354b143b1
private theorem box19941_0_gram79_checked : box19941_0_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram78_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram79_run (by decide +kernel)

private def box19941_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram78_right.bind (run row19941Orientation.signs 32 0x605265b150b161ba61b560b4b654653264b1b65161b5637575b461b4653264b074bab6a76375b754b073a6536532a341637575b470b4435174baa5b4a1b454b1))).map Grid.toRows)
private def box19941_0_gram80_run0 : Option (Grid 12) := box19941_0_gram80_run0Rows.map Grid.ofRows
private theorem box19941_0_gram80_run0_eq : (box19941_0_gram78_right.bind (run row19941Orientation.signs 32 0x605265b150b161ba61b560b4b654653264b1b65161b5637575b461b4653264b074bab6a76375b754b073a6536532a341637575b470b4435174baa5b4a1b454b1)) = box19941_0_gram80_run0 := by decide +kernel

private theorem box19941_0_gram80_run : box19941_0_gram78_right.bind (run row19941Orientation.signs 32 0x605265b150b161ba61b560b4b654653264b1b65161b5637575b461b4653264b074bab6a76375b754b073a6536532a341637575b470b4435174baa5b4a1b454b1) = box19941_0_gram80_run0 :=
  box19941_0_gram80_run0_eq

def box19941_0_gram80 : Tree 12 := .close 32 0x605265b150b161ba61b560b4b654653264b1b65161b5637575b461b4653264b074bab6a76375b754b073a6536532a341637575b470b4435174baa5b4a1b454b1
private theorem box19941_0_gram80_checked : box19941_0_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram78_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram80_run (by decide +kernel)

def box19941_0_gram78 : Tree 12 := .split 10 0x65326320605250b1b073708187b381b3b051b731 4 11 (37405218451168) box19941_0_gram79 box19941_0_gram80
private theorem box19941_0_gram78_checked : box19941_0_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram66_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram78_run box19941_0_gram78_left_eq box19941_0_gram78_right_eq box19941_0_gram79_checked box19941_0_gram80_checked

def box19941_0_gram66 : Tree 12 := .split 0 0x0 1 11 (84995899205686) box19941_0_gram67 box19941_0_gram78
private theorem box19941_0_gram66_checked : box19941_0_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram62_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram66_run box19941_0_gram66_left_eq box19941_0_gram66_right_eq box19941_0_gram67_checked box19941_0_gram78_checked

def box19941_0_gram62 : Tree 12 := .split 1 0xb341 3 11 (-140957424208315) box19941_0_gram63 box19941_0_gram66
private theorem box19941_0_gram62_checked : box19941_0_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram61_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram62_run box19941_0_gram62_left_eq box19941_0_gram62_right_eq box19941_0_gram63_checked box19941_0_gram66_checked

private def box19941_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram61_right.bind (run row19941Orientation.signs 27 0x5362635265a76375a5b475b4a67464b1b471547174bab6a775b4a67454b1b471b74174bab471b74174bab74174bab74174bab74174ba))).map Grid.toRows)
private def box19941_0_gram81_run0 : Option (Grid 12) := box19941_0_gram81_run0Rows.map Grid.ofRows
private theorem box19941_0_gram81_run0_eq : (box19941_0_gram61_right.bind (run row19941Orientation.signs 27 0x5362635265a76375a5b475b4a67464b1b471547174bab6a775b4a67454b1b471b74174bab471b74174bab74174bab74174bab74174ba)) = box19941_0_gram81_run0 := by decide +kernel

private theorem box19941_0_gram81_run : box19941_0_gram61_right.bind (run row19941Orientation.signs 27 0x5362635265a76375a5b475b4a67464b1b471547174bab6a775b4a67454b1b471b74174bab471b74174bab74174bab74174bab74174ba) = box19941_0_gram81_run0 :=
  box19941_0_gram81_run0_eq

def box19941_0_gram81 : Tree 12 := .close 27 0x5362635265a76375a5b475b4a67464b1b471547174bab6a775b4a67454b1b471b74174bab471b74174bab74174bab74174bab74174ba
private theorem box19941_0_gram81_checked : box19941_0_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram61_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram81_run (by decide +kernel)

def box19941_0_gram61 : Tree 12 := .split 1 0xb731 4 11 (61200558828427) box19941_0_gram62 box19941_0_gram81
theorem box19941_0_gram61_checked : box19941_0_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram61_run box19941_0_gram61_left_eq box19941_0_gram61_right_eq box19941_0_gram62_checked box19941_0_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
