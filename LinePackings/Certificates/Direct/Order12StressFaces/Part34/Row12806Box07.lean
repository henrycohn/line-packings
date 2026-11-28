module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12806_7_start : Option (Grid 12) := box12806_7_startRows.map Grid.ofRows
private theorem box12806_7_start_eq : (some (angleStart row12806Pattern row12806Cuts (206373934487043, 206743370393976))) = box12806_7_start := by decide +kernel

private def box12806_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_start.bind (run row12806Orientation.signs 6 0x2130321021303210b1a42130))).map Grid.toRows)
private def box12806_7_gram0_run0 : Option (Grid 12) := box12806_7_gram0_run0Rows.map Grid.ofRows
private theorem box12806_7_gram0_run0_eq : (box12806_7_start.bind (run row12806Orientation.signs 6 0x2130321021303210b1a42130)) = box12806_7_gram0_run0 := by decide +kernel

private theorem box12806_7_gram0_run : box12806_7_start.bind (run row12806Orientation.signs 6 0x2130321021303210b1a42130) = box12806_7_gram0_run0 :=
  box12806_7_gram0_run0_eq

private def box12806_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram0_run0 0 0 3 11 (-113944985933378) false).map Grid.toRows)
private def box12806_7_gram0_left : Option (Grid 12) := box12806_7_gram0_leftRows.map Grid.ofRows
private theorem box12806_7_gram0_left_eq : splitChild? row12806Orientation.signs box12806_7_gram0_run0 0 0 3 11 (-113944985933378) false = box12806_7_gram0_left := by decide +kernel

private def box12806_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram0_run0 0 0 3 11 (-113944985933378) true).map Grid.toRows)
private def box12806_7_gram0_right : Option (Grid 12) := box12806_7_gram0_rightRows.map Grid.ofRows
private theorem box12806_7_gram0_right_eq : splitChild? row12806Orientation.signs box12806_7_gram0_run0 0 0 3 11 (-113944985933378) true = box12806_7_gram0_right := by decide +kernel

private theorem box12806_7_gram1_run : box12806_7_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_7_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_7_gram0_left

private def box12806_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram0_left 0 0 3 4 (113188284582429) false).map Grid.toRows)
private def box12806_7_gram1_left : Option (Grid 12) := box12806_7_gram1_leftRows.map Grid.ofRows
private theorem box12806_7_gram1_left_eq : splitChild? row12806Orientation.signs box12806_7_gram0_left 0 0 3 4 (113188284582429) false = box12806_7_gram1_left := by decide +kernel

private def box12806_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram0_left 0 0 3 4 (113188284582429) true).map Grid.toRows)
private def box12806_7_gram1_right : Option (Grid 12) := box12806_7_gram1_rightRows.map Grid.ofRows
private theorem box12806_7_gram1_right_eq : splitChild? row12806Orientation.signs box12806_7_gram0_left 0 0 3 4 (113188284582429) true = box12806_7_gram1_right := by decide +kernel

private theorem box12806_7_gram2_run : box12806_7_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_7_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_7_gram1_left

private def box12806_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram1_left 0 0 3 11 (-160344178163677) false).map Grid.toRows)
private def box12806_7_gram2_left : Option (Grid 12) := box12806_7_gram2_leftRows.map Grid.ofRows
private theorem box12806_7_gram2_left_eq : splitChild? row12806Orientation.signs box12806_7_gram1_left 0 0 3 11 (-160344178163677) false = box12806_7_gram2_left := by decide +kernel

private def box12806_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram1_left 0 0 3 11 (-160344178163677) true).map Grid.toRows)
private def box12806_7_gram2_right : Option (Grid 12) := box12806_7_gram2_rightRows.map Grid.ofRows
private theorem box12806_7_gram2_right_eq : splitChild? row12806Orientation.signs box12806_7_gram1_left 0 0 3 11 (-160344178163677) true = box12806_7_gram2_right := by decide +kernel

private theorem box12806_7_gram3_run : box12806_7_gram2_left.bind (run row12806Orientation.signs 0 0x0) = box12806_7_gram2_left :=
  run_from_zero row12806Orientation.signs 0 box12806_7_gram2_left

private def box12806_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram2_left 0 0 3 4 (67167443027604) false).map Grid.toRows)
private def box12806_7_gram3_left : Option (Grid 12) := box12806_7_gram3_leftRows.map Grid.ofRows
private theorem box12806_7_gram3_left_eq : splitChild? row12806Orientation.signs box12806_7_gram2_left 0 0 3 4 (67167443027604) false = box12806_7_gram3_left := by decide +kernel

private def box12806_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram2_left 0 0 3 4 (67167443027604) true).map Grid.toRows)
private def box12806_7_gram3_right : Option (Grid 12) := box12806_7_gram3_rightRows.map Grid.ofRows
private theorem box12806_7_gram3_right_eq : splitChild? row12806Orientation.signs box12806_7_gram2_left 0 0 3 4 (67167443027604) true = box12806_7_gram3_right := by decide +kernel

private def box12806_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram3_left.bind (run row12806Orientation.signs 3 0x814384b34031))).map Grid.toRows)
private def box12806_7_gram4_run0 : Option (Grid 12) := box12806_7_gram4_run0Rows.map Grid.ofRows
private theorem box12806_7_gram4_run0_eq : (box12806_7_gram3_left.bind (run row12806Orientation.signs 3 0x814384b34031)) = box12806_7_gram4_run0 := by decide +kernel

private theorem box12806_7_gram4_run : box12806_7_gram3_left.bind (run row12806Orientation.signs 3 0x814384b34031) = box12806_7_gram4_run0 :=
  box12806_7_gram4_run0_eq

private def box12806_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram4_run0 0 0 3 11 (-183543774278827) false).map Grid.toRows)
private def box12806_7_gram4_left : Option (Grid 12) := box12806_7_gram4_leftRows.map Grid.ofRows
private theorem box12806_7_gram4_left_eq : splitChild? row12806Orientation.signs box12806_7_gram4_run0 0 0 3 11 (-183543774278827) false = box12806_7_gram4_left := by decide +kernel

private def box12806_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram4_run0 0 0 3 11 (-183543774278827) true).map Grid.toRows)
private def box12806_7_gram4_right : Option (Grid 12) := box12806_7_gram4_rightRows.map Grid.ofRows
private theorem box12806_7_gram4_right_eq : splitChild? row12806Orientation.signs box12806_7_gram4_run0 0 0 3 11 (-183543774278827) true = box12806_7_gram4_right := by decide +kernel

private def box12806_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram4_left.bind (run row12806Orientation.signs 15 0xba71b741a1b471b4b174b183817374b1b7a174bab1a774b587b3b783b183))).map Grid.toRows)
private def box12806_7_gram5_run0 : Option (Grid 12) := box12806_7_gram5_run0Rows.map Grid.ofRows
private theorem box12806_7_gram5_run0_eq : (box12806_7_gram4_left.bind (run row12806Orientation.signs 15 0xba71b741a1b471b4b174b183817374b1b7a174bab1a774b587b3b783b183)) = box12806_7_gram5_run0 := by decide +kernel

private theorem box12806_7_gram5_run : box12806_7_gram4_left.bind (run row12806Orientation.signs 15 0xba71b741a1b471b4b174b183817374b1b7a174bab1a774b587b3b783b183) = box12806_7_gram5_run0 :=
  box12806_7_gram5_run0_eq

def box12806_7_gram5 : Tree 12 := .close 15 0xba71b741a1b471b4b174b183817374b1b7a174bab1a774b587b3b783b183
private theorem box12806_7_gram5_checked : box12806_7_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box12806_7_gram5_run (by decide +kernel)

private def box12806_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram4_right.bind (run row12806Orientation.signs 32 0x21b4b294b254429392534253b9439342b2414321b98021303210b087927642b597859385b254215442939052b2a172a13240213075ba85b75087927642b5b9859785938571b451b487b39083b173b073b7a1b2a172a13240213085b742b5938521b4a15471547083b243324075ba85b742b551b487b3b173b7a1b2a12130a1542154324051b4b173425374b1b7a1324042b553b4a154b18374ba53ba42baa3b781b751b487b3b173b7a1b2a151bab183814384b3b783))).map Grid.toRows)
private def box12806_7_gram6_run0 : Option (Grid 12) := box12806_7_gram6_run0Rows.map Grid.ofRows
private theorem box12806_7_gram6_run0_eq : (box12806_7_gram4_right.bind (run row12806Orientation.signs 32 0x21b4b294b254429392534253b9439342b2414321b98021303210b087927642b597859385b254215442939052b2a172a13240213075ba85b75087927642b5b9859785938571b451b487b39083b173b073b7a1b2a172a13240213085b742b5938521b4a15471547083b243324075ba85b742b551b487b3b173b7a1b2a12130a1542154324051b4b173425374b1b7a1324042b553b4a154b18374ba53ba42baa3b781b751b487b3b173b7a1b2a151bab183814384b3b783)) = box12806_7_gram6_run0 := by decide +kernel

private def box12806_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram6_run0.bind (run row12806Orientation.signs 32 0x21b4b294b254429392534253b9439342b2414321b98021303210b087927642b597859385b254215442939052b2a172a13240213075ba85b75087927642b5b9859785938571b451b487b39083b173b073b7a1b2a172a13240213085b742b5938521b4a15471547083b243324075ba85b742b551b487b3))).map Grid.toRows)
private def box12806_7_gram6_run32 : Option (Grid 12) := box12806_7_gram6_run32Rows.map Grid.ofRows
private theorem box12806_7_gram6_run32_eq : (box12806_7_gram6_run0.bind (run row12806Orientation.signs 32 0x21b4b294b254429392534253b9439342b2414321b98021303210b087927642b597859385b254215442939052b2a172a13240213075ba85b75087927642b5b9859785938571b451b487b39083b173b073b7a1b2a172a13240213085b742b5938521b4a15471547083b243324075ba85b742b551b487b3)) = box12806_7_gram6_run32 := by decide +kernel

private def box12806_7_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram6_run32.bind (run row12806Orientation.signs 27 0x21b4b294b254429392534253b9439342b2414321b98021303210b087927642b597859385b254215442939052b2a172a13240213075ba))).map Grid.toRows)
private def box12806_7_gram6_run64 : Option (Grid 12) := box12806_7_gram6_run64Rows.map Grid.ofRows
private theorem box12806_7_gram6_run64_eq : (box12806_7_gram6_run32.bind (run row12806Orientation.signs 27 0x21b4b294b254429392534253b9439342b2414321b98021303210b087927642b597859385b254215442939052b2a172a13240213075ba)) = box12806_7_gram6_run64 := by decide +kernel

private theorem box12806_7_gram6_run : box12806_7_gram4_right.bind (run row12806Orientation.signs 91 0x21b4b294b254429392534253b9439342b2414321b98021303210b087927642b597859385b254215442939052b2a172a13240213075ba85b75087927642b5b9859785938571b451b487b39083b173b073b7a1b2a172a13240213085b742b5938521b4a15471547083b243324075ba85b742b551b487b3b173b7a1b2a12130a1542154324051b4b173425374b1b7a1324042b553b4a154b18374ba53ba42baa3b781b751b487b3b173b7a1b2a151bab183814384b3b783) = box12806_7_gram6_run64 :=
  run_from_eq row12806Orientation.signs 32 59 0x21b4b294b254429392534253b9439342b2414321b98021303210b087927642b597859385b254215442939052b2a172a13240213075ba85b75087927642b5b9859785938571b451b487b39083b173b073b7a1b2a172a13240213085b742b5938521b4a15471547083b243324075ba85b742b551b487b3b173b7a1b2a12130a1542154324051b4b173425374b1b7a1324042b553b4a154b18374ba53ba42baa3b781b751b487b3b173b7a1b2a151bab183814384b3b783 box12806_7_gram6_run0_eq (run_from_eq row12806Orientation.signs 32 27 0x21b4b294b254429392534253b9439342b2414321b98021303210b087927642b597859385b254215442939052b2a172a13240213075ba85b75087927642b5b9859785938571b451b487b39083b173b073b7a1b2a172a13240213085b742b5938521b4a15471547083b243324075ba85b742b551b487b3 box12806_7_gram6_run32_eq (box12806_7_gram6_run64_eq))

def box12806_7_gram6 : Tree 12 := .close 91 0x21b4b294b254429392534253b9439342b2414321b98021303210b087927642b597859385b254215442939052b2a172a13240213075ba85b75087927642b5b9859785938571b451b487b39083b173b073b7a1b2a172a13240213085b742b5938521b4a15471547083b243324075ba85b742b551b487b3b173b7a1b2a12130a1542154324051b4b173425374b1b7a1324042b553b4a154b18374ba53ba42baa3b781b751b487b3b173b7a1b2a151bab183814384b3b783
private theorem box12806_7_gram6_checked : box12806_7_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box12806_7_gram6_run (by decide +kernel)

def box12806_7_gram4 : Tree 12 := .split 3 0x814384b34031 3 11 (-183543774278827) box12806_7_gram5 box12806_7_gram6
private theorem box12806_7_gram4_checked : box12806_7_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_7_gram4_run box12806_7_gram4_left_eq box12806_7_gram4_right_eq box12806_7_gram5_checked box12806_7_gram6_checked

private def box12806_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram3_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_7_gram7_run0 : Option (Grid 12) := box12806_7_gram7_run0Rows.map Grid.ofRows
private theorem box12806_7_gram7_run0_eq : (box12806_7_gram3_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_7_gram7_run0 := by decide +kernel

private theorem box12806_7_gram7_run : box12806_7_gram3_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_7_gram7_run0 :=
  box12806_7_gram7_run0_eq

def box12806_7_gram7 : Tree 12 := .close 2 0x43204031
private theorem box12806_7_gram7_checked : box12806_7_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_7_gram7_run (by decide +kernel)

def box12806_7_gram3 : Tree 12 := .split 0 0x0 3 4 (67167443027604) box12806_7_gram4 box12806_7_gram7
private theorem box12806_7_gram3_checked : box12806_7_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_7_gram3_run box12806_7_gram3_left_eq box12806_7_gram3_right_eq box12806_7_gram4_checked box12806_7_gram7_checked

private theorem box12806_7_gram8_run : box12806_7_gram2_right.bind (run row12806Orientation.signs 0 0x0) = box12806_7_gram2_right :=
  run_from_zero row12806Orientation.signs 0 box12806_7_gram2_right

private def box12806_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram2_right 0 0 3 4 (67167443027604) false).map Grid.toRows)
private def box12806_7_gram8_left : Option (Grid 12) := box12806_7_gram8_leftRows.map Grid.ofRows
private theorem box12806_7_gram8_left_eq : splitChild? row12806Orientation.signs box12806_7_gram2_right 0 0 3 4 (67167443027604) false = box12806_7_gram8_left := by decide +kernel

private def box12806_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram2_right 0 0 3 4 (67167443027604) true).map Grid.toRows)
private def box12806_7_gram8_right : Option (Grid 12) := box12806_7_gram8_rightRows.map Grid.ofRows
private theorem box12806_7_gram8_right_eq : splitChild? row12806Orientation.signs box12806_7_gram2_right 0 0 3 4 (67167443027604) true = box12806_7_gram8_right := by decide +kernel

private def box12806_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram8_left.bind (run row12806Orientation.signs 8 0x8543b7a1b183814353baa3b484b34031))).map Grid.toRows)
private def box12806_7_gram9_run0 : Option (Grid 12) := box12806_7_gram9_run0Rows.map Grid.ofRows
private theorem box12806_7_gram9_run0_eq : (box12806_7_gram8_left.bind (run row12806Orientation.signs 8 0x8543b7a1b183814353baa3b484b34031)) = box12806_7_gram9_run0 := by decide +kernel

private theorem box12806_7_gram9_run : box12806_7_gram8_left.bind (run row12806Orientation.signs 8 0x8543b7a1b183814353baa3b484b34031) = box12806_7_gram9_run0 :=
  box12806_7_gram9_run0_eq

private def box12806_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram9_run0 0 0 3 11 (-137144582048528) false).map Grid.toRows)
private def box12806_7_gram9_left : Option (Grid 12) := box12806_7_gram9_leftRows.map Grid.ofRows
private theorem box12806_7_gram9_left_eq : splitChild? row12806Orientation.signs box12806_7_gram9_run0 0 0 3 11 (-137144582048528) false = box12806_7_gram9_left := by decide +kernel

private def box12806_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram9_run0 0 0 3 11 (-137144582048528) true).map Grid.toRows)
private def box12806_7_gram9_right : Option (Grid 12) := box12806_7_gram9_rightRows.map Grid.ofRows
private theorem box12806_7_gram9_right_eq : splitChild? row12806Orientation.signs box12806_7_gram9_run0 0 0 3 11 (-137144582048528) true = box12806_7_gram9_right := by decide +kernel

private def box12806_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram9_left.bind (run row12806Orientation.signs 32 0xa372a34242b14321321021a772969753924343213240213093b842b553b4b943b24340b172a1432132402130321093b821b4b943b04240b143212130321093b8a2b542b521b4b943b243b04240b12130321042b5938521b44253b243b043b0422130321085b721b487b3b1834253b243b7a132402130321081b742b52154b1838173b7a1b2a142ba51b487b3b1838173b073b7a1b2a151ba53b487b3b783b183))).map Grid.toRows)
private def box12806_7_gram10_run0 : Option (Grid 12) := box12806_7_gram10_run0Rows.map Grid.ofRows
private theorem box12806_7_gram10_run0_eq : (box12806_7_gram9_left.bind (run row12806Orientation.signs 32 0xa372a34242b14321321021a772969753924343213240213093b842b553b4b943b24340b172a1432132402130321093b821b4b943b04240b143212130321093b8a2b542b521b4b943b243b04240b12130321042b5938521b44253b243b043b0422130321085b721b487b3b1834253b243b7a132402130321081b742b52154b1838173b7a1b2a142ba51b487b3b1838173b073b7a1b2a151ba53b487b3b783b183)) = box12806_7_gram10_run0 := by decide +kernel

private def box12806_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram10_run0.bind (run row12806Orientation.signs 32 0xa372a34242b14321321021a772969753924343213240213093b842b553b4b943b24340b172a1432132402130321093b821b4b943b04240b143212130321093b8a2b542b521b4b943b243b04240b12130321042b5938521b44253b243b043b042))).map Grid.toRows)
private def box12806_7_gram10_run32 : Option (Grid 12) := box12806_7_gram10_run32Rows.map Grid.ofRows
private theorem box12806_7_gram10_run32_eq : (box12806_7_gram10_run0.bind (run row12806Orientation.signs 32 0xa372a34242b14321321021a772969753924343213240213093b842b553b4b943b24340b172a1432132402130321093b821b4b943b04240b143212130321093b8a2b542b521b4b943b243b04240b12130321042b5938521b44253b243b043b042)) = box12806_7_gram10_run32 := by decide +kernel

private def box12806_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram10_run32.bind (run row12806Orientation.signs 16 0xa372a34242b14321321021a772969753924343213240213093b842b553b4b943))).map Grid.toRows)
private def box12806_7_gram10_run64 : Option (Grid 12) := box12806_7_gram10_run64Rows.map Grid.ofRows
private theorem box12806_7_gram10_run64_eq : (box12806_7_gram10_run32.bind (run row12806Orientation.signs 16 0xa372a34242b14321321021a772969753924343213240213093b842b553b4b943)) = box12806_7_gram10_run64 := by decide +kernel

private theorem box12806_7_gram10_run : box12806_7_gram9_left.bind (run row12806Orientation.signs 80 0xa372a34242b14321321021a772969753924343213240213093b842b553b4b943b24340b172a1432132402130321093b821b4b943b04240b143212130321093b8a2b542b521b4b943b243b04240b12130321042b5938521b44253b243b043b0422130321085b721b487b3b1834253b243b7a132402130321081b742b52154b1838173b7a1b2a142ba51b487b3b1838173b073b7a1b2a151ba53b487b3b783b183) = box12806_7_gram10_run64 :=
  run_from_eq row12806Orientation.signs 32 48 0xa372a34242b14321321021a772969753924343213240213093b842b553b4b943b24340b172a1432132402130321093b821b4b943b04240b143212130321093b8a2b542b521b4b943b243b04240b12130321042b5938521b44253b243b043b0422130321085b721b487b3b1834253b243b7a132402130321081b742b52154b1838173b7a1b2a142ba51b487b3b1838173b073b7a1b2a151ba53b487b3b783b183 box12806_7_gram10_run0_eq (run_from_eq row12806Orientation.signs 32 16 0xa372a34242b14321321021a772969753924343213240213093b842b553b4b943b24340b172a1432132402130321093b821b4b943b04240b143212130321093b8a2b542b521b4b943b243b04240b12130321042b5938521b44253b243b043b042 box12806_7_gram10_run32_eq (box12806_7_gram10_run64_eq))

def box12806_7_gram10 : Tree 12 := .close 80 0xa372a34242b14321321021a772969753924343213240213093b842b553b4b943b24340b172a1432132402130321093b821b4b943b04240b143212130321093b8a2b542b521b4b943b243b04240b12130321042b5938521b44253b243b043b0422130321085b721b487b3b1834253b243b7a132402130321081b742b52154b1838173b7a1b2a142ba51b487b3b1838173b073b7a1b2a151ba53b487b3b783b183
private theorem box12806_7_gram10_checked : box12806_7_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box12806_7_gram10_run (by decide +kernel)

private def box12806_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram9_right.bind (run row12806Orientation.signs 19 0x312032b421b4b1834253b243324042b58173b2a142ba87b3b1838143b7a1b2a153b484b3b183))).map Grid.toRows)
private def box12806_7_gram11_run0 : Option (Grid 12) := box12806_7_gram11_run0Rows.map Grid.ofRows
private theorem box12806_7_gram11_run0_eq : (box12806_7_gram9_right.bind (run row12806Orientation.signs 19 0x312032b421b4b1834253b243324042b58173b2a142ba87b3b1838143b7a1b2a153b484b3b183)) = box12806_7_gram11_run0 := by decide +kernel

private theorem box12806_7_gram11_run : box12806_7_gram9_right.bind (run row12806Orientation.signs 19 0x312032b421b4b1834253b243324042b58173b2a142ba87b3b1838143b7a1b2a153b484b3b183) = box12806_7_gram11_run0 :=
  box12806_7_gram11_run0_eq

def box12806_7_gram11 : Tree 12 := .close 19 0x312032b421b4b1834253b243324042b58173b2a142ba87b3b1838143b7a1b2a153b484b3b183
private theorem box12806_7_gram11_checked : box12806_7_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box12806_7_gram11_run (by decide +kernel)

def box12806_7_gram9 : Tree 12 := .split 8 0x8543b7a1b183814353baa3b484b34031 3 11 (-137144582048528) box12806_7_gram10 box12806_7_gram11
private theorem box12806_7_gram9_checked : box12806_7_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box12806_7_gram9_run box12806_7_gram9_left_eq box12806_7_gram9_right_eq box12806_7_gram10_checked box12806_7_gram11_checked

private def box12806_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram8_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_7_gram12_run0 : Option (Grid 12) := box12806_7_gram12_run0Rows.map Grid.ofRows
private theorem box12806_7_gram12_run0_eq : (box12806_7_gram8_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_7_gram12_run0 := by decide +kernel

private theorem box12806_7_gram12_run : box12806_7_gram8_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_7_gram12_run0 :=
  box12806_7_gram12_run0_eq

def box12806_7_gram12 : Tree 12 := .close 2 0x43204031
private theorem box12806_7_gram12_checked : box12806_7_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box12806_7_gram12_run (by decide +kernel)

def box12806_7_gram8 : Tree 12 := .split 0 0x0 3 4 (67167443027604) box12806_7_gram9 box12806_7_gram12
private theorem box12806_7_gram8_checked : box12806_7_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12806_7_gram8_run box12806_7_gram8_left_eq box12806_7_gram8_right_eq box12806_7_gram9_checked box12806_7_gram12_checked

def box12806_7_gram2 : Tree 12 := .split 0 0x0 3 11 (-160344178163677) box12806_7_gram3 box12806_7_gram8
private theorem box12806_7_gram2_checked : box12806_7_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_7_gram2_run box12806_7_gram2_left_eq box12806_7_gram2_right_eq box12806_7_gram3_checked box12806_7_gram8_checked

private def box12806_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram1_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_7_gram13_run0 : Option (Grid 12) := box12806_7_gram13_run0Rows.map Grid.ofRows
private theorem box12806_7_gram13_run0_eq : (box12806_7_gram1_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_7_gram13_run0 := by decide +kernel

private theorem box12806_7_gram13_run : box12806_7_gram1_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_7_gram13_run0 :=
  box12806_7_gram13_run0_eq

def box12806_7_gram13 : Tree 12 := .close 1 0x3041
private theorem box12806_7_gram13_checked : box12806_7_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box12806_7_gram13_run (by decide +kernel)

def box12806_7_gram1 : Tree 12 := .split 0 0x0 3 4 (113188284582429) box12806_7_gram2 box12806_7_gram13
private theorem box12806_7_gram1_checked : box12806_7_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_7_gram1_run box12806_7_gram1_left_eq box12806_7_gram1_right_eq box12806_7_gram2_checked box12806_7_gram13_checked

private def box12806_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram0_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_7_gram14_run0 : Option (Grid 12) := box12806_7_gram14_run0Rows.map Grid.ofRows
private theorem box12806_7_gram14_run0_eq : (box12806_7_gram0_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_7_gram14_run0 := by decide +kernel

private theorem box12806_7_gram14_run : box12806_7_gram0_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_7_gram14_run0 :=
  box12806_7_gram14_run0_eq

private def box12806_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram14_run0 0 0 3 4 (108834109830784) false).map Grid.toRows)
private def box12806_7_gram14_left : Option (Grid 12) := box12806_7_gram14_leftRows.map Grid.ofRows
private theorem box12806_7_gram14_left_eq : splitChild? row12806Orientation.signs box12806_7_gram14_run0 0 0 3 4 (108834109830784) false = box12806_7_gram14_left := by decide +kernel

private def box12806_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram14_run0 0 0 3 4 (108834109830784) true).map Grid.toRows)
private def box12806_7_gram14_right : Option (Grid 12) := box12806_7_gram14_rightRows.map Grid.ofRows
private theorem box12806_7_gram14_right_eq : splitChild? row12806Orientation.signs box12806_7_gram14_run0 0 0 3 4 (108834109830784) true = box12806_7_gram14_right := by decide +kernel

private theorem box12806_7_gram15_run : box12806_7_gram14_left.bind (run row12806Orientation.signs 0 0x0) = box12806_7_gram14_left :=
  run_from_zero row12806Orientation.signs 0 box12806_7_gram14_left

private def box12806_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram14_left 0 0 3 11 (-67545793703079) false).map Grid.toRows)
private def box12806_7_gram15_left : Option (Grid 12) := box12806_7_gram15_leftRows.map Grid.ofRows
private theorem box12806_7_gram15_left_eq : splitChild? row12806Orientation.signs box12806_7_gram14_left 0 0 3 11 (-67545793703079) false = box12806_7_gram15_left := by decide +kernel

private def box12806_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram14_left 0 0 3 11 (-67545793703079) true).map Grid.toRows)
private def box12806_7_gram15_right : Option (Grid 12) := box12806_7_gram15_rightRows.map Grid.ofRows
private theorem box12806_7_gram15_right_eq : splitChild? row12806Orientation.signs box12806_7_gram14_left 0 0 3 11 (-67545793703079) true = box12806_7_gram15_right := by decide +kernel

private def box12806_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram15_left.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_7_gram16_run0 : Option (Grid 12) := box12806_7_gram16_run0Rows.map Grid.ofRows
private theorem box12806_7_gram16_run0_eq : (box12806_7_gram15_left.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_7_gram16_run0 := by decide +kernel

private theorem box12806_7_gram16_run : box12806_7_gram15_left.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_7_gram16_run0 :=
  box12806_7_gram16_run0_eq

private def box12806_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram16_run0 0 0 3 4 (64990355651782) false).map Grid.toRows)
private def box12806_7_gram16_left : Option (Grid 12) := box12806_7_gram16_leftRows.map Grid.ofRows
private theorem box12806_7_gram16_left_eq : splitChild? row12806Orientation.signs box12806_7_gram16_run0 0 0 3 4 (64990355651782) false = box12806_7_gram16_left := by decide +kernel

private def box12806_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram16_run0 0 0 3 4 (64990355651782) true).map Grid.toRows)
private def box12806_7_gram16_right : Option (Grid 12) := box12806_7_gram16_rightRows.map Grid.ofRows
private theorem box12806_7_gram16_right_eq : splitChild? row12806Orientation.signs box12806_7_gram16_run0 0 0 3 4 (64990355651782) true = box12806_7_gram16_right := by decide +kernel

private def box12806_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram16_left.bind (run row12806Orientation.signs 3 0x8143a0414031))).map Grid.toRows)
private def box12806_7_gram17_run0 : Option (Grid 12) := box12806_7_gram17_run0Rows.map Grid.ofRows
private theorem box12806_7_gram17_run0_eq : (box12806_7_gram16_left.bind (run row12806Orientation.signs 3 0x8143a0414031)) = box12806_7_gram17_run0 := by decide +kernel

private theorem box12806_7_gram17_run : box12806_7_gram16_left.bind (run row12806Orientation.signs 3 0x8143a0414031) = box12806_7_gram17_run0 :=
  box12806_7_gram17_run0_eq

private def box12806_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram17_run0 0 0 3 11 (-90745389818229) false).map Grid.toRows)
private def box12806_7_gram17_left : Option (Grid 12) := box12806_7_gram17_leftRows.map Grid.ofRows
private theorem box12806_7_gram17_left_eq : splitChild? row12806Orientation.signs box12806_7_gram17_run0 0 0 3 11 (-90745389818229) false = box12806_7_gram17_left := by decide +kernel

private def box12806_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram17_run0 0 0 3 11 (-90745389818229) true).map Grid.toRows)
private def box12806_7_gram17_right : Option (Grid 12) := box12806_7_gram17_rightRows.map Grid.ofRows
private theorem box12806_7_gram17_right_eq : splitChild? row12806Orientation.signs box12806_7_gram17_run0 0 0 3 11 (-90745389818229) true = box12806_7_gram17_right := by decide +kernel

private def box12806_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram17_left.bind (run row12806Orientation.signs 21 0x321032b421b4b1834253b2432130321081b7215487b3b7a142ba51b4b1838143b2a151ba53b484b3b183))).map Grid.toRows)
private def box12806_7_gram18_run0 : Option (Grid 12) := box12806_7_gram18_run0Rows.map Grid.ofRows
private theorem box12806_7_gram18_run0_eq : (box12806_7_gram17_left.bind (run row12806Orientation.signs 21 0x321032b421b4b1834253b2432130321081b7215487b3b7a142ba51b4b1838143b2a151ba53b484b3b183)) = box12806_7_gram18_run0 := by decide +kernel

private theorem box12806_7_gram18_run : box12806_7_gram17_left.bind (run row12806Orientation.signs 21 0x321032b421b4b1834253b2432130321081b7215487b3b7a142ba51b4b1838143b2a151ba53b484b3b183) = box12806_7_gram18_run0 :=
  box12806_7_gram18_run0_eq

def box12806_7_gram18 : Tree 12 := .close 21 0x321032b421b4b1834253b2432130321081b7215487b3b7a142ba51b4b1838143b2a151ba53b484b3b183
private theorem box12806_7_gram18_checked : box12806_7_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box12806_7_gram18_run (by decide +kernel)

private def box12806_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram17_right.bind (run row12806Orientation.signs 15 0x312032b421b44253321042bab1838143b2a121a053b4a0b484b3b183b043))).map Grid.toRows)
private def box12806_7_gram19_run0 : Option (Grid 12) := box12806_7_gram19_run0Rows.map Grid.ofRows
private theorem box12806_7_gram19_run0_eq : (box12806_7_gram17_right.bind (run row12806Orientation.signs 15 0x312032b421b44253321042bab1838143b2a121a053b4a0b484b3b183b043)) = box12806_7_gram19_run0 := by decide +kernel

private theorem box12806_7_gram19_run : box12806_7_gram17_right.bind (run row12806Orientation.signs 15 0x312032b421b44253321042bab1838143b2a121a053b4a0b484b3b183b043) = box12806_7_gram19_run0 :=
  box12806_7_gram19_run0_eq

def box12806_7_gram19 : Tree 12 := .close 15 0x312032b421b44253321042bab1838143b2a121a053b4a0b484b3b183b043
private theorem box12806_7_gram19_checked : box12806_7_gram19.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box12806_7_gram19_run (by decide +kernel)

def box12806_7_gram17 : Tree 12 := .split 3 0x8143a0414031 3 11 (-90745389818229) box12806_7_gram18 box12806_7_gram19
private theorem box12806_7_gram17_checked : box12806_7_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box12806_7_gram17_run box12806_7_gram17_left_eq box12806_7_gram17_right_eq box12806_7_gram18_checked box12806_7_gram19_checked

private def box12806_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram16_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_7_gram20_run0 : Option (Grid 12) := box12806_7_gram20_run0Rows.map Grid.ofRows
private theorem box12806_7_gram20_run0_eq : (box12806_7_gram16_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_7_gram20_run0 := by decide +kernel

private theorem box12806_7_gram20_run : box12806_7_gram16_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_7_gram20_run0 :=
  box12806_7_gram20_run0_eq

def box12806_7_gram20 : Tree 12 := .close 2 0x43204031
private theorem box12806_7_gram20_checked : box12806_7_gram20.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box12806_7_gram20_run (by decide +kernel)

def box12806_7_gram16 : Tree 12 := .split 2 0x53baa3b4 3 4 (64990355651782) box12806_7_gram17 box12806_7_gram20
private theorem box12806_7_gram16_checked : box12806_7_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box12806_7_gram16_run box12806_7_gram16_left_eq box12806_7_gram16_right_eq box12806_7_gram17_checked box12806_7_gram20_checked

private theorem box12806_7_gram21_run : box12806_7_gram15_right.bind (run row12806Orientation.signs 0 0x0) = box12806_7_gram15_right :=
  run_from_zero row12806Orientation.signs 0 box12806_7_gram15_right

private def box12806_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram15_right 0 0 3 4 (64990355651782) false).map Grid.toRows)
private def box12806_7_gram21_left : Option (Grid 12) := box12806_7_gram21_leftRows.map Grid.ofRows
private theorem box12806_7_gram21_left_eq : splitChild? row12806Orientation.signs box12806_7_gram15_right 0 0 3 4 (64990355651782) false = box12806_7_gram21_left := by decide +kernel

private def box12806_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_7_gram15_right 0 0 3 4 (64990355651782) true).map Grid.toRows)
private def box12806_7_gram21_right : Option (Grid 12) := box12806_7_gram21_rightRows.map Grid.ofRows
private theorem box12806_7_gram21_right_eq : splitChild? row12806Orientation.signs box12806_7_gram15_right 0 0 3 4 (64990355651782) true = box12806_7_gram21_right := by decide +kernel

private def box12806_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram21_left.bind (run row12806Orientation.signs 7 0xb432324042b5b24342bab2434031))).map Grid.toRows)
private def box12806_7_gram22_run0 : Option (Grid 12) := box12806_7_gram22_run0Rows.map Grid.ofRows
private theorem box12806_7_gram22_run0_eq : (box12806_7_gram21_left.bind (run row12806Orientation.signs 7 0xb432324042b5b24342bab2434031)) = box12806_7_gram22_run0 := by decide +kernel

private theorem box12806_7_gram22_run : box12806_7_gram21_left.bind (run row12806Orientation.signs 7 0xb432324042b5b24342bab2434031) = box12806_7_gram22_run0 :=
  box12806_7_gram22_run0_eq

def box12806_7_gram22 : Tree 12 := .close 7 0xb432324042b5b24342bab2434031
private theorem box12806_7_gram22_checked : box12806_7_gram22.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box12806_7_gram22_run (by decide +kernel)

private def box12806_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram21_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031))).map Grid.toRows)
private def box12806_7_gram23_run0 : Option (Grid 12) := box12806_7_gram23_run0Rows.map Grid.ofRows
private theorem box12806_7_gram23_run0_eq : (box12806_7_gram21_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031)) = box12806_7_gram23_run0 := by decide +kernel

private theorem box12806_7_gram23_run : box12806_7_gram21_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031) = box12806_7_gram23_run0 :=
  box12806_7_gram23_run0_eq

def box12806_7_gram23 : Tree 12 := .close 5 0x10b440b3b043b0414031
private theorem box12806_7_gram23_checked : box12806_7_gram23.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box12806_7_gram23_run (by decide +kernel)

def box12806_7_gram21 : Tree 12 := .split 0 0x0 3 4 (64990355651782) box12806_7_gram22 box12806_7_gram23
private theorem box12806_7_gram21_checked : box12806_7_gram21.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box12806_7_gram21_run box12806_7_gram21_left_eq box12806_7_gram21_right_eq box12806_7_gram22_checked box12806_7_gram23_checked

def box12806_7_gram15 : Tree 12 := .split 0 0x0 3 11 (-67545793703079) box12806_7_gram16 box12806_7_gram21
private theorem box12806_7_gram15_checked : box12806_7_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box12806_7_gram15_run box12806_7_gram15_left_eq box12806_7_gram15_right_eq box12806_7_gram16_checked box12806_7_gram21_checked

private def box12806_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_7_gram14_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_7_gram24_run0 : Option (Grid 12) := box12806_7_gram24_run0Rows.map Grid.ofRows
private theorem box12806_7_gram24_run0_eq : (box12806_7_gram14_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_7_gram24_run0 := by decide +kernel

private theorem box12806_7_gram24_run : box12806_7_gram14_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_7_gram24_run0 :=
  box12806_7_gram24_run0_eq

def box12806_7_gram24 : Tree 12 := .close 1 0x3041
private theorem box12806_7_gram24_checked : box12806_7_gram24.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box12806_7_gram24_run (by decide +kernel)

def box12806_7_gram14 : Tree 12 := .split 1 0xb083 3 4 (108834109830784) box12806_7_gram15 box12806_7_gram24
private theorem box12806_7_gram14_checked : box12806_7_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12806_7_gram14_run box12806_7_gram14_left_eq box12806_7_gram14_right_eq box12806_7_gram15_checked box12806_7_gram24_checked

def box12806_7_gram0 : Tree 12 := .split 6 0x2130321021303210b1a42130 3 11 (-113944985933378) box12806_7_gram1 box12806_7_gram14
private theorem box12806_7_gram0_checked : box12806_7_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_7_start = true :=
  Tree.checkToFrom_split_eq box12806_7_gram0_run box12806_7_gram0_left_eq box12806_7_gram0_right_eq box12806_7_gram1_checked box12806_7_gram14_checked

def box12806_7 : CoherenceTree 12 := .box box12806_7_gram0

theorem box12806_7_checked : box12806_7.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12806_7_gram0)
    box12806_7_start_eq box12806_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
