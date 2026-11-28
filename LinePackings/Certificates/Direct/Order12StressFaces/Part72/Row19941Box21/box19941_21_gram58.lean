module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_21_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram57_left.bind (run row19941Orientation.signs 3 0xb652b052b251))).map Grid.toRows)
private def box19941_21_gram58_run0 : Option (Grid 12) := box19941_21_gram58_run0Rows.map Grid.ofRows
private theorem box19941_21_gram58_run0_eq : (box19941_21_gram57_left.bind (run row19941Orientation.signs 3 0xb652b052b251)) = box19941_21_gram58_run0 := by decide +kernel

private theorem box19941_21_gram58_run : box19941_21_gram57_left.bind (run row19941Orientation.signs 3 0xb652b052b251) = box19941_21_gram58_run0 :=
  box19941_21_gram58_run0_eq

private def box19941_21_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram58_run0 0 0 4 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram58_left : Option (Grid 12) := box19941_21_gram58_leftRows.map Grid.ofRows
private theorem box19941_21_gram58_left_eq : splitChild? row19941Orientation.signs box19941_21_gram58_run0 0 0 4 11 (47813236682661) false = box19941_21_gram58_left := by decide +kernel

private def box19941_21_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram58_run0 0 0 4 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram58_right : Option (Grid 12) := box19941_21_gram58_rightRows.map Grid.ofRows
private theorem box19941_21_gram58_right_eq : splitChild? row19941Orientation.signs box19941_21_gram58_run0 0 0 4 11 (47813236682661) true = box19941_21_gram58_right := by decide +kernel

private theorem box19941_21_gram59_run : box19941_21_gram58_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram58_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram58_left

private def box19941_21_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram58_left 0 0 3 11 (-127832457398718) false).map Grid.toRows)
private def box19941_21_gram59_left : Option (Grid 12) := box19941_21_gram59_leftRows.map Grid.ofRows
private theorem box19941_21_gram59_left_eq : splitChild? row19941Orientation.signs box19941_21_gram58_left 0 0 3 11 (-127832457398718) false = box19941_21_gram59_left := by decide +kernel

private def box19941_21_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram58_left 0 0 3 11 (-127832457398718) true).map Grid.toRows)
private def box19941_21_gram59_right : Option (Grid 12) := box19941_21_gram59_rightRows.map Grid.ofRows
private theorem box19941_21_gram59_right_eq : splitChild? row19941Orientation.signs box19941_21_gram58_left 0 0 3 11 (-127832457398718) true = box19941_21_gram59_right := by decide +kernel

private def box19941_21_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram59_left.bind (run row19941Orientation.signs 8 0x431040b1b031b0737083817393b887b3))).map Grid.toRows)
private def box19941_21_gram60_run0 : Option (Grid 12) := box19941_21_gram60_run0Rows.map Grid.ofRows
private theorem box19941_21_gram60_run0_eq : (box19941_21_gram59_left.bind (run row19941Orientation.signs 8 0x431040b1b031b0737083817393b887b3)) = box19941_21_gram60_run0 := by decide +kernel

private theorem box19941_21_gram60_run : box19941_21_gram59_left.bind (run row19941Orientation.signs 8 0x431040b1b031b0737083817393b887b3) = box19941_21_gram60_run0 :=
  box19941_21_gram60_run0_eq

private def box19941_21_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram60_run0 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram60_left : Option (Grid 12) := box19941_21_gram60_leftRows.map Grid.ofRows
private theorem box19941_21_gram60_left_eq : splitChild? row19941Orientation.signs box19941_21_gram60_run0 0 0 1 11 (36381919437510) false = box19941_21_gram60_left := by decide +kernel

private def box19941_21_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram60_run0 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram60_right : Option (Grid 12) := box19941_21_gram60_rightRows.map Grid.ofRows
private theorem box19941_21_gram60_right_eq : splitChild? row19941Orientation.signs box19941_21_gram60_run0 0 0 1 11 (36381919437510) true = box19941_21_gram60_right := by decide +kernel

private def box19941_21_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram60_left.bind (run row19941Orientation.signs 32 0x40939062926093409240609442939043906293b8609490849083b9439243906264b093b8b9439243b67184b061b093b8b943803193b884b381b34253b94354b143b142b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_21_gram61_run0 : Option (Grid 12) := box19941_21_gram61_run0Rows.map Grid.ofRows
private theorem box19941_21_gram61_run0_eq : (box19941_21_gram60_left.bind (run row19941Orientation.signs 32 0x40939062926093409240609442939043906293b8609490849083b9439243906264b093b8b9439243b67184b061b093b8b943803193b884b381b34253b94354b143b142b140b1b671b251b731b031)) = box19941_21_gram61_run0 := by decide +kernel

private def box19941_21_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram61_run0.bind (run row19941Orientation.signs 7 0x4093906292609340924060944293))).map Grid.toRows)
private def box19941_21_gram61_run32 : Option (Grid 12) := box19941_21_gram61_run32Rows.map Grid.ofRows
private theorem box19941_21_gram61_run32_eq : (box19941_21_gram61_run0.bind (run row19941Orientation.signs 7 0x4093906292609340924060944293)) = box19941_21_gram61_run32 := by decide +kernel

private theorem box19941_21_gram61_run : box19941_21_gram60_left.bind (run row19941Orientation.signs 39 0x40939062926093409240609442939043906293b8609490849083b9439243906264b093b8b9439243b67184b061b093b8b943803193b884b381b34253b94354b143b142b140b1b671b251b731b031) = box19941_21_gram61_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x40939062926093409240609442939043906293b8609490849083b9439243906264b093b8b9439243b67184b061b093b8b943803193b884b381b34253b94354b143b142b140b1b671b251b731b031 box19941_21_gram61_run0_eq (box19941_21_gram61_run32_eq)

def box19941_21_gram61 : Tree 12 := .close 39 0x40939062926093409240609442939043906293b8609490849083b9439243906264b093b8b9439243b67184b061b093b8b943803193b884b381b34253b94354b143b142b140b1b671b251b731b031
private theorem box19941_21_gram61_checked : box19941_21_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram60_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram61_run (by decide +kernel)

private def box19941_21_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram60_right.bind (run row19941Orientation.signs 32 0xb064b05450626052653264b160b1b651635161b0b68061b48694b652605265326351b25164b061b0b6802130321060b48694b67184b064b061b021536052653250b1b6715341803161b0652050b481b3b65254b143b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_21_gram62_run0 : Option (Grid 12) := box19941_21_gram62_run0Rows.map Grid.ofRows
private theorem box19941_21_gram62_run0_eq : (box19941_21_gram60_right.bind (run row19941Orientation.signs 32 0xb064b05450626052653264b160b1b651635161b0b68061b48694b652605265326351b25164b061b0b6802130321060b48694b67184b064b061b021536052653250b1b6715341803161b0652050b481b3b65254b143b140b1b671b251b051b731b031)) = box19941_21_gram62_run0 := by decide +kernel

private def box19941_21_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram62_run0.bind (run row19941Orientation.signs 17 0xb064b05450626052653264b160b1b651635161b0b68061b48694b652605265326351))).map Grid.toRows)
private def box19941_21_gram62_run32 : Option (Grid 12) := box19941_21_gram62_run32Rows.map Grid.ofRows
private theorem box19941_21_gram62_run32_eq : (box19941_21_gram62_run0.bind (run row19941Orientation.signs 17 0xb064b05450626052653264b160b1b651635161b0b68061b48694b652605265326351)) = box19941_21_gram62_run32 := by decide +kernel

private theorem box19941_21_gram62_run : box19941_21_gram60_right.bind (run row19941Orientation.signs 49 0xb064b05450626052653264b160b1b651635161b0b68061b48694b652605265326351b25164b061b0b6802130321060b48694b67184b064b061b021536052653250b1b6715341803161b0652050b481b3b65254b143b140b1b671b251b051b731b031) = box19941_21_gram62_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb064b05450626052653264b160b1b651635161b0b68061b48694b652605265326351b25164b061b0b6802130321060b48694b67184b064b061b021536052653250b1b6715341803161b0652050b481b3b65254b143b140b1b671b251b051b731b031 box19941_21_gram62_run0_eq (box19941_21_gram62_run32_eq)

def box19941_21_gram62 : Tree 12 := .close 49 0xb064b05450626052653264b160b1b651635161b0b68061b48694b652605265326351b25164b061b0b6802130321060b48694b67184b064b061b021536052653250b1b6715341803161b0652050b481b3b65254b143b140b1b671b251b051b731b031
private theorem box19941_21_gram62_checked : box19941_21_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram60_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram62_run (by decide +kernel)

def box19941_21_gram60 : Tree 12 := .split 8 0x431040b1b031b0737083817393b887b3 1 11 (36381919437510) box19941_21_gram61 box19941_21_gram62
private theorem box19941_21_gram60_checked : box19941_21_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram59_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram60_run box19941_21_gram60_left_eq box19941_21_gram60_right_eq box19941_21_gram61_checked box19941_21_gram62_checked

private def box19941_21_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram59_right.bind (run row19941Orientation.signs 2 0x81b0b031))).map Grid.toRows)
private def box19941_21_gram63_run0 : Option (Grid 12) := box19941_21_gram63_run0Rows.map Grid.ofRows
private theorem box19941_21_gram63_run0_eq : (box19941_21_gram59_right.bind (run row19941Orientation.signs 2 0x81b0b031)) = box19941_21_gram63_run0 := by decide +kernel

private theorem box19941_21_gram63_run : box19941_21_gram59_right.bind (run row19941Orientation.signs 2 0x81b0b031) = box19941_21_gram63_run0 :=
  box19941_21_gram63_run0_eq

private def box19941_21_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram63_run0 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram63_left : Option (Grid 12) := box19941_21_gram63_leftRows.map Grid.ofRows
private theorem box19941_21_gram63_left_eq : splitChild? row19941Orientation.signs box19941_21_gram63_run0 0 0 1 11 (36381919437510) false = box19941_21_gram63_left := by decide +kernel

private def box19941_21_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram63_run0 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram63_right : Option (Grid 12) := box19941_21_gram63_rightRows.map Grid.ofRows
private theorem box19941_21_gram63_right_eq : splitChild? row19941Orientation.signs box19941_21_gram63_run0 0 0 1 11 (36381919437510) true = box19941_21_gram63_right := by decide +kernel

private def box19941_21_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram63_left.bind (run row19941Orientation.signs 32 0x80944093906293b860949253b9439543904390629532603264b0321093b890832153b94395439243b67161b02130321093b8b943b6526052603242b1b67161b0b21093b850b4b943b652605254318031938484b381b3425354b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_21_gram64_run0 : Option (Grid 12) := box19941_21_gram64_run0Rows.map Grid.ofRows
private theorem box19941_21_gram64_run0_eq : (box19941_21_gram63_left.bind (run row19941Orientation.signs 32 0x80944093906293b860949253b9439543904390629532603264b0321093b890832153b94395439243b67161b02130321093b8b943b6526052603242b1b67161b0b21093b850b4b943b652605254318031938484b381b3425354b143b150b140b1b671b251b731b031)) = box19941_21_gram64_run0 := by decide +kernel

private def box19941_21_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram64_run0.bind (run row19941Orientation.signs 20 0x80944093906293b860949253b9439543904390629532603264b0321093b890832153b94395439243))).map Grid.toRows)
private def box19941_21_gram64_run32 : Option (Grid 12) := box19941_21_gram64_run32Rows.map Grid.ofRows
private theorem box19941_21_gram64_run32_eq : (box19941_21_gram64_run0.bind (run row19941Orientation.signs 20 0x80944093906293b860949253b9439543904390629532603264b0321093b890832153b94395439243)) = box19941_21_gram64_run32 := by decide +kernel

private theorem box19941_21_gram64_run : box19941_21_gram63_left.bind (run row19941Orientation.signs 52 0x80944093906293b860949253b9439543904390629532603264b0321093b890832153b94395439243b67161b02130321093b8b943b6526052603242b1b67161b0b21093b850b4b943b652605254318031938484b381b3425354b143b150b140b1b671b251b731b031) = box19941_21_gram64_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x80944093906293b860949253b9439543904390629532603264b0321093b890832153b94395439243b67161b02130321093b8b943b6526052603242b1b67161b0b21093b850b4b943b652605254318031938484b381b3425354b143b150b140b1b671b251b731b031 box19941_21_gram64_run0_eq (box19941_21_gram64_run32_eq)

def box19941_21_gram64 : Tree 12 := .close 52 0x80944093906293b860949253b9439543904390629532603264b0321093b890832153b94395439243b67161b02130321093b8b943b6526052603242b1b67161b0b21093b850b4b943b652605254318031938484b381b3425354b143b150b140b1b671b251b731b031
private theorem box19941_21_gram64_checked : box19941_21_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram63_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram64_run (by decide +kernel)

private def box19941_21_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram63_right.bind (run row19941Orientation.signs 22 0x64988496869486b084b064b0b640b6526052653250b1b67180316520b21050b481b354b140b1b051b731b031))).map Grid.toRows)
private def box19941_21_gram65_run0 : Option (Grid 12) := box19941_21_gram65_run0Rows.map Grid.ofRows
private theorem box19941_21_gram65_run0_eq : (box19941_21_gram63_right.bind (run row19941Orientation.signs 22 0x64988496869486b084b064b0b640b6526052653250b1b67180316520b21050b481b354b140b1b051b731b031)) = box19941_21_gram65_run0 := by decide +kernel

private theorem box19941_21_gram65_run : box19941_21_gram63_right.bind (run row19941Orientation.signs 22 0x64988496869486b084b064b0b640b6526052653250b1b67180316520b21050b481b354b140b1b051b731b031) = box19941_21_gram65_run0 :=
  box19941_21_gram65_run0_eq

def box19941_21_gram65 : Tree 12 := .close 22 0x64988496869486b084b064b0b640b6526052653250b1b67180316520b21050b481b354b140b1b051b731b031
private theorem box19941_21_gram65_checked : box19941_21_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram65_run (by decide +kernel)

def box19941_21_gram63 : Tree 12 := .split 2 0x81b0b031 1 11 (36381919437510) box19941_21_gram64 box19941_21_gram65
private theorem box19941_21_gram63_checked : box19941_21_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram59_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram63_run box19941_21_gram63_left_eq box19941_21_gram63_right_eq box19941_21_gram64_checked box19941_21_gram65_checked

def box19941_21_gram59 : Tree 12 := .split 0 0x0 3 11 (-127832457398718) box19941_21_gram60 box19941_21_gram63
private theorem box19941_21_gram59_checked : box19941_21_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram58_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram59_run box19941_21_gram59_left_eq box19941_21_gram59_right_eq box19941_21_gram60_checked box19941_21_gram63_checked

private def box19941_21_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram58_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_21_gram66_run0 : Option (Grid 12) := box19941_21_gram66_run0Rows.map Grid.ofRows
private theorem box19941_21_gram66_run0_eq : (box19941_21_gram58_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_21_gram66_run0 := by decide +kernel

private theorem box19941_21_gram66_run : box19941_21_gram58_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_21_gram66_run0 :=
  box19941_21_gram66_run0_eq

private def box19941_21_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram66_run0 0 0 3 11 (-127832457398718) false).map Grid.toRows)
private def box19941_21_gram66_left : Option (Grid 12) := box19941_21_gram66_leftRows.map Grid.ofRows
private theorem box19941_21_gram66_left_eq : splitChild? row19941Orientation.signs box19941_21_gram66_run0 0 0 3 11 (-127832457398718) false = box19941_21_gram66_left := by decide +kernel

private def box19941_21_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram66_run0 0 0 3 11 (-127832457398718) true).map Grid.toRows)
private def box19941_21_gram66_right : Option (Grid 12) := box19941_21_gram66_rightRows.map Grid.ofRows
private theorem box19941_21_gram66_right_eq : splitChild? row19941Orientation.signs box19941_21_gram66_run0 0 0 3 11 (-127832457398718) true = box19941_21_gram66_right := by decide +kernel

private def box19941_21_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram66_left.bind (run row19941Orientation.signs 8 0x40b1b031b0737083817393b887b3b731))).map Grid.toRows)
private def box19941_21_gram67_run0 : Option (Grid 12) := box19941_21_gram67_run0Rows.map Grid.ofRows
private theorem box19941_21_gram67_run0_eq : (box19941_21_gram66_left.bind (run row19941Orientation.signs 8 0x40b1b031b0737083817393b887b3b731)) = box19941_21_gram67_run0 := by decide +kernel

private theorem box19941_21_gram67_run : box19941_21_gram66_left.bind (run row19941Orientation.signs 8 0x40b1b031b0737083817393b887b3b731) = box19941_21_gram67_run0 :=
  box19941_21_gram67_run0_eq

private def box19941_21_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram67_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram67_left : Option (Grid 12) := box19941_21_gram67_leftRows.map Grid.ofRows
private theorem box19941_21_gram67_left_eq : splitChild? row19941Orientation.signs box19941_21_gram67_run0 0 0 4 11 (59244553927812) false = box19941_21_gram67_left := by decide +kernel

private def box19941_21_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram67_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram67_right : Option (Grid 12) := box19941_21_gram67_rightRows.map Grid.ofRows
private theorem box19941_21_gram67_right_eq : splitChild? row19941Orientation.signs box19941_21_gram67_run0 0 0 4 11 (59244553927812) true = box19941_21_gram67_right := by decide +kernel

private def box19941_21_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram67_left.bind (run row19941Orientation.signs 1 0x43b0))).map Grid.toRows)
private def box19941_21_gram68_run0 : Option (Grid 12) := box19941_21_gram68_run0Rows.map Grid.ofRows
private theorem box19941_21_gram68_run0_eq : (box19941_21_gram67_left.bind (run row19941Orientation.signs 1 0x43b0)) = box19941_21_gram68_run0 := by decide +kernel

private theorem box19941_21_gram68_run : box19941_21_gram67_left.bind (run row19941Orientation.signs 1 0x43b0) = box19941_21_gram68_run0 :=
  box19941_21_gram68_run0_eq

private def box19941_21_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram68_run0 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram68_left : Option (Grid 12) := box19941_21_gram68_leftRows.map Grid.ofRows
private theorem box19941_21_gram68_left_eq : splitChild? row19941Orientation.signs box19941_21_gram68_run0 0 0 1 11 (36381919437510) false = box19941_21_gram68_left := by decide +kernel

private def box19941_21_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram68_run0 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram68_right : Option (Grid 12) := box19941_21_gram68_rightRows.map Grid.ofRows
private theorem box19941_21_gram68_right_eq : splitChild? row19941Orientation.signs box19941_21_gram68_run0 0 0 1 11 (36381919437510) true = box19941_21_gram68_right := by decide +kernel

private def box19941_21_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram68_left.bind (run row19941Orientation.signs 32 0x907697859765609487b385b397539543904353629062953265328541324093b8637563944293b9439543924393b89083b943653264b0324093b86375b943653275ba93b8b94363b142b170b1b7a1b671938484b061b0b7a3425360528031a3b4a1b450b484b381b3b652a5b154b143b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_21_gram69_run0 : Option (Grid 12) := box19941_21_gram69_run0Rows.map Grid.ofRows
private theorem box19941_21_gram69_run0_eq : (box19941_21_gram68_left.bind (run row19941Orientation.signs 32 0x907697859765609487b385b397539543904353629062953265328541324093b8637563944293b9439543924393b89083b943653264b0324093b86375b943653275ba93b8b94363b142b170b1b7a1b671938484b061b0b7a3425360528031a3b4a1b450b484b381b3b652a5b154b143b140b1b671b251b731b031)) = box19941_21_gram69_run0 := by decide +kernel

private def box19941_21_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram69_run0.bind (run row19941Orientation.signs 29 0x907697859765609487b385b397539543904353629062953265328541324093b8637563944293b9439543924393b89083b943653264b0324093b8))).map Grid.toRows)
private def box19941_21_gram69_run32 : Option (Grid 12) := box19941_21_gram69_run32Rows.map Grid.ofRows
private theorem box19941_21_gram69_run32_eq : (box19941_21_gram69_run0.bind (run row19941Orientation.signs 29 0x907697859765609487b385b397539543904353629062953265328541324093b8637563944293b9439543924393b89083b943653264b0324093b8)) = box19941_21_gram69_run32 := by decide +kernel

private theorem box19941_21_gram69_run : box19941_21_gram68_left.bind (run row19941Orientation.signs 61 0x907697859765609487b385b397539543904353629062953265328541324093b8637563944293b9439543924393b89083b943653264b0324093b86375b943653275ba93b8b94363b142b170b1b7a1b671938484b061b0b7a3425360528031a3b4a1b450b484b381b3b652a5b154b143b140b1b671b251b731b031) = box19941_21_gram69_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x907697859765609487b385b397539543904353629062953265328541324093b8637563944293b9439543924393b89083b943653264b0324093b86375b943653275ba93b8b94363b142b170b1b7a1b671938484b061b0b7a3425360528031a3b4a1b450b484b381b3b652a5b154b143b140b1b671b251b731b031 box19941_21_gram69_run0_eq (box19941_21_gram69_run32_eq)

def box19941_21_gram69 : Tree 12 := .close 61 0x907697859765609487b385b397539543904353629062953265328541324093b8637563944293b9439543924393b89083b943653264b0324093b86375b943653275ba93b8b94363b142b170b1b7a1b671938484b061b0b7a3425360528031a3b4a1b450b484b381b3b652a5b154b143b140b1b671b251b731b031
private theorem box19941_21_gram69_checked : box19941_21_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram68_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram69_run (by decide +kernel)

private def box19941_21_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram68_right.bind (run row19941Orientation.signs 32 0x8130809490626052653260b16351904161b0b68061b486949184924360526532b671635184b064b061b0938484b342536052653250b1b671657143515341803184b061b050b481b354b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_21_gram70_run0 : Option (Grid 12) := box19941_21_gram70_run0Rows.map Grid.ofRows
private theorem box19941_21_gram70_run0_eq : (box19941_21_gram68_right.bind (run row19941Orientation.signs 32 0x8130809490626052653260b16351904161b0b68061b486949184924360526532b671635184b064b061b0938484b342536052653250b1b671657143515341803184b061b050b481b354b143b140b1b671b051b731b031)) = box19941_21_gram70_run0 := by decide +kernel

private def box19941_21_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram70_run0.bind (run row19941Orientation.signs 11 0x8130809490626052653260b16351904161b0b68061b4))).map Grid.toRows)
private def box19941_21_gram70_run32 : Option (Grid 12) := box19941_21_gram70_run32Rows.map Grid.ofRows
private theorem box19941_21_gram70_run32_eq : (box19941_21_gram70_run0.bind (run row19941Orientation.signs 11 0x8130809490626052653260b16351904161b0b68061b4)) = box19941_21_gram70_run32 := by decide +kernel

private theorem box19941_21_gram70_run : box19941_21_gram68_right.bind (run row19941Orientation.signs 43 0x8130809490626052653260b16351904161b0b68061b486949184924360526532b671635184b064b061b0938484b342536052653250b1b671657143515341803184b061b050b481b354b143b140b1b671b051b731b031) = box19941_21_gram70_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x8130809490626052653260b16351904161b0b68061b486949184924360526532b671635184b064b061b0938484b342536052653250b1b671657143515341803184b061b050b481b354b143b140b1b671b051b731b031 box19941_21_gram70_run0_eq (box19941_21_gram70_run32_eq)

def box19941_21_gram70 : Tree 12 := .close 43 0x8130809490626052653260b16351904161b0b68061b486949184924360526532b671635184b064b061b0938484b342536052653250b1b671657143515341803184b061b050b481b354b143b140b1b671b051b731b031
private theorem box19941_21_gram70_checked : box19941_21_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram68_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram70_run (by decide +kernel)

def box19941_21_gram68 : Tree 12 := .split 1 0x43b0 1 11 (36381919437510) box19941_21_gram69 box19941_21_gram70
private theorem box19941_21_gram68_checked : box19941_21_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram67_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram68_run box19941_21_gram68_left_eq box19941_21_gram68_right_eq box19941_21_gram69_checked box19941_21_gram70_checked

private def box19941_21_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram67_right.bind (run row19941Orientation.signs 29 0xb674b67164b061b0b674b67164b061b0b67161b0b6748173605250b487b371b3b07374b1b7a1b67171b370b1b7a1b7a474b174baa1b454b143b0))).map Grid.toRows)
private def box19941_21_gram71_run0 : Option (Grid 12) := box19941_21_gram71_run0Rows.map Grid.ofRows
private theorem box19941_21_gram71_run0_eq : (box19941_21_gram67_right.bind (run row19941Orientation.signs 29 0xb674b67164b061b0b674b67164b061b0b67161b0b6748173605250b487b371b3b07374b1b7a1b67171b370b1b7a1b7a474b174baa1b454b143b0)) = box19941_21_gram71_run0 := by decide +kernel

private theorem box19941_21_gram71_run : box19941_21_gram67_right.bind (run row19941Orientation.signs 29 0xb674b67164b061b0b674b67164b061b0b67161b0b6748173605250b487b371b3b07374b1b7a1b67171b370b1b7a1b7a474b174baa1b454b143b0) = box19941_21_gram71_run0 :=
  box19941_21_gram71_run0_eq

private def box19941_21_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram71_run0 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram71_left : Option (Grid 12) := box19941_21_gram71_leftRows.map Grid.ofRows
private theorem box19941_21_gram71_left_eq : splitChild? row19941Orientation.signs box19941_21_gram71_run0 0 0 1 11 (36381919437510) false = box19941_21_gram71_left := by decide +kernel

private def box19941_21_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram71_run0 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram71_right : Option (Grid 12) := box19941_21_gram71_rightRows.map Grid.ofRows
private theorem box19941_21_gram71_right_eq : splitChild? row19941Orientation.signs box19941_21_gram71_run0 0 0 1 11 (36381919437510) true = box19941_21_gram71_right := by decide +kernel

private def box19941_21_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram71_left.bind (run row19941Orientation.signs 32 0x643063b843b86498849686756375869487b3604353626052653284b064b0b640324075ba64988675637550b48694425353626052653242b160b140b1b7a1b67184b064b061b0b2403240213075ba649886756375617550b48694b67487b371b3b0734253653274b142b140b1b7a1b67184b064b061b0b2403240213075ba637571b3b07342532153b652605265326032a5b163b140b1b7a1b6718541803161b0b240324075baa1b450b4b7a484b381b371b3b0734253b652a5b174b154b143b142b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_21_gram72_run0 : Option (Grid 12) := box19941_21_gram72_run0Rows.map Grid.ofRows
private theorem box19941_21_gram72_run0_eq : (box19941_21_gram71_left.bind (run row19941Orientation.signs 32 0x643063b843b86498849686756375869487b3604353626052653284b064b0b640324075ba64988675637550b48694425353626052653242b160b140b1b7a1b67184b064b061b0b2403240213075ba649886756375617550b48694b67487b371b3b0734253653274b142b140b1b7a1b67184b064b061b0b2403240213075ba637571b3b07342532153b652605265326032a5b163b140b1b7a1b6718541803161b0b240324075baa1b450b4b7a484b381b371b3b0734253b652a5b174b154b143b142b140b1b671b251b731b031)) = box19941_21_gram72_run0 := by decide +kernel

private def box19941_21_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram72_run0.bind (run row19941Orientation.signs 32 0x643063b843b86498849686756375869487b3604353626052653284b064b0b640324075ba64988675637550b48694425353626052653242b160b140b1b7a1b67184b064b061b0b2403240213075ba649886756375617550b48694b67487b371b3b0734253653274b142b140b1b7a1b67184b064b061b0b2403240213075ba637571b3b07342532153b6526052))).map Grid.toRows)
private def box19941_21_gram72_run32 : Option (Grid 12) := box19941_21_gram72_run32Rows.map Grid.ofRows
private theorem box19941_21_gram72_run32_eq : (box19941_21_gram72_run0.bind (run row19941Orientation.signs 32 0x643063b843b86498849686756375869487b3604353626052653284b064b0b640324075ba64988675637550b48694425353626052653242b160b140b1b7a1b67184b064b061b0b2403240213075ba649886756375617550b48694b67487b371b3b0734253653274b142b140b1b7a1b67184b064b061b0b2403240213075ba637571b3b07342532153b6526052)) = box19941_21_gram72_run32 := by decide +kernel

private def box19941_21_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram72_run32.bind (run row19941Orientation.signs 32 0x643063b843b86498849686756375869487b3604353626052653284b064b0b640324075ba64988675637550b48694425353626052653242b160b140b1b7a1b67184b064b061b0b24032402130))).map Grid.toRows)
private def box19941_21_gram72_run64 : Option (Grid 12) := box19941_21_gram72_run64Rows.map Grid.ofRows
private theorem box19941_21_gram72_run64_eq : (box19941_21_gram72_run32.bind (run row19941Orientation.signs 32 0x643063b843b86498849686756375869487b3604353626052653284b064b0b640324075ba64988675637550b48694425353626052653242b160b140b1b7a1b67184b064b061b0b24032402130)) = box19941_21_gram72_run64 := by decide +kernel

private def box19941_21_gram72_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram72_run64.bind (run row19941Orientation.signs 6 0x643063b843b8649884968675))).map Grid.toRows)
private def box19941_21_gram72_run96 : Option (Grid 12) := box19941_21_gram72_run96Rows.map Grid.ofRows
private theorem box19941_21_gram72_run96_eq : (box19941_21_gram72_run64.bind (run row19941Orientation.signs 6 0x643063b843b8649884968675)) = box19941_21_gram72_run96 := by decide +kernel

private theorem box19941_21_gram72_run : box19941_21_gram71_left.bind (run row19941Orientation.signs 102 0x643063b843b86498849686756375869487b3604353626052653284b064b0b640324075ba64988675637550b48694425353626052653242b160b140b1b7a1b67184b064b061b0b2403240213075ba649886756375617550b48694b67487b371b3b0734253653274b142b140b1b7a1b67184b064b061b0b2403240213075ba637571b3b07342532153b652605265326032a5b163b140b1b7a1b6718541803161b0b240324075baa1b450b4b7a484b381b371b3b0734253b652a5b174b154b143b142b140b1b671b251b731b031) = box19941_21_gram72_run96 :=
  run_from_eq row19941Orientation.signs 32 70 0x643063b843b86498849686756375869487b3604353626052653284b064b0b640324075ba64988675637550b48694425353626052653242b160b140b1b7a1b67184b064b061b0b2403240213075ba649886756375617550b48694b67487b371b3b0734253653274b142b140b1b7a1b67184b064b061b0b2403240213075ba637571b3b07342532153b652605265326032a5b163b140b1b7a1b6718541803161b0b240324075baa1b450b4b7a484b381b371b3b0734253b652a5b174b154b143b142b140b1b671b251b731b031 box19941_21_gram72_run0_eq (run_from_eq row19941Orientation.signs 32 38 0x643063b843b86498849686756375869487b3604353626052653284b064b0b640324075ba64988675637550b48694425353626052653242b160b140b1b7a1b67184b064b061b0b2403240213075ba649886756375617550b48694b67487b371b3b0734253653274b142b140b1b7a1b67184b064b061b0b2403240213075ba637571b3b07342532153b6526052 box19941_21_gram72_run32_eq (run_from_eq row19941Orientation.signs 32 6 0x643063b843b86498849686756375869487b3604353626052653284b064b0b640324075ba64988675637550b48694425353626052653242b160b140b1b7a1b67184b064b061b0b24032402130 box19941_21_gram72_run64_eq (box19941_21_gram72_run96_eq)))

def box19941_21_gram72 : Tree 12 := .close 102 0x643063b843b86498849686756375869487b3604353626052653284b064b0b640324075ba64988675637550b48694425353626052653242b160b140b1b7a1b67184b064b061b0b2403240213075ba649886756375617550b48694b67487b371b3b0734253653274b142b140b1b7a1b67184b064b061b0b2403240213075ba637571b3b07342532153b652605265326032a5b163b140b1b7a1b6718541803161b0b240324075baa1b450b4b7a484b381b371b3b0734253b652a5b174b154b143b142b140b1b671b251b731b031
private theorem box19941_21_gram72_checked : box19941_21_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram71_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram72_run (by decide +kernel)

private def box19941_21_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram71_right.bind (run row19941Orientation.signs 32 0x957697859765957487b397539543653275b174b1b7a185715371437175ba74ba71baa5b785b7637575b4a1b495a4a97487b381b36532a5b174b154b163b143b1b7a1b73161b0))).map Grid.toRows)
private def box19941_21_gram73_run0 : Option (Grid 12) := box19941_21_gram73_run0Rows.map Grid.ofRows
private theorem box19941_21_gram73_run0_eq : (box19941_21_gram71_right.bind (run row19941Orientation.signs 32 0x957697859765957487b397539543653275b174b1b7a185715371437175ba74ba71baa5b785b7637575b4a1b495a4a97487b381b36532a5b174b154b163b143b1b7a1b73161b0)) = box19941_21_gram73_run0 := by decide +kernel

private def box19941_21_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram73_run0.bind (run row19941Orientation.signs 3 0x957697859765))).map Grid.toRows)
private def box19941_21_gram73_run32 : Option (Grid 12) := box19941_21_gram73_run32Rows.map Grid.ofRows
private theorem box19941_21_gram73_run32_eq : (box19941_21_gram73_run0.bind (run row19941Orientation.signs 3 0x957697859765)) = box19941_21_gram73_run32 := by decide +kernel

private theorem box19941_21_gram73_run : box19941_21_gram71_right.bind (run row19941Orientation.signs 35 0x957697859765957487b397539543653275b174b1b7a185715371437175ba74ba71baa5b785b7637575b4a1b495a4a97487b381b36532a5b174b154b163b143b1b7a1b73161b0) = box19941_21_gram73_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x957697859765957487b397539543653275b174b1b7a185715371437175ba74ba71baa5b785b7637575b4a1b495a4a97487b381b36532a5b174b154b163b143b1b7a1b73161b0 box19941_21_gram73_run0_eq (box19941_21_gram73_run32_eq)

def box19941_21_gram73 : Tree 12 := .close 35 0x957697859765957487b397539543653275b174b1b7a185715371437175ba74ba71baa5b785b7637575b4a1b495a4a97487b381b36532a5b174b154b163b143b1b7a1b73161b0
private theorem box19941_21_gram73_checked : box19941_21_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram71_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram73_run (by decide +kernel)

def box19941_21_gram71 : Tree 12 := .split 29 0xb674b67164b061b0b674b67164b061b0b67161b0b6748173605250b487b371b3b07374b1b7a1b67171b370b1b7a1b7a474b174baa1b454b143b0 1 11 (36381919437510) box19941_21_gram72 box19941_21_gram73
private theorem box19941_21_gram71_checked : box19941_21_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram67_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram71_run box19941_21_gram71_left_eq box19941_21_gram71_right_eq box19941_21_gram72_checked box19941_21_gram73_checked

def box19941_21_gram67 : Tree 12 := .split 8 0x40b1b031b0737083817393b887b3b731 4 11 (59244553927812) box19941_21_gram68 box19941_21_gram71
private theorem box19941_21_gram67_checked : box19941_21_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram66_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram67_run box19941_21_gram67_left_eq box19941_21_gram67_right_eq box19941_21_gram68_checked box19941_21_gram71_checked

private def box19941_21_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram66_right.bind (run row19941Orientation.signs 4 0x81b043baa3b1b031))).map Grid.toRows)
private def box19941_21_gram74_run0 : Option (Grid 12) := box19941_21_gram74_run0Rows.map Grid.ofRows
private theorem box19941_21_gram74_run0_eq : (box19941_21_gram66_right.bind (run row19941Orientation.signs 4 0x81b043baa3b1b031)) = box19941_21_gram74_run0 := by decide +kernel

private theorem box19941_21_gram74_run : box19941_21_gram66_right.bind (run row19941Orientation.signs 4 0x81b043baa3b1b031) = box19941_21_gram74_run0 :=
  box19941_21_gram74_run0_eq

private def box19941_21_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram74_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram74_left : Option (Grid 12) := box19941_21_gram74_leftRows.map Grid.ofRows
private theorem box19941_21_gram74_left_eq : splitChild? row19941Orientation.signs box19941_21_gram74_run0 0 0 4 11 (59244553927812) false = box19941_21_gram74_left := by decide +kernel

private def box19941_21_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram74_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram74_right : Option (Grid 12) := box19941_21_gram74_rightRows.map Grid.ofRows
private theorem box19941_21_gram74_right_eq : splitChild? row19941Orientation.signs box19941_21_gram74_run0 0 0 4 11 (59244553927812) true = box19941_21_gram74_right := by decide +kernel

private theorem box19941_21_gram75_run : box19941_21_gram74_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram74_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram74_left

private def box19941_21_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram74_left 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram75_left : Option (Grid 12) := box19941_21_gram75_leftRows.map Grid.ofRows
private theorem box19941_21_gram75_left_eq : splitChild? row19941Orientation.signs box19941_21_gram74_left 0 0 1 11 (36381919437510) false = box19941_21_gram75_left := by decide +kernel

private def box19941_21_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram74_left 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram75_right : Option (Grid 12) := box19941_21_gram75_rightRows.map Grid.ofRows
private theorem box19941_21_gram75_right_eq : splitChild? row19941Orientation.signs box19941_21_gram74_left 0 0 1 11 (36381919437510) true = box19941_21_gram75_right := by decide +kernel

private def box19941_21_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram75_left.bind (run row19941Orientation.signs 32 0x536265326351534161b0b69063904390b980b940324093b860944293b9439043906293b8609490849083b94392439062b65264b0b21093b8b9439243605265326032803132406520632050b4938484b381b34253605254b143b142b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_21_gram76_run0 : Option (Grid 12) := box19941_21_gram76_run0Rows.map Grid.ofRows
private theorem box19941_21_gram76_run0_eq : (box19941_21_gram75_left.bind (run row19941Orientation.signs 32 0x536265326351534161b0b69063904390b980b940324093b860944293b9439043906293b8609490849083b94392439062b65264b0b21093b8b9439243605265326032803132406520632050b4938484b381b34253605254b143b142b150b140b1b671b251b731b031)) = box19941_21_gram76_run0 := by decide +kernel

private def box19941_21_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram76_run0.bind (run row19941Orientation.signs 20 0x536265326351534161b0b69063904390b980b940324093b860944293b9439043906293b860949084))).map Grid.toRows)
private def box19941_21_gram76_run32 : Option (Grid 12) := box19941_21_gram76_run32Rows.map Grid.ofRows
private theorem box19941_21_gram76_run32_eq : (box19941_21_gram76_run0.bind (run row19941Orientation.signs 20 0x536265326351534161b0b69063904390b980b940324093b860944293b9439043906293b860949084)) = box19941_21_gram76_run32 := by decide +kernel

private theorem box19941_21_gram76_run : box19941_21_gram75_left.bind (run row19941Orientation.signs 52 0x536265326351534161b0b69063904390b980b940324093b860944293b9439043906293b8609490849083b94392439062b65264b0b21093b8b9439243605265326032803132406520632050b4938484b381b34253605254b143b142b150b140b1b671b251b731b031) = box19941_21_gram76_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x536265326351534161b0b69063904390b980b940324093b860944293b9439043906293b8609490849083b94392439062b65264b0b21093b8b9439243605265326032803132406520632050b4938484b381b34253605254b143b142b150b140b1b671b251b731b031 box19941_21_gram76_run0_eq (box19941_21_gram76_run32_eq)

def box19941_21_gram76 : Tree 12 := .close 52 0x536265326351534161b0b69063904390b980b940324093b860944293b9439043906293b8609490849083b94392439062b65264b0b21093b8b9439243605265326032803132406520632050b4938484b381b34253605254b143b142b150b140b1b671b251b731b031
private theorem box19941_21_gram76_checked : box19941_21_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram75_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram76_run (by decide +kernel)

private def box19941_21_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram75_right.bind (run row19941Orientation.signs 32 0x6094904390626052653263b19031503164b061b0b64093b843b5918484b3b9439243b6526052653253b150b1435153416520b21050b4938484b381b3425354b143b140b1b671b051b031))).map Grid.toRows)
private def box19941_21_gram77_run0 : Option (Grid 12) := box19941_21_gram77_run0Rows.map Grid.ofRows
private theorem box19941_21_gram77_run0_eq : (box19941_21_gram75_right.bind (run row19941Orientation.signs 32 0x6094904390626052653263b19031503164b061b0b64093b843b5918484b3b9439243b6526052653253b150b1435153416520b21050b4938484b381b3425354b143b140b1b671b051b031)) = box19941_21_gram77_run0 := by decide +kernel

private def box19941_21_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram77_run0.bind (run row19941Orientation.signs 5 0x60949043906260526532))).map Grid.toRows)
private def box19941_21_gram77_run32 : Option (Grid 12) := box19941_21_gram77_run32Rows.map Grid.ofRows
private theorem box19941_21_gram77_run32_eq : (box19941_21_gram77_run0.bind (run row19941Orientation.signs 5 0x60949043906260526532)) = box19941_21_gram77_run32 := by decide +kernel

private theorem box19941_21_gram77_run : box19941_21_gram75_right.bind (run row19941Orientation.signs 37 0x6094904390626052653263b19031503164b061b0b64093b843b5918484b3b9439243b6526052653253b150b1435153416520b21050b4938484b381b3425354b143b140b1b671b051b031) = box19941_21_gram77_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x6094904390626052653263b19031503164b061b0b64093b843b5918484b3b9439243b6526052653253b150b1435153416520b21050b4938484b381b3425354b143b140b1b671b051b031 box19941_21_gram77_run0_eq (box19941_21_gram77_run32_eq)

def box19941_21_gram77 : Tree 12 := .close 37 0x6094904390626052653263b19031503164b061b0b64093b843b5918484b3b9439243b6526052653253b150b1435153416520b21050b4938484b381b3425354b143b140b1b671b051b031
private theorem box19941_21_gram77_checked : box19941_21_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram75_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram77_run (by decide +kernel)

def box19941_21_gram75 : Tree 12 := .split 0 0x0 1 11 (36381919437510) box19941_21_gram76 box19941_21_gram77
private theorem box19941_21_gram75_checked : box19941_21_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram74_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram75_run box19941_21_gram75_left_eq box19941_21_gram75_right_eq box19941_21_gram76_checked box19941_21_gram77_checked

private theorem box19941_21_gram78_run : box19941_21_gram74_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram74_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram74_right

private def box19941_21_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram74_right 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram78_left : Option (Grid 12) := box19941_21_gram78_leftRows.map Grid.ofRows
private theorem box19941_21_gram78_left_eq : splitChild? row19941Orientation.signs box19941_21_gram74_right 0 0 1 11 (36381919437510) false = box19941_21_gram78_left := by decide +kernel

private def box19941_21_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram74_right 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram78_right : Option (Grid 12) := box19941_21_gram78_rightRows.map Grid.ofRows
private theorem box19941_21_gram78_right_eq : splitChild? row19941Orientation.signs box19941_21_gram74_right 0 0 1 11 (36381919437510) true = box19941_21_gram78_right := by decide +kernel

private def box19941_21_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram78_left.bind (run row19941Orientation.signs 32 0x629092609276609497b3b94390439062643093b892769785609487b3b9439543924390439062603272b142b1b7a1643021306320b21075ba93b871b39083b9439243324093b84253b94360526532b7a1657185415041803161b032406320a1b450b495a4938484b381b34253b6526052a5b154b143b142b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_21_gram79_run0 : Option (Grid 12) := box19941_21_gram79_run0Rows.map Grid.ofRows
private theorem box19941_21_gram79_run0_eq : (box19941_21_gram78_left.bind (run row19941Orientation.signs 32 0x629092609276609497b3b94390439062643093b892769785609487b3b9439543924390439062603272b142b1b7a1643021306320b21075ba93b871b39083b9439243324093b84253b94360526532b7a1657185415041803161b032406320a1b450b495a4938484b381b34253b6526052a5b154b143b142b150b140b1b671b251b731b031)) = box19941_21_gram79_run0 := by decide +kernel

private def box19941_21_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram79_run0.bind (run row19941Orientation.signs 32 0x629092609276609497b3b94390439062643093b892769785609487b3b9439543924390439062603272b142b1b7a1643021306320b21075ba93b871b39083b94392433240))).map Grid.toRows)
private def box19941_21_gram79_run32 : Option (Grid 12) := box19941_21_gram79_run32Rows.map Grid.ofRows
private theorem box19941_21_gram79_run32_eq : (box19941_21_gram79_run0.bind (run row19941Orientation.signs 32 0x629092609276609497b3b94390439062643093b892769785609487b3b9439543924390439062603272b142b1b7a1643021306320b21075ba93b871b39083b94392433240)) = box19941_21_gram79_run32 := by decide +kernel

private def box19941_21_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram79_run32.bind (run row19941Orientation.signs 2 0x62909260))).map Grid.toRows)
private def box19941_21_gram79_run64 : Option (Grid 12) := box19941_21_gram79_run64Rows.map Grid.ofRows
private theorem box19941_21_gram79_run64_eq : (box19941_21_gram79_run32.bind (run row19941Orientation.signs 2 0x62909260)) = box19941_21_gram79_run64 := by decide +kernel

private theorem box19941_21_gram79_run : box19941_21_gram78_left.bind (run row19941Orientation.signs 66 0x629092609276609497b3b94390439062643093b892769785609487b3b9439543924390439062603272b142b1b7a1643021306320b21075ba93b871b39083b9439243324093b84253b94360526532b7a1657185415041803161b032406320a1b450b495a4938484b381b34253b6526052a5b154b143b142b150b140b1b671b251b731b031) = box19941_21_gram79_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0x629092609276609497b3b94390439062643093b892769785609487b3b9439543924390439062603272b142b1b7a1643021306320b21075ba93b871b39083b9439243324093b84253b94360526532b7a1657185415041803161b032406320a1b450b495a4938484b381b34253b6526052a5b154b143b142b150b140b1b671b251b731b031 box19941_21_gram79_run0_eq (run_from_eq row19941Orientation.signs 32 2 0x629092609276609497b3b94390439062643093b892769785609487b3b9439543924390439062603272b142b1b7a1643021306320b21075ba93b871b39083b94392433240 box19941_21_gram79_run32_eq (box19941_21_gram79_run64_eq))

def box19941_21_gram79 : Tree 12 := .close 66 0x629092609276609497b3b94390439062643093b892769785609487b3b9439543924390439062603272b142b1b7a1643021306320b21075ba93b871b39083b9439243324093b84253b94360526532b7a1657185415041803161b032406320a1b450b495a4938484b381b34253b6526052a5b154b143b142b150b140b1b671b251b731b031
private theorem box19941_21_gram79_checked : box19941_21_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram78_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram79_run (by decide +kernel)

private def box19941_21_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram78_right.bind (run row19941Orientation.signs 32 0x9076978597656094908487b370b39753645395439043906260526532b7a163518541903184b061b075b491b49384918484b354b371b392436052653274b170b150b1b7a1b67163514351b94195415341803184b061b074306520a1b450b4938484b381b354b143b142b170b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_21_gram80_run0 : Option (Grid 12) := box19941_21_gram80_run0Rows.map Grid.ofRows
private theorem box19941_21_gram80_run0_eq : (box19941_21_gram78_right.bind (run row19941Orientation.signs 32 0x9076978597656094908487b370b39753645395439043906260526532b7a163518541903184b061b075b491b49384918484b354b371b392436052653274b170b150b1b7a1b67163514351b94195415341803184b061b074306520a1b450b4938484b381b354b143b142b170b140b1b671b051b731b031)) = box19941_21_gram80_run0 := by decide +kernel

private def box19941_21_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram80_run0.bind (run row19941Orientation.signs 27 0x9076978597656094908487b370b39753645395439043906260526532b7a163518541903184b061b075b491b49384918484b354b371b3))).map Grid.toRows)
private def box19941_21_gram80_run32 : Option (Grid 12) := box19941_21_gram80_run32Rows.map Grid.ofRows
private theorem box19941_21_gram80_run32_eq : (box19941_21_gram80_run0.bind (run row19941Orientation.signs 27 0x9076978597656094908487b370b39753645395439043906260526532b7a163518541903184b061b075b491b49384918484b354b371b3)) = box19941_21_gram80_run32 := by decide +kernel

private theorem box19941_21_gram80_run : box19941_21_gram78_right.bind (run row19941Orientation.signs 59 0x9076978597656094908487b370b39753645395439043906260526532b7a163518541903184b061b075b491b49384918484b354b371b392436052653274b170b150b1b7a1b67163514351b94195415341803184b061b074306520a1b450b4938484b381b354b143b142b170b140b1b671b051b731b031) = box19941_21_gram80_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x9076978597656094908487b370b39753645395439043906260526532b7a163518541903184b061b075b491b49384918484b354b371b392436052653274b170b150b1b7a1b67163514351b94195415341803184b061b074306520a1b450b4938484b381b354b143b142b170b140b1b671b051b731b031 box19941_21_gram80_run0_eq (box19941_21_gram80_run32_eq)

def box19941_21_gram80 : Tree 12 := .close 59 0x9076978597656094908487b370b39753645395439043906260526532b7a163518541903184b061b075b491b49384918484b354b371b392436052653274b170b150b1b7a1b67163514351b94195415341803184b061b074306520a1b450b4938484b381b354b143b142b170b140b1b671b051b731b031
private theorem box19941_21_gram80_checked : box19941_21_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram78_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram80_run (by decide +kernel)

def box19941_21_gram78 : Tree 12 := .split 0 0x0 1 11 (36381919437510) box19941_21_gram79 box19941_21_gram80
private theorem box19941_21_gram78_checked : box19941_21_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram74_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram78_run box19941_21_gram78_left_eq box19941_21_gram78_right_eq box19941_21_gram79_checked box19941_21_gram80_checked

def box19941_21_gram74 : Tree 12 := .split 4 0x81b043baa3b1b031 4 11 (59244553927812) box19941_21_gram75 box19941_21_gram78
private theorem box19941_21_gram74_checked : box19941_21_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram66_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram74_run box19941_21_gram74_left_eq box19941_21_gram74_right_eq box19941_21_gram75_checked box19941_21_gram78_checked

def box19941_21_gram66 : Tree 12 := .split 1 0xa1b4 3 11 (-127832457398718) box19941_21_gram67 box19941_21_gram74
private theorem box19941_21_gram66_checked : box19941_21_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram58_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram66_run box19941_21_gram66_left_eq box19941_21_gram66_right_eq box19941_21_gram67_checked box19941_21_gram74_checked

def box19941_21_gram58 : Tree 12 := .split 3 0xb652b052b251 4 11 (47813236682661) box19941_21_gram59 box19941_21_gram66
theorem box19941_21_gram58_checked : box19941_21_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram58_run box19941_21_gram58_left_eq box19941_21_gram58_right_eq box19941_21_gram59_checked box19941_21_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
