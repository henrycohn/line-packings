module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

/-! # Gram checks for row 23072 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram59_left.bind (run row23072Orientation.signs 9 0x7120a064705376a260527032325021505310))).map Grid.toRows)
private def box23072_13_gram60_run0 : Option (Grid 12) := box23072_13_gram60_run0Rows.map Grid.ofRows
private theorem box23072_13_gram60_run0_eq : (box23072_13_gram59_left.bind (run row23072Orientation.signs 9 0x7120a064705376a260527032325021505310)) = box23072_13_gram60_run0 := by decide +kernel

private theorem box23072_13_gram60_run : box23072_13_gram59_left.bind (run row23072Orientation.signs 9 0x7120a064705376a260527032325021505310) = box23072_13_gram60_run0 :=
  box23072_13_gram60_run0_eq

private def box23072_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram60_run0 0 0 1 11 (109739690435160) false).map Grid.toRows)
private def box23072_13_gram60_left : Option (Grid 12) := box23072_13_gram60_leftRows.map Grid.ofRows
private theorem box23072_13_gram60_left_eq : splitChild? row23072Orientation.signs box23072_13_gram60_run0 0 0 1 11 (109739690435160) false = box23072_13_gram60_left := by decide +kernel

private def box23072_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram60_run0 0 0 1 11 (109739690435160) true).map Grid.toRows)
private def box23072_13_gram60_right : Option (Grid 12) := box23072_13_gram60_rightRows.map Grid.ofRows
private theorem box23072_13_gram60_right_eq : splitChild? row23072Orientation.signs box23072_13_gram60_run0 0 0 1 11 (109739690435160) true = box23072_13_gram60_right := by decide +kernel

private def box23072_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram60_left.bind (run row23072Orientation.signs 13 0xb49074baa16486b1406161b0b4906490b460b96061b5b781b051))).map Grid.toRows)
private def box23072_13_gram61_run0 : Option (Grid 12) := box23072_13_gram61_run0Rows.map Grid.ofRows
private theorem box23072_13_gram61_run0_eq : (box23072_13_gram60_left.bind (run row23072Orientation.signs 13 0xb49074baa16486b1406161b0b4906490b460b96061b5b781b051)) = box23072_13_gram61_run0 := by decide +kernel

private theorem box23072_13_gram61_run : box23072_13_gram60_left.bind (run row23072Orientation.signs 13 0xb49074baa16486b1406161b0b4906490b460b96061b5b781b051) = box23072_13_gram61_run0 :=
  box23072_13_gram61_run0_eq

private def box23072_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram61_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box23072_13_gram61_left : Option (Grid 12) := box23072_13_gram61_leftRows.map Grid.ofRows
private theorem box23072_13_gram61_left_eq : splitChild? row23072Orientation.signs box23072_13_gram61_run0 0 0 0 5 (192848810022344) false = box23072_13_gram61_left := by decide +kernel

private def box23072_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram61_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box23072_13_gram61_right : Option (Grid 12) := box23072_13_gram61_rightRows.map Grid.ofRows
private theorem box23072_13_gram61_right_eq : splitChild? row23072Orientation.signs box23072_13_gram61_run0 0 0 0 5 (192848810022344) true = box23072_13_gram61_right := by decide +kernel

private def box23072_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram61_left.bind (run row23072Orientation.signs 32 0x76417621649074bab721b49071baa187b7a4a164b781746140617621a6b061b0b4906490b960b4607120a08780b38053605271327032a0b1a861b351b251b051325021505310))).map Grid.toRows)
private def box23072_13_gram62_run0 : Option (Grid 12) := box23072_13_gram62_run0Rows.map Grid.ofRows
private theorem box23072_13_gram62_run0_eq : (box23072_13_gram61_left.bind (run row23072Orientation.signs 32 0x76417621649074bab721b49071baa187b7a4a164b781746140617621a6b061b0b4906490b960b4607120a08780b38053605271327032a0b1a861b351b251b051325021505310)) = box23072_13_gram62_run0 := by decide +kernel

private def box23072_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram62_run0.bind (run row23072Orientation.signs 3 0x764176216490))).map Grid.toRows)
private def box23072_13_gram62_run32 : Option (Grid 12) := box23072_13_gram62_run32Rows.map Grid.ofRows
private theorem box23072_13_gram62_run32_eq : (box23072_13_gram62_run0.bind (run row23072Orientation.signs 3 0x764176216490)) = box23072_13_gram62_run32 := by decide +kernel

private theorem box23072_13_gram62_run : box23072_13_gram61_left.bind (run row23072Orientation.signs 35 0x76417621649074bab721b49071baa187b7a4a164b781746140617621a6b061b0b4906490b960b4607120a08780b38053605271327032a0b1a861b351b251b051325021505310) = box23072_13_gram62_run32 :=
  run_from_eq row23072Orientation.signs 32 3 0x76417621649074bab721b49071baa187b7a4a164b781746140617621a6b061b0b4906490b960b4607120a08780b38053605271327032a0b1a861b351b251b051325021505310 box23072_13_gram62_run0_eq (box23072_13_gram62_run32_eq)

def box23072_13_gram62 : Tree 12 := .close 35 0x76417621649074bab721b49071baa187b7a4a164b781746140617621a6b061b0b4906490b960b4607120a08780b38053605271327032a0b1a861b351b251b051325021505310
private theorem box23072_13_gram62_checked : box23072_13_gram62.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram62_run (by decide +kernel)

private def box23072_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram61_right.bind (run row23072Orientation.signs 32 0xb09490848074706484b174b140b1b4716471b490849084ba74bab7a498b340b1b4a17461b7217621b490649074baa187a164716440b17461b7217621a6b061b0b4a0b490649074ba71baa087a164705260527532a132703240b1b781a3b0b4906490b960b460b72071203210a3b8738580b3805365b26052753265b1a2b1a0b140b1a861b351b251b051325021505310))).map Grid.toRows)
private def box23072_13_gram63_run0 : Option (Grid 12) := box23072_13_gram63_run0Rows.map Grid.ofRows
private theorem box23072_13_gram63_run0_eq : (box23072_13_gram61_right.bind (run row23072Orientation.signs 32 0xb09490848074706484b174b140b1b4716471b490849084ba74bab7a498b340b1b4a17461b7217621b490649074baa187a164716440b17461b7217621a6b061b0b4a0b490649074ba71baa087a164705260527532a132703240b1b781a3b0b4906490b960b460b72071203210a3b8738580b3805365b26052753265b1a2b1a0b140b1a861b351b251b051325021505310)) = box23072_13_gram63_run0 := by decide +kernel

private def box23072_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram63_run0.bind (run row23072Orientation.signs 32 0xb09490848074706484b174b140b1b4716471b490849084ba74bab7a498b340b1b4a17461b7217621b490649074baa187a164716440b17461b7217621a6b061b0b4a0b490649074ba71baa087a1647052))).map Grid.toRows)
private def box23072_13_gram63_run32 : Option (Grid 12) := box23072_13_gram63_run32Rows.map Grid.ofRows
private theorem box23072_13_gram63_run32_eq : (box23072_13_gram63_run0.bind (run row23072Orientation.signs 32 0xb09490848074706484b174b140b1b4716471b490849084ba74bab7a498b340b1b4a17461b7217621b490649074baa187a164716440b17461b7217621a6b061b0b4a0b490649074ba71baa087a1647052)) = box23072_13_gram63_run32 := by decide +kernel

private def box23072_13_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram63_run32.bind (run row23072Orientation.signs 8 0xb09490848074706484b174b140b1b471))).map Grid.toRows)
private def box23072_13_gram63_run64 : Option (Grid 12) := box23072_13_gram63_run64Rows.map Grid.ofRows
private theorem box23072_13_gram63_run64_eq : (box23072_13_gram63_run32.bind (run row23072Orientation.signs 8 0xb09490848074706484b174b140b1b471)) = box23072_13_gram63_run64 := by decide +kernel

private theorem box23072_13_gram63_run : box23072_13_gram61_right.bind (run row23072Orientation.signs 72 0xb09490848074706484b174b140b1b4716471b490849084ba74bab7a498b340b1b4a17461b7217621b490649074baa187a164716440b17461b7217621a6b061b0b4a0b490649074ba71baa087a164705260527532a132703240b1b781a3b0b4906490b960b460b72071203210a3b8738580b3805365b26052753265b1a2b1a0b140b1a861b351b251b051325021505310) = box23072_13_gram63_run64 :=
  run_from_eq row23072Orientation.signs 32 40 0xb09490848074706484b174b140b1b4716471b490849084ba74bab7a498b340b1b4a17461b7217621b490649074baa187a164716440b17461b7217621a6b061b0b4a0b490649074ba71baa087a164705260527532a132703240b1b781a3b0b4906490b960b460b72071203210a3b8738580b3805365b26052753265b1a2b1a0b140b1a861b351b251b051325021505310 box23072_13_gram63_run0_eq (run_from_eq row23072Orientation.signs 32 8 0xb09490848074706484b174b140b1b4716471b490849084ba74bab7a498b340b1b4a17461b7217621b490649074baa187a164716440b17461b7217621a6b061b0b4a0b490649074ba71baa087a1647052 box23072_13_gram63_run32_eq (box23072_13_gram63_run64_eq))

def box23072_13_gram63 : Tree 12 := .close 72 0xb09490848074706484b174b140b1b4716471b490849084ba74bab7a498b340b1b4a17461b7217621b490649074baa187a164716440b17461b7217621a6b061b0b4a0b490649074ba71baa087a164705260527532a132703240b1b781a3b0b4906490b960b460b72071203210a3b8738580b3805365b26052753265b1a2b1a0b140b1a861b351b251b051325021505310
private theorem box23072_13_gram63_checked : box23072_13_gram63.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram63_run (by decide +kernel)

def box23072_13_gram61 : Tree 12 := .split 13 0xb49074baa16486b1406161b0b4906490b460b96061b5b781b051 0 5 (192848810022344) box23072_13_gram62 box23072_13_gram63
private theorem box23072_13_gram61_checked : box23072_13_gram61.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram61_run box23072_13_gram61_left_eq box23072_13_gram61_right_eq box23072_13_gram62_checked box23072_13_gram63_checked

private def box23072_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram60_right.bind (run row23072Orientation.signs 32 0x74baa187a1647164605265b174614061762161b0b490649074ba7164605265b1a86174614061762161b0b49074baa16471644061b490649074ba605265b186717461406161b0b4906490b96061b5b781b051))).map Grid.toRows)
private def box23072_13_gram64_run0 : Option (Grid 12) := box23072_13_gram64_run0Rows.map Grid.ofRows
private theorem box23072_13_gram64_run0_eq : (box23072_13_gram60_right.bind (run row23072Orientation.signs 32 0x74baa187a1647164605265b174614061762161b0b490649074ba7164605265b1a86174614061762161b0b49074baa16471644061b490649074ba605265b186717461406161b0b4906490b96061b5b781b051)) = box23072_13_gram64_run0 := by decide +kernel

private def box23072_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram64_run0.bind (run row23072Orientation.signs 9 0x74baa187a1647164605265b1746140617621))).map Grid.toRows)
private def box23072_13_gram64_run32 : Option (Grid 12) := box23072_13_gram64_run32Rows.map Grid.ofRows
private theorem box23072_13_gram64_run32_eq : (box23072_13_gram64_run0.bind (run row23072Orientation.signs 9 0x74baa187a1647164605265b1746140617621)) = box23072_13_gram64_run32 := by decide +kernel

private theorem box23072_13_gram64_run : box23072_13_gram60_right.bind (run row23072Orientation.signs 41 0x74baa187a1647164605265b174614061762161b0b490649074ba7164605265b1a86174614061762161b0b49074baa16471644061b490649074ba605265b186717461406161b0b4906490b96061b5b781b051) = box23072_13_gram64_run32 :=
  run_from_eq row23072Orientation.signs 32 9 0x74baa187a1647164605265b174614061762161b0b490649074ba7164605265b1a86174614061762161b0b49074baa16471644061b490649074ba605265b186717461406161b0b4906490b96061b5b781b051 box23072_13_gram64_run0_eq (box23072_13_gram64_run32_eq)

private def box23072_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram64_run32 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box23072_13_gram64_left : Option (Grid 12) := box23072_13_gram64_leftRows.map Grid.ofRows
private theorem box23072_13_gram64_left_eq : splitChild? row23072Orientation.signs box23072_13_gram64_run32 0 0 0 5 (192848810022344) false = box23072_13_gram64_left := by decide +kernel

private def box23072_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram64_run32 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box23072_13_gram64_right : Option (Grid 12) := box23072_13_gram64_rightRows.map Grid.ofRows
private theorem box23072_13_gram64_right_eq : splitChild? row23072Orientation.signs box23072_13_gram64_run32 0 0 0 5 (192848810022344) true = box23072_13_gram64_right := by decide +kernel

private def box23072_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram64_left.bind (run row23072Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a6b7a4a1647461b7217621a6b061b0b4a0b4906490b96071207164a072605265b1a2b1a0b17461a2614061b251b051762161b064902150))).map Grid.toRows)
private def box23072_13_gram65_run0 : Option (Grid 12) := box23072_13_gram65_run0Rows.map Grid.ofRows
private theorem box23072_13_gram65_run0_eq : (box23072_13_gram64_left.bind (run row23072Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a6b7a4a1647461b7217621a6b061b0b4a0b4906490b96071207164a072605265b1a2b1a0b17461a2614061b251b051762161b064902150)) = box23072_13_gram65_run0 := by decide +kernel

private def box23072_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram65_run0.bind (run row23072Orientation.signs 2 0xa072a2b1))).map Grid.toRows)
private def box23072_13_gram65_run32 : Option (Grid 12) := box23072_13_gram65_run32Rows.map Grid.ofRows
private theorem box23072_13_gram65_run32_eq : (box23072_13_gram65_run0.bind (run row23072Orientation.signs 2 0xa072a2b1)) = box23072_13_gram65_run32 := by decide +kernel

private theorem box23072_13_gram65_run : box23072_13_gram64_left.bind (run row23072Orientation.signs 34 0xa072a2b1a0b1a27171baa18771a6b7a4a1647461b7217621a6b061b0b4a0b4906490b96071207164a072605265b1a2b1a0b17461a2614061b251b051762161b064902150) = box23072_13_gram65_run32 :=
  run_from_eq row23072Orientation.signs 32 2 0xa072a2b1a0b1a27171baa18771a6b7a4a1647461b7217621a6b061b0b4a0b4906490b96071207164a072605265b1a2b1a0b17461a2614061b251b051762161b064902150 box23072_13_gram65_run0_eq (box23072_13_gram65_run32_eq)

def box23072_13_gram65 : Tree 12 := .close 34 0xa072a2b1a0b1a27171baa18771a6b7a4a1647461b7217621a6b061b0b4a0b4906490b96071207164a072605265b1a2b1a0b17461a2614061b251b051762161b064902150
private theorem box23072_13_gram65_checked : box23072_13_gram65.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram65_run (by decide +kernel)

private def box23072_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram64_right.bind (run row23072Orientation.signs 19 0x764174bab72171bab7a4a1647461b7217621b4906490b960b46071207164b251b05176212150))).map Grid.toRows)
private def box23072_13_gram66_run0 : Option (Grid 12) := box23072_13_gram66_run0Rows.map Grid.ofRows
private theorem box23072_13_gram66_run0_eq : (box23072_13_gram64_right.bind (run row23072Orientation.signs 19 0x764174bab72171bab7a4a1647461b7217621b4906490b960b46071207164b251b05176212150)) = box23072_13_gram66_run0 := by decide +kernel

private theorem box23072_13_gram66_run : box23072_13_gram64_right.bind (run row23072Orientation.signs 19 0x764174bab72171bab7a4a1647461b7217621b4906490b960b46071207164b251b05176212150) = box23072_13_gram66_run0 :=
  box23072_13_gram66_run0_eq

def box23072_13_gram66 : Tree 12 := .close 19 0x764174bab72171bab7a4a1647461b7217621b4906490b960b46071207164b251b05176212150
private theorem box23072_13_gram66_checked : box23072_13_gram66.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram66_run (by decide +kernel)

def box23072_13_gram64 : Tree 12 := .split 41 0x74baa187a1647164605265b174614061762161b0b490649074ba7164605265b1a86174614061762161b0b49074baa16471644061b490649074ba605265b186717461406161b0b4906490b96061b5b781b051 0 5 (192848810022344) box23072_13_gram65 box23072_13_gram66
private theorem box23072_13_gram64_checked : box23072_13_gram64.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram60_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram64_run box23072_13_gram64_left_eq box23072_13_gram64_right_eq box23072_13_gram65_checked box23072_13_gram66_checked

def box23072_13_gram60 : Tree 12 := .split 9 0x7120a064705376a260527032325021505310 1 11 (109739690435160) box23072_13_gram61 box23072_13_gram64
theorem box23072_13_gram60_checked : box23072_13_gram60.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram60_run box23072_13_gram60_left_eq box23072_13_gram60_right_eq box23072_13_gram61_checked box23072_13_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
