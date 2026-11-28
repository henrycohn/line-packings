module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

/-! # Gram checks for row 27970 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram49_right.bind (run row27970Orientation.signs 2 0x98b3b093))).map Grid.toRows)
private def box27970_14_gram65_run0 : Option (Grid 12) := box27970_14_gram65_run0Rows.map Grid.ofRows
private theorem box27970_14_gram65_run0_eq : (box27970_14_gram49_right.bind (run row27970Orientation.signs 2 0x98b3b093)) = box27970_14_gram65_run0 := by decide +kernel

private theorem box27970_14_gram65_run : box27970_14_gram49_right.bind (run row27970Orientation.signs 2 0x98b3b093) = box27970_14_gram65_run0 :=
  box27970_14_gram65_run0_eq

private def box27970_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram65_run0 0 0 1 11 (50056480677171) false).map Grid.toRows)
private def box27970_14_gram65_left : Option (Grid 12) := box27970_14_gram65_leftRows.map Grid.ofRows
private theorem box27970_14_gram65_left_eq : splitChild? row27970Orientation.signs box27970_14_gram65_run0 0 0 1 11 (50056480677171) false = box27970_14_gram65_left := by decide +kernel

private def box27970_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram65_run0 0 0 1 11 (50056480677171) true).map Grid.toRows)
private def box27970_14_gram65_right : Option (Grid 12) := box27970_14_gram65_rightRows.map Grid.ofRows
private theorem box27970_14_gram65_right_eq : splitChild? row27970Orientation.signs box27970_14_gram65_run0 0 0 1 11 (50056480677171) true = box27970_14_gram65_right := by decide +kernel

private def box27970_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram65_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451))).map Grid.toRows)
private def box27970_14_gram66_run0 : Option (Grid 12) := box27970_14_gram66_run0Rows.map Grid.ofRows
private theorem box27970_14_gram66_run0_eq : (box27970_14_gram65_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451)) = box27970_14_gram66_run0 := by decide +kernel

private theorem box27970_14_gram66_run : box27970_14_gram65_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451) = box27970_14_gram66_run0 :=
  box27970_14_gram66_run0_eq

private def box27970_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram66_run0 0 0 3 11 (-85200568347397) false).map Grid.toRows)
private def box27970_14_gram66_left : Option (Grid 12) := box27970_14_gram66_leftRows.map Grid.ofRows
private theorem box27970_14_gram66_left_eq : splitChild? row27970Orientation.signs box27970_14_gram66_run0 0 0 3 11 (-85200568347397) false = box27970_14_gram66_left := by decide +kernel

private def box27970_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram66_run0 0 0 3 11 (-85200568347397) true).map Grid.toRows)
private def box27970_14_gram66_right : Option (Grid 12) := box27970_14_gram66_rightRows.map Grid.ofRows
private theorem box27970_14_gram66_right_eq : splitChild? row27970Orientation.signs box27970_14_gram66_run0 0 0 3 11 (-85200568347397) true = box27970_14_gram66_right := by decide +kernel

private def box27970_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram66_left.bind (run row27970Orientation.signs 7 0xb271b21061b8819398b391b3b031))).map Grid.toRows)
private def box27970_14_gram67_run0 : Option (Grid 12) := box27970_14_gram67_run0Rows.map Grid.ofRows
private theorem box27970_14_gram67_run0_eq : (box27970_14_gram66_left.bind (run row27970Orientation.signs 7 0xb271b21061b8819398b391b3b031)) = box27970_14_gram67_run0 := by decide +kernel

private theorem box27970_14_gram67_run : box27970_14_gram66_left.bind (run row27970Orientation.signs 7 0xb271b21061b8819398b391b3b031) = box27970_14_gram67_run0 :=
  box27970_14_gram67_run0_eq

private def box27970_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram67_run0 0 0 1 11 (39417421467940) false).map Grid.toRows)
private def box27970_14_gram67_left : Option (Grid 12) := box27970_14_gram67_leftRows.map Grid.ofRows
private theorem box27970_14_gram67_left_eq : splitChild? row27970Orientation.signs box27970_14_gram67_run0 0 0 1 11 (39417421467940) false = box27970_14_gram67_left := by decide +kernel

private def box27970_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram67_run0 0 0 1 11 (39417421467940) true).map Grid.toRows)
private def box27970_14_gram67_right : Option (Grid 12) := box27970_14_gram67_rightRows.map Grid.ofRows
private theorem box27970_14_gram67_right_eq : splitChild? row27970Orientation.signs box27970_14_gram67_run0 0 0 1 11 (39417421467940) true = box27970_14_gram67_right := by decide +kernel

private def box27970_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram67_left.bind (run row27970Orientation.signs 32 0x32b6b263637232b17681b261762161b021b0b210321063b961b396836372607276b173b132b170b1b7817681b26161b021b0b210321063b973b896b471b494b3b45353b143b1b781b271b451b03121b0))).map Grid.toRows)
private def box27970_14_gram68_run0 : Option (Grid 12) := box27970_14_gram68_run0Rows.map Grid.ofRows
private theorem box27970_14_gram68_run0_eq : (box27970_14_gram67_left.bind (run row27970Orientation.signs 32 0x32b6b263637232b17681b261762161b021b0b210321063b961b396836372607276b173b132b170b1b7817681b26161b021b0b210321063b973b896b471b494b3b45353b143b1b781b271b451b03121b0)) = box27970_14_gram68_run0 := by decide +kernel

private def box27970_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram68_run0.bind (run row27970Orientation.signs 8 0x32b6b263637232b17681b261762161b0))).map Grid.toRows)
private def box27970_14_gram68_run32 : Option (Grid 12) := box27970_14_gram68_run32Rows.map Grid.ofRows
private theorem box27970_14_gram68_run32_eq : (box27970_14_gram68_run0.bind (run row27970Orientation.signs 8 0x32b6b263637232b17681b261762161b0)) = box27970_14_gram68_run32 := by decide +kernel

private theorem box27970_14_gram68_run : box27970_14_gram67_left.bind (run row27970Orientation.signs 40 0x32b6b263637232b17681b261762161b021b0b210321063b961b396836372607276b173b132b170b1b7817681b26161b021b0b210321063b973b896b471b494b3b45353b143b1b781b271b451b03121b0) = box27970_14_gram68_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x32b6b263637232b17681b261762161b021b0b210321063b961b396836372607276b173b132b170b1b7817681b26161b021b0b210321063b973b896b471b494b3b45353b143b1b781b271b451b03121b0 box27970_14_gram68_run0_eq (box27970_14_gram68_run32_eq)

def box27970_14_gram68 : Tree 12 := .close 40 0x32b6b263637232b17681b261762161b021b0b210321063b961b396836372607276b173b132b170b1b7817681b26161b021b0b210321063b973b896b471b494b3b45353b143b1b781b271b451b03121b0
private theorem box27970_14_gram68_checked : box27970_14_gram68.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram68_run (by decide +kernel)

private def box27970_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram67_right.bind (run row27970Orientation.signs 32 0x7362763232b17681b261762161b021306320321063b960a932b6a0b671b461b381939683ba43a0436372607276b173b132b170b1b7817681b2614051ba41903161b021b0b210321063b973b861b8a395a09596b471b4a05495b394b391b353b143b150b140b1b781b2818271b451b03121b0))).map Grid.toRows)
private def box27970_14_gram69_run0 : Option (Grid 12) := box27970_14_gram69_run0Rows.map Grid.ofRows
private theorem box27970_14_gram69_run0_eq : (box27970_14_gram67_right.bind (run row27970Orientation.signs 32 0x7362763232b17681b261762161b021306320321063b960a932b6a0b671b461b381939683ba43a0436372607276b173b132b170b1b7817681b2614051ba41903161b021b0b210321063b973b861b8a395a09596b471b4a05495b394b391b353b143b150b140b1b781b2818271b451b03121b0)) = box27970_14_gram69_run0 := by decide +kernel

private def box27970_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram69_run0.bind (run row27970Orientation.signs 25 0x7362763232b17681b261762161b021306320321063b960a932b6a0b671b461b381939683ba43a0436372607276b173b132b1))).map Grid.toRows)
private def box27970_14_gram69_run32 : Option (Grid 12) := box27970_14_gram69_run32Rows.map Grid.ofRows
private theorem box27970_14_gram69_run32_eq : (box27970_14_gram69_run0.bind (run row27970Orientation.signs 25 0x7362763232b17681b261762161b021306320321063b960a932b6a0b671b461b381939683ba43a0436372607276b173b132b1)) = box27970_14_gram69_run32 := by decide +kernel

private theorem box27970_14_gram69_run : box27970_14_gram67_right.bind (run row27970Orientation.signs 57 0x7362763232b17681b261762161b021306320321063b960a932b6a0b671b461b381939683ba43a0436372607276b173b132b170b1b7817681b2614051ba41903161b021b0b210321063b973b861b8a395a09596b471b4a05495b394b391b353b143b150b140b1b781b2818271b451b03121b0) = box27970_14_gram69_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0x7362763232b17681b261762161b021306320321063b960a932b6a0b671b461b381939683ba43a0436372607276b173b132b170b1b7817681b2614051ba41903161b021b0b210321063b973b861b8a395a09596b471b4a05495b394b391b353b143b150b140b1b781b2818271b451b03121b0 box27970_14_gram69_run0_eq (box27970_14_gram69_run32_eq)

def box27970_14_gram69 : Tree 12 := .close 57 0x7362763232b17681b261762161b021306320321063b960a932b6a0b671b461b381939683ba43a0436372607276b173b132b170b1b7817681b2614051ba41903161b021b0b210321063b973b861b8a395a09596b471b4a05495b394b391b353b143b150b140b1b781b2818271b451b03121b0
private theorem box27970_14_gram69_checked : box27970_14_gram69.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram69_run (by decide +kernel)

def box27970_14_gram67 : Tree 12 := .split 7 0xb271b21061b8819398b391b3b031 1 11 (39417421467940) box27970_14_gram68 box27970_14_gram69
private theorem box27970_14_gram67_checked : box27970_14_gram67.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram67_run box27970_14_gram67_left_eq box27970_14_gram67_right_eq box27970_14_gram68_checked box27970_14_gram69_checked

private def box27970_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram66_right.bind (run row27970Orientation.signs 19 0xb27121b0b21071b4b781b27121b0b21071b4b781b27121b061b38193b45343b163b891b3b031))).map Grid.toRows)
private def box27970_14_gram70_run0 : Option (Grid 12) := box27970_14_gram70_run0Rows.map Grid.ofRows
private theorem box27970_14_gram70_run0_eq : (box27970_14_gram66_right.bind (run row27970Orientation.signs 19 0xb27121b0b21071b4b781b27121b0b21071b4b781b27121b061b38193b45343b163b891b3b031)) = box27970_14_gram70_run0 := by decide +kernel

private theorem box27970_14_gram70_run : box27970_14_gram66_right.bind (run row27970Orientation.signs 19 0xb27121b0b21071b4b781b27121b0b21071b4b781b27121b061b38193b45343b163b891b3b031) = box27970_14_gram70_run0 :=
  box27970_14_gram70_run0_eq

private def box27970_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram70_run0 0 0 1 11 (39417421467940) false).map Grid.toRows)
private def box27970_14_gram70_left : Option (Grid 12) := box27970_14_gram70_leftRows.map Grid.ofRows
private theorem box27970_14_gram70_left_eq : splitChild? row27970Orientation.signs box27970_14_gram70_run0 0 0 1 11 (39417421467940) false = box27970_14_gram70_left := by decide +kernel

private def box27970_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram70_run0 0 0 1 11 (39417421467940) true).map Grid.toRows)
private def box27970_14_gram70_right : Option (Grid 12) := box27970_14_gram70_rightRows.map Grid.ofRows
private theorem box27970_14_gram70_right_eq : splitChild? row27970Orientation.signs box27970_14_gram70_run0 0 0 1 11 (39417421467940) true = box27970_14_gram70_right := by decide +kernel

private def box27970_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram70_left.bind (run row27970Orientation.signs 26 0x312032b6637273b132b1b7817681b261762161b02130b210321071b4b45360b276b153b143b132b1b781b271b451b03121b0b210))).map Grid.toRows)
private def box27970_14_gram71_run0 : Option (Grid 12) := box27970_14_gram71_run0Rows.map Grid.ofRows
private theorem box27970_14_gram71_run0_eq : (box27970_14_gram70_left.bind (run row27970Orientation.signs 26 0x312032b6637273b132b1b7817681b261762161b02130b210321071b4b45360b276b153b143b132b1b781b271b451b03121b0b210)) = box27970_14_gram71_run0 := by decide +kernel

private theorem box27970_14_gram71_run : box27970_14_gram70_left.bind (run row27970Orientation.signs 26 0x312032b6637273b132b1b7817681b261762161b02130b210321071b4b45360b276b153b143b132b1b781b271b451b03121b0b210) = box27970_14_gram71_run0 :=
  box27970_14_gram71_run0_eq

def box27970_14_gram71 : Tree 12 := .close 26 0x312032b6637273b132b1b7817681b261762161b02130b210321071b4b45360b276b153b143b132b1b781b271b451b03121b0b210
private theorem box27970_14_gram71_checked : box27970_14_gram71.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram70_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram71_run (by decide +kernel)

private def box27970_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram70_right.bind (run row27970Orientation.signs 32 0x628186718271826176212130321061b832b671b461b38193637273b132b1b7817681b261762161b021b0b210321073b861b871b491b376b1b781b271b451b03121b0))).map Grid.toRows)
private def box27970_14_gram72_run0 : Option (Grid 12) := box27970_14_gram72_run0Rows.map Grid.ofRows
private theorem box27970_14_gram72_run0_eq : (box27970_14_gram70_right.bind (run row27970Orientation.signs 32 0x628186718271826176212130321061b832b671b461b38193637273b132b1b7817681b261762161b021b0b210321073b861b871b491b376b1b781b271b451b03121b0)) = box27970_14_gram72_run0 := by decide +kernel

private def box27970_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram72_run0.bind (run row27970Orientation.signs 1 0x6281))).map Grid.toRows)
private def box27970_14_gram72_run32 : Option (Grid 12) := box27970_14_gram72_run32Rows.map Grid.ofRows
private theorem box27970_14_gram72_run32_eq : (box27970_14_gram72_run0.bind (run row27970Orientation.signs 1 0x6281)) = box27970_14_gram72_run32 := by decide +kernel

private theorem box27970_14_gram72_run : box27970_14_gram70_right.bind (run row27970Orientation.signs 33 0x628186718271826176212130321061b832b671b461b38193637273b132b1b7817681b261762161b021b0b210321073b861b871b491b376b1b781b271b451b03121b0) = box27970_14_gram72_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0x628186718271826176212130321061b832b671b461b38193637273b132b1b7817681b261762161b021b0b210321073b861b871b491b376b1b781b271b451b03121b0 box27970_14_gram72_run0_eq (box27970_14_gram72_run32_eq)

def box27970_14_gram72 : Tree 12 := .close 33 0x628186718271826176212130321061b832b671b461b38193637273b132b1b7817681b261762161b021b0b210321073b861b871b491b376b1b781b271b451b03121b0
private theorem box27970_14_gram72_checked : box27970_14_gram72.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram72_run (by decide +kernel)

def box27970_14_gram70 : Tree 12 := .split 19 0xb27121b0b21071b4b781b27121b0b21071b4b781b27121b061b38193b45343b163b891b3b031 1 11 (39417421467940) box27970_14_gram71 box27970_14_gram72
private theorem box27970_14_gram70_checked : box27970_14_gram70.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram70_run box27970_14_gram70_left_eq box27970_14_gram70_right_eq box27970_14_gram71_checked box27970_14_gram72_checked

def box27970_14_gram66 : Tree 12 := .split 5 0x437191b873b1b781b451 3 11 (-85200568347397) box27970_14_gram67 box27970_14_gram70
private theorem box27970_14_gram66_checked : box27970_14_gram66.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram66_run box27970_14_gram66_left_eq box27970_14_gram66_right_eq box27970_14_gram67_checked box27970_14_gram70_checked

private def box27970_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram65_right.bind (run row27970Orientation.signs 4 0x91b875b481b3b451))).map Grid.toRows)
private def box27970_14_gram73_run0 : Option (Grid 12) := box27970_14_gram73_run0Rows.map Grid.ofRows
private theorem box27970_14_gram73_run0_eq : (box27970_14_gram65_right.bind (run row27970Orientation.signs 4 0x91b875b481b3b451)) = box27970_14_gram73_run0 := by decide +kernel

private theorem box27970_14_gram73_run : box27970_14_gram65_right.bind (run row27970Orientation.signs 4 0x91b875b481b3b451) = box27970_14_gram73_run0 :=
  box27970_14_gram73_run0_eq

private def box27970_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram73_run0 0 0 3 11 (-85200568347397) false).map Grid.toRows)
private def box27970_14_gram73_left : Option (Grid 12) := box27970_14_gram73_leftRows.map Grid.ofRows
private theorem box27970_14_gram73_left_eq : splitChild? row27970Orientation.signs box27970_14_gram73_run0 0 0 3 11 (-85200568347397) false = box27970_14_gram73_left := by decide +kernel

private def box27970_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram73_run0 0 0 3 11 (-85200568347397) true).map Grid.toRows)
private def box27970_14_gram73_right : Option (Grid 12) := box27970_14_gram73_rightRows.map Grid.ofRows
private theorem box27970_14_gram73_right_eq : splitChild? row27970Orientation.signs box27970_14_gram73_run0 0 0 3 11 (-85200568347397) true = box27970_14_gram73_right := by decide +kernel

private def box27970_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram73_left.bind (run row27970Orientation.signs 32 0x73b871b4b781b28121b071b4b781b28171b4b78171b4b78121b071b4b781b28171b4b78121b061b8b2748193a093b78182719031a39598b395b391b353b1b031))).map Grid.toRows)
private def box27970_14_gram74_run0 : Option (Grid 12) := box27970_14_gram74_run0Rows.map Grid.ofRows
private theorem box27970_14_gram74_run0_eq : (box27970_14_gram73_left.bind (run row27970Orientation.signs 32 0x73b871b4b781b28121b071b4b781b28171b4b78171b4b78121b071b4b781b28171b4b78121b061b8b2748193a093b78182719031a39598b395b391b353b1b031)) = box27970_14_gram74_run0 := by decide +kernel

private theorem box27970_14_gram74_run : box27970_14_gram73_left.bind (run row27970Orientation.signs 32 0x73b871b4b781b28121b071b4b781b28171b4b78171b4b78121b071b4b781b28171b4b78121b061b8b2748193a093b78182719031a39598b395b391b353b1b031) = box27970_14_gram74_run0 :=
  box27970_14_gram74_run0_eq

private def box27970_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram74_run0 0 0 1 11 (60695539886401) false).map Grid.toRows)
private def box27970_14_gram74_left : Option (Grid 12) := box27970_14_gram74_leftRows.map Grid.ofRows
private theorem box27970_14_gram74_left_eq : splitChild? row27970Orientation.signs box27970_14_gram74_run0 0 0 1 11 (60695539886401) false = box27970_14_gram74_left := by decide +kernel

private def box27970_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram74_run0 0 0 1 11 (60695539886401) true).map Grid.toRows)
private def box27970_14_gram74_right : Option (Grid 12) := box27970_14_gram74_rightRows.map Grid.ofRows
private theorem box27970_14_gram74_right_eq : splitChild? row27970Orientation.signs box27970_14_gram74_run0 0 0 1 11 (60695539886401) true = box27970_14_gram74_right := by decide +kernel

private def box27970_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram74_left.bind (run row27970Orientation.signs 32 0x972192a0a2302130a3203210a3b932b997b8a2b692b6a0b6b2a696839283a253ba43a543a0436372607273b132b170b160b1b781768182715271b2619031762152b061b021b0b2103210a3b963b9a09596b471b494b391b3ba4376b175b153b143b160b150b140b1b781b281b451b03161b021b0b210))).map Grid.toRows)
private def box27970_14_gram75_run0 : Option (Grid 12) := box27970_14_gram75_run0Rows.map Grid.ofRows
private theorem box27970_14_gram75_run0_eq : (box27970_14_gram74_left.bind (run row27970Orientation.signs 32 0x972192a0a2302130a3203210a3b932b997b8a2b692b6a0b6b2a696839283a253ba43a543a0436372607273b132b170b160b1b781768182715271b2619031762152b061b021b0b2103210a3b963b9a09596b471b494b391b3ba4376b175b153b143b160b150b140b1b781b281b451b03161b021b0b210)) = box27970_14_gram75_run0 := by decide +kernel

private def box27970_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram75_run0.bind (run row27970Orientation.signs 27 0x972192a0a2302130a3203210a3b932b997b8a2b692b6a0b6b2a696839283a253ba43a543a0436372607273b132b170b160b1b7817681))).map Grid.toRows)
private def box27970_14_gram75_run32 : Option (Grid 12) := box27970_14_gram75_run32Rows.map Grid.ofRows
private theorem box27970_14_gram75_run32_eq : (box27970_14_gram75_run0.bind (run row27970Orientation.signs 27 0x972192a0a2302130a3203210a3b932b997b8a2b692b6a0b6b2a696839283a253ba43a543a0436372607273b132b170b160b1b7817681)) = box27970_14_gram75_run32 := by decide +kernel

private theorem box27970_14_gram75_run : box27970_14_gram74_left.bind (run row27970Orientation.signs 59 0x972192a0a2302130a3203210a3b932b997b8a2b692b6a0b6b2a696839283a253ba43a543a0436372607273b132b170b160b1b781768182715271b2619031762152b061b021b0b2103210a3b963b9a09596b471b494b391b3ba4376b175b153b143b160b150b140b1b781b281b451b03161b021b0b210) = box27970_14_gram75_run32 :=
  run_from_eq row27970Orientation.signs 32 27 0x972192a0a2302130a3203210a3b932b997b8a2b692b6a0b6b2a696839283a253ba43a543a0436372607273b132b170b160b1b781768182715271b2619031762152b061b021b0b2103210a3b963b9a09596b471b494b391b3ba4376b175b153b143b160b150b140b1b781b281b451b03161b021b0b210 box27970_14_gram75_run0_eq (box27970_14_gram75_run32_eq)

def box27970_14_gram75 : Tree 12 := .close 59 0x972192a0a2302130a3203210a3b932b997b8a2b692b6a0b6b2a696839283a253ba43a543a0436372607273b132b170b160b1b781768182715271b2619031762152b061b021b0b2103210a3b963b9a09596b471b494b391b3ba4376b175b153b143b160b150b140b1b781b281b451b03161b021b0b210
private theorem box27970_14_gram75_checked : box27970_14_gram75.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram75_run (by decide +kernel)

private def box27970_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram74_right.bind (run row27970Orientation.signs 24 0xa53252b132b152b021b03210a3b9a2b6b2a6a253ba4352b021b0b21052103210a3b9ba4353b143b150b1b281b451b031))).map Grid.toRows)
private def box27970_14_gram76_run0 : Option (Grid 12) := box27970_14_gram76_run0Rows.map Grid.ofRows
private theorem box27970_14_gram76_run0_eq : (box27970_14_gram74_right.bind (run row27970Orientation.signs 24 0xa53252b132b152b021b03210a3b9a2b6b2a6a253ba4352b021b0b21052103210a3b9ba4353b143b150b1b281b451b031)) = box27970_14_gram76_run0 := by decide +kernel

private theorem box27970_14_gram76_run : box27970_14_gram74_right.bind (run row27970Orientation.signs 24 0xa53252b132b152b021b03210a3b9a2b6b2a6a253ba4352b021b0b21052103210a3b9ba4353b143b150b1b281b451b031) = box27970_14_gram76_run0 :=
  box27970_14_gram76_run0_eq

def box27970_14_gram76 : Tree 12 := .close 24 0xa53252b132b152b021b03210a3b9a2b6b2a6a253ba4352b021b0b21052103210a3b9ba4353b143b150b1b281b451b031
private theorem box27970_14_gram76_checked : box27970_14_gram76.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram76_run (by decide +kernel)

def box27970_14_gram74 : Tree 12 := .split 32 0x73b871b4b781b28121b071b4b781b28171b4b78171b4b78121b071b4b781b28171b4b78121b061b8b2748193a093b78182719031a39598b395b391b353b1b031 1 11 (60695539886401) box27970_14_gram75 box27970_14_gram76
private theorem box27970_14_gram74_checked : box27970_14_gram74.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram74_run box27970_14_gram74_left_eq box27970_14_gram74_right_eq box27970_14_gram75_checked box27970_14_gram76_checked

private def box27970_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram73_right.bind (run row27970Orientation.signs 11 0x61b8b274819342b1b781b210a39595b391b353b1b031))).map Grid.toRows)
private def box27970_14_gram77_run0 : Option (Grid 12) := box27970_14_gram77_run0Rows.map Grid.ofRows
private theorem box27970_14_gram77_run0_eq : (box27970_14_gram73_right.bind (run row27970Orientation.signs 11 0x61b8b274819342b1b781b210a39595b391b353b1b031)) = box27970_14_gram77_run0 := by decide +kernel

private theorem box27970_14_gram77_run : box27970_14_gram73_right.bind (run row27970Orientation.signs 11 0x61b8b274819342b1b781b210a39595b391b353b1b031) = box27970_14_gram77_run0 :=
  box27970_14_gram77_run0_eq

private def box27970_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram77_run0 0 0 1 11 (60695539886401) false).map Grid.toRows)
private def box27970_14_gram77_left : Option (Grid 12) := box27970_14_gram77_leftRows.map Grid.ofRows
private theorem box27970_14_gram77_left_eq : splitChild? row27970Orientation.signs box27970_14_gram77_run0 0 0 1 11 (60695539886401) false = box27970_14_gram77_left := by decide +kernel

private def box27970_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram77_run0 0 0 1 11 (60695539886401) true).map Grid.toRows)
private def box27970_14_gram77_right : Option (Grid 12) := box27970_14_gram77_rightRows.map Grid.ofRows
private theorem box27970_14_gram77_right_eq : splitChild? row27970Orientation.signs box27970_14_gram77_run0 0 0 1 11 (60695539886401) true = box27970_14_gram77_right := by decide +kernel

private def box27970_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram77_left.bind (run row27970Orientation.signs 32 0xa52052a9a2b692b6a0b652b39283ba43a04360b232b160b18271b2614051ba4152b061b021b0b2103210a3b9a195a09571b4b274a05495b391b3ba4353b143b142b150b140b1b781b2818271b451b03121b0b210))).map Grid.toRows)
private def box27970_14_gram78_run0 : Option (Grid 12) := box27970_14_gram78_run0Rows.map Grid.ofRows
private theorem box27970_14_gram78_run0_eq : (box27970_14_gram77_left.bind (run row27970Orientation.signs 32 0xa52052a9a2b692b6a0b652b39283ba43a04360b232b160b18271b2614051ba4152b061b021b0b2103210a3b9a195a09571b4b274a05495b391b3ba4353b143b142b150b140b1b781b2818271b451b03121b0b210)) = box27970_14_gram78_run0 := by decide +kernel

private def box27970_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram78_run0.bind (run row27970Orientation.signs 10 0xa52052a9a2b692b6a0b652b39283ba43a04360b2))).map Grid.toRows)
private def box27970_14_gram78_run32 : Option (Grid 12) := box27970_14_gram78_run32Rows.map Grid.ofRows
private theorem box27970_14_gram78_run32_eq : (box27970_14_gram78_run0.bind (run row27970Orientation.signs 10 0xa52052a9a2b692b6a0b652b39283ba43a04360b2)) = box27970_14_gram78_run32 := by decide +kernel

private theorem box27970_14_gram78_run : box27970_14_gram77_left.bind (run row27970Orientation.signs 42 0xa52052a9a2b692b6a0b652b39283ba43a04360b232b160b18271b2614051ba4152b061b021b0b2103210a3b9a195a09571b4b274a05495b391b3ba4353b143b142b150b140b1b781b2818271b451b03121b0b210) = box27970_14_gram78_run32 :=
  run_from_eq row27970Orientation.signs 32 10 0xa52052a9a2b692b6a0b652b39283ba43a04360b232b160b18271b2614051ba4152b061b021b0b2103210a3b9a195a09571b4b274a05495b391b3ba4353b143b142b150b140b1b781b2818271b451b03121b0b210 box27970_14_gram78_run0_eq (box27970_14_gram78_run32_eq)

def box27970_14_gram78 : Tree 12 := .close 42 0xa52052a9a2b692b6a0b652b39283ba43a04360b232b160b18271b2614051ba4152b061b021b0b2103210a3b9a195a09571b4b274a05495b391b3ba4353b143b142b150b140b1b781b2818271b451b03121b0b210
private theorem box27970_14_gram78_checked : box27970_14_gram78.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram78_run (by decide +kernel)

private def box27970_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram77_right.bind (run row27970Orientation.signs 28 0xb1a4a184ba93a893a193a143a35252b1b26152b061b021b0b2103210a3b961b8a2b6b274ba4384b153b143b142b150b1b781b451b03121b0))).map Grid.toRows)
private def box27970_14_gram79_run0 : Option (Grid 12) := box27970_14_gram79_run0Rows.map Grid.ofRows
private theorem box27970_14_gram79_run0_eq : (box27970_14_gram77_right.bind (run row27970Orientation.signs 28 0xb1a4a184ba93a893a193a143a35252b1b26152b061b021b0b2103210a3b961b8a2b6b274ba4384b153b143b142b150b1b781b451b03121b0)) = box27970_14_gram79_run0 := by decide +kernel

private theorem box27970_14_gram79_run : box27970_14_gram77_right.bind (run row27970Orientation.signs 28 0xb1a4a184ba93a893a193a143a35252b1b26152b061b021b0b2103210a3b961b8a2b6b274ba4384b153b143b142b150b1b781b451b03121b0) = box27970_14_gram79_run0 :=
  box27970_14_gram79_run0_eq

def box27970_14_gram79 : Tree 12 := .close 28 0xb1a4a184ba93a893a193a143a35252b1b26152b061b021b0b2103210a3b961b8a2b6b274ba4384b153b143b142b150b1b781b451b03121b0
private theorem box27970_14_gram79_checked : box27970_14_gram79.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram79_run (by decide +kernel)

def box27970_14_gram77 : Tree 12 := .split 11 0x61b8b274819342b1b781b210a39595b391b353b1b031 1 11 (60695539886401) box27970_14_gram78 box27970_14_gram79
private theorem box27970_14_gram77_checked : box27970_14_gram77.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram77_run box27970_14_gram77_left_eq box27970_14_gram77_right_eq box27970_14_gram78_checked box27970_14_gram79_checked

def box27970_14_gram73 : Tree 12 := .split 4 0x91b875b481b3b451 3 11 (-85200568347397) box27970_14_gram74 box27970_14_gram77
private theorem box27970_14_gram73_checked : box27970_14_gram73.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram73_run box27970_14_gram73_left_eq box27970_14_gram73_right_eq box27970_14_gram74_checked box27970_14_gram77_checked

def box27970_14_gram65 : Tree 12 := .split 2 0x98b3b093 1 11 (50056480677171) box27970_14_gram66 box27970_14_gram73
theorem box27970_14_gram65_checked : box27970_14_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram65_run box27970_14_gram65_left_eq box27970_14_gram65_right_eq box27970_14_gram66_checked box27970_14_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
