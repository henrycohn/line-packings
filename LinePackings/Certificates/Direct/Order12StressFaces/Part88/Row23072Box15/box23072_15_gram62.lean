module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

/-! # Gram checks for row 23072 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram61_left.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_15_gram62_run0 : Option (Grid 12) := box23072_15_gram62_run0Rows.map Grid.ofRows
private theorem box23072_15_gram62_run0_eq : (box23072_15_gram61_left.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_15_gram62_run0 := by decide +kernel

private theorem box23072_15_gram62_run : box23072_15_gram61_left.bind (run row23072Orientation.signs 1 0x61b5) = box23072_15_gram62_run0 :=
  box23072_15_gram62_run0_eq

private def box23072_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram62_run0 0 0 0 5 (198955038082296) false).map Grid.toRows)
private def box23072_15_gram62_left : Option (Grid 12) := box23072_15_gram62_leftRows.map Grid.ofRows
private theorem box23072_15_gram62_left_eq : splitChild? row23072Orientation.signs box23072_15_gram62_run0 0 0 0 5 (198955038082296) false = box23072_15_gram62_left := by decide +kernel

private def box23072_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram62_run0 0 0 0 5 (198955038082296) true).map Grid.toRows)
private def box23072_15_gram62_right : Option (Grid 12) := box23072_15_gram62_rightRows.map Grid.ofRows
private theorem box23072_15_gram62_right_eq : splitChild? row23072Orientation.signs box23072_15_gram62_run0 0 0 0 5 (198955038082296) true = box23072_15_gram62_right := by decide +kernel

private def box23072_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram62_left.bind (run row23072Orientation.signs 6 0x712070328051325021505310))).map Grid.toRows)
private def box23072_15_gram63_run0 : Option (Grid 12) := box23072_15_gram63_run0Rows.map Grid.ofRows
private theorem box23072_15_gram63_run0_eq : (box23072_15_gram62_left.bind (run row23072Orientation.signs 6 0x712070328051325021505310)) = box23072_15_gram63_run0 := by decide +kernel

private theorem box23072_15_gram63_run : box23072_15_gram62_left.bind (run row23072Orientation.signs 6 0x712070328051325021505310) = box23072_15_gram63_run0 :=
  box23072_15_gram63_run0_eq

private def box23072_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram63_run0 0 0 1 11 (83293727974208) false).map Grid.toRows)
private def box23072_15_gram63_left : Option (Grid 12) := box23072_15_gram63_leftRows.map Grid.ofRows
private theorem box23072_15_gram63_left_eq : splitChild? row23072Orientation.signs box23072_15_gram63_run0 0 0 1 11 (83293727974208) false = box23072_15_gram63_left := by decide +kernel

private def box23072_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram63_run0 0 0 1 11 (83293727974208) true).map Grid.toRows)
private def box23072_15_gram63_right : Option (Grid 12) := box23072_15_gram63_rightRows.map Grid.ofRows
private theorem box23072_15_gram63_right_eq : splitChild? row23072Orientation.signs box23072_15_gram63_run0 0 0 1 11 (83293727974208) true = box23072_15_gram63_right := by decide +kernel

private def box23072_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram63_left.bind (run row23072Orientation.signs 19 0x40b1b4a1a1b8a1876052a86165b0a16461b0b4906490a194605286b165b091b061b0b960b051))).map Grid.toRows)
private def box23072_15_gram64_run0 : Option (Grid 12) := box23072_15_gram64_run0Rows.map Grid.ofRows
private theorem box23072_15_gram64_run0_eq : (box23072_15_gram63_left.bind (run row23072Orientation.signs 19 0x40b1b4a1a1b8a1876052a86165b0a16461b0b4906490a194605286b165b091b061b0b960b051)) = box23072_15_gram64_run0 := by decide +kernel

private theorem box23072_15_gram64_run : box23072_15_gram63_left.bind (run row23072Orientation.signs 19 0x40b1b4a1a1b8a1876052a86165b0a16461b0b4906490a194605286b165b091b061b0b960b051) = box23072_15_gram64_run0 :=
  box23072_15_gram64_run0_eq

private def box23072_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram64_run0 0 0 0 5 (193583128298724) false).map Grid.toRows)
private def box23072_15_gram64_left : Option (Grid 12) := box23072_15_gram64_leftRows.map Grid.ofRows
private theorem box23072_15_gram64_left_eq : splitChild? row23072Orientation.signs box23072_15_gram64_run0 0 0 0 5 (193583128298724) false = box23072_15_gram64_left := by decide +kernel

private def box23072_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram64_run0 0 0 0 5 (193583128298724) true).map Grid.toRows)
private def box23072_15_gram64_right : Option (Grid 12) := box23072_15_gram64_rightRows.map Grid.ofRows
private theorem box23072_15_gram64_right_eq : splitChild? row23072Orientation.signs box23072_15_gram64_run0 0 0 0 5 (193583128298724) true = box23072_15_gram64_right := by decide +kernel

private def box23072_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram64_left.bind (run row23072Orientation.signs 27 0x853181baa1b8a8b4a1b481b4b481b49084ba84b140b1b4a1846161b0b4906490b96084baa164605265b061b0b4906490b9606052b051))).map Grid.toRows)
private def box23072_15_gram65_run0 : Option (Grid 12) := box23072_15_gram65_run0Rows.map Grid.ofRows
private theorem box23072_15_gram65_run0_eq : (box23072_15_gram64_left.bind (run row23072Orientation.signs 27 0x853181baa1b8a8b4a1b481b4b481b49084ba84b140b1b4a1846161b0b4906490b96084baa164605265b061b0b4906490b9606052b051)) = box23072_15_gram65_run0 := by decide +kernel

private theorem box23072_15_gram65_run : box23072_15_gram64_left.bind (run row23072Orientation.signs 27 0x853181baa1b8a8b4a1b481b4b481b49084ba84b140b1b4a1846161b0b4906490b96084baa164605265b061b0b4906490b9606052b051) = box23072_15_gram65_run0 :=
  box23072_15_gram65_run0_eq

def box23072_15_gram65 : Tree 12 := .close 27 0x853181baa1b8a8b4a1b481b4b481b49084ba84b140b1b4a1846161b0b4906490b96084baa164605265b061b0b4906490b9606052b051
private theorem box23072_15_gram65_checked : box23072_15_gram65.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram65_run (by decide +kernel)

private def box23072_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram64_right.bind (run row23072Orientation.signs 31 0x853181baa1b8a1b481b4a8b1b481b49084ba81baa1b4a8b184b140b1b4a1846161b0b490b96084baa1b8a16481536052a8b140b1b05165b0b49064905310))).map Grid.toRows)
private def box23072_15_gram66_run0 : Option (Grid 12) := box23072_15_gram66_run0Rows.map Grid.ofRows
private theorem box23072_15_gram66_run0_eq : (box23072_15_gram64_right.bind (run row23072Orientation.signs 31 0x853181baa1b8a1b481b4a8b1b481b49084ba81baa1b4a8b184b140b1b4a1846161b0b490b96084baa1b8a16481536052a8b140b1b05165b0b49064905310)) = box23072_15_gram66_run0 := by decide +kernel

private theorem box23072_15_gram66_run : box23072_15_gram64_right.bind (run row23072Orientation.signs 31 0x853181baa1b8a1b481b4a8b1b481b49084ba81baa1b4a8b184b140b1b4a1846161b0b490b96084baa1b8a16481536052a8b140b1b05165b0b49064905310) = box23072_15_gram66_run0 :=
  box23072_15_gram66_run0_eq

def box23072_15_gram66 : Tree 12 := .close 31 0x853181baa1b8a1b481b4a8b1b481b49084ba81baa1b4a8b184b140b1b4a1846161b0b490b96084baa1b8a16481536052a8b140b1b05165b0b49064905310
private theorem box23072_15_gram66_checked : box23072_15_gram66.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram66_run (by decide +kernel)

def box23072_15_gram64 : Tree 12 := .split 19 0x40b1b4a1a1b8a1876052a86165b0a16461b0b4906490a194605286b165b091b061b0b960b051 0 5 (193583128298724) box23072_15_gram65 box23072_15_gram66
private theorem box23072_15_gram64_checked : box23072_15_gram64.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram64_run box23072_15_gram64_left_eq box23072_15_gram64_right_eq box23072_15_gram65_checked box23072_15_gram66_checked

private def box23072_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram63_right.bind (run row23072Orientation.signs 13 0xa3b8a861a164a19486b191b061b06490b960605265b0b351b051))).map Grid.toRows)
private def box23072_15_gram67_run0 : Option (Grid 12) := box23072_15_gram67_run0Rows.map Grid.ofRows
private theorem box23072_15_gram67_run0_eq : (box23072_15_gram63_right.bind (run row23072Orientation.signs 13 0xa3b8a861a164a19486b191b061b06490b960605265b0b351b051)) = box23072_15_gram67_run0 := by decide +kernel

private theorem box23072_15_gram67_run : box23072_15_gram63_right.bind (run row23072Orientation.signs 13 0xa3b8a861a164a19486b191b061b06490b960605265b0b351b051) = box23072_15_gram67_run0 :=
  box23072_15_gram67_run0_eq

private def box23072_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram67_run0 0 0 0 5 (193583128298724) false).map Grid.toRows)
private def box23072_15_gram67_left : Option (Grid 12) := box23072_15_gram67_leftRows.map Grid.ofRows
private theorem box23072_15_gram67_left_eq : splitChild? row23072Orientation.signs box23072_15_gram67_run0 0 0 0 5 (193583128298724) false = box23072_15_gram67_left := by decide +kernel

private def box23072_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram67_run0 0 0 0 5 (193583128298724) true).map Grid.toRows)
private def box23072_15_gram67_right : Option (Grid 12) := box23072_15_gram67_rightRows.map Grid.ofRows
private theorem box23072_15_gram67_right_eq : splitChild? row23072Orientation.signs box23072_15_gram67_run0 0 0 0 5 (193583128298724) true = box23072_15_gram67_right := by decide +kernel

private def box23072_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram67_left.bind (run row23072Orientation.signs 29 0xa16440516490a0877052753254b14051b490a1b8a187713254b140b1a86161b0b490b960b460712032107385805360527032b051325021505310))).map Grid.toRows)
private def box23072_15_gram68_run0 : Option (Grid 12) := box23072_15_gram68_run0Rows.map Grid.ofRows
private theorem box23072_15_gram68_run0_eq : (box23072_15_gram67_left.bind (run row23072Orientation.signs 29 0xa16440516490a0877052753254b14051b490a1b8a187713254b140b1a86161b0b490b960b460712032107385805360527032b051325021505310)) = box23072_15_gram68_run0 := by decide +kernel

private theorem box23072_15_gram68_run : box23072_15_gram67_left.bind (run row23072Orientation.signs 29 0xa16440516490a0877052753254b14051b490a1b8a187713254b140b1a86161b0b490b960b460712032107385805360527032b051325021505310) = box23072_15_gram68_run0 :=
  box23072_15_gram68_run0_eq

private def box23072_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram68_run0 0 0 1 11 (88635463576268) false).map Grid.toRows)
private def box23072_15_gram68_left : Option (Grid 12) := box23072_15_gram68_leftRows.map Grid.ofRows
private theorem box23072_15_gram68_left_eq : splitChild? row23072Orientation.signs box23072_15_gram68_run0 0 0 1 11 (88635463576268) false = box23072_15_gram68_left := by decide +kernel

private def box23072_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram68_run0 0 0 1 11 (88635463576268) true).map Grid.toRows)
private def box23072_15_gram68_right : Option (Grid 12) := box23072_15_gram68_rightRows.map Grid.ofRows
private theorem box23072_15_gram68_right_eq : splitChild? row23072Orientation.signs box23072_15_gram68_run0 0 0 1 11 (88635463576268) true = box23072_15_gram68_right := by decide +kernel

private def box23072_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram68_left.bind (run row23072Orientation.signs 32 0xa271a23171a8a1b481b471a4a164a2538153a8b1a5b185b184b174b164b1b7a1b781b481a6b0b490649084ba74ba81baa1b4a0b3a8b184b1a0b140b1b4a1846161b0b490b960b720b31084baa3b8a1b8a16440b1b4a1b781b351b05161b06490))).map Grid.toRows)
private def box23072_15_gram69_run0 : Option (Grid 12) := box23072_15_gram69_run0Rows.map Grid.ofRows
private theorem box23072_15_gram69_run0_eq : (box23072_15_gram68_left.bind (run row23072Orientation.signs 32 0xa271a23171a8a1b481b471a4a164a2538153a8b1a5b185b184b174b164b1b7a1b781b481a6b0b490649084ba74ba81baa1b4a0b3a8b184b1a0b140b1b4a1846161b0b490b960b720b31084baa3b8a1b8a16440b1b4a1b781b351b05161b06490)) = box23072_15_gram69_run0 := by decide +kernel

private def box23072_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram69_run0.bind (run row23072Orientation.signs 16 0xa271a23171a8a1b481b471a4a164a2538153a8b1a5b185b184b174b164b1b7a1))).map Grid.toRows)
private def box23072_15_gram69_run32 : Option (Grid 12) := box23072_15_gram69_run32Rows.map Grid.ofRows
private theorem box23072_15_gram69_run32_eq : (box23072_15_gram69_run0.bind (run row23072Orientation.signs 16 0xa271a23171a8a1b481b471a4a164a2538153a8b1a5b185b184b174b164b1b7a1)) = box23072_15_gram69_run32 := by decide +kernel

private theorem box23072_15_gram69_run : box23072_15_gram68_left.bind (run row23072Orientation.signs 48 0xa271a23171a8a1b481b471a4a164a2538153a8b1a5b185b184b174b164b1b7a1b781b481a6b0b490649084ba74ba81baa1b4a0b3a8b184b1a0b140b1b4a1846161b0b490b960b720b31084baa3b8a1b8a16440b1b4a1b781b351b05161b06490) = box23072_15_gram69_run32 :=
  run_from_eq row23072Orientation.signs 32 16 0xa271a23171a8a1b481b471a4a164a2538153a8b1a5b185b184b174b164b1b7a1b781b481a6b0b490649084ba74ba81baa1b4a0b3a8b184b1a0b140b1b4a1846161b0b490b960b720b31084baa3b8a1b8a16440b1b4a1b781b351b05161b06490 box23072_15_gram69_run0_eq (box23072_15_gram69_run32_eq)

def box23072_15_gram69 : Tree 12 := .close 48 0xa271a23171a8a1b481b471a4a164a2538153a8b1a5b185b184b174b164b1b7a1b781b481a6b0b490649084ba74ba81baa1b4a0b3a8b184b1a0b140b1b4a1846161b0b490b960b720b31084baa3b8a1b8a16440b1b4a1b781b351b05161b06490
private theorem box23072_15_gram69_checked : box23072_15_gram69.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram69_run (by decide +kernel)

private def box23072_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram68_right.bind (run row23072Orientation.signs 32 0xa072a0b1a271a23171baa1b4b481b490b960b4a1903184baa1b4918484b1a2b1b4a1b490984084baa16440b1b4a18461a6b0b4906490a16498b3a0b386b140b1b4a1a6b091b061b0b4906490b960b720b31084baa3b8a1b8a0b140b1b4a1b781b351b251b051))).map Grid.toRows)
private def box23072_15_gram70_run0 : Option (Grid 12) := box23072_15_gram70_run0Rows.map Grid.ofRows
private theorem box23072_15_gram70_run0_eq : (box23072_15_gram68_right.bind (run row23072Orientation.signs 32 0xa072a0b1a271a23171baa1b4b481b490b960b4a1903184baa1b4918484b1a2b1b4a1b490984084baa16440b1b4a18461a6b0b4906490a16498b3a0b386b140b1b4a1a6b091b061b0b4906490b960b720b31084baa3b8a1b8a0b140b1b4a1b781b351b251b051)) = box23072_15_gram70_run0 := by decide +kernel

private def box23072_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram70_run0.bind (run row23072Orientation.signs 19 0xa072a0b1a271a23171baa1b4b481b490b960b4a1903184baa1b4918484b1a2b1b4a1b4909840))).map Grid.toRows)
private def box23072_15_gram70_run32 : Option (Grid 12) := box23072_15_gram70_run32Rows.map Grid.ofRows
private theorem box23072_15_gram70_run32_eq : (box23072_15_gram70_run0.bind (run row23072Orientation.signs 19 0xa072a0b1a271a23171baa1b4b481b490b960b4a1903184baa1b4918484b1a2b1b4a1b4909840)) = box23072_15_gram70_run32 := by decide +kernel

private theorem box23072_15_gram70_run : box23072_15_gram68_right.bind (run row23072Orientation.signs 51 0xa072a0b1a271a23171baa1b4b481b490b960b4a1903184baa1b4918484b1a2b1b4a1b490984084baa16440b1b4a18461a6b0b4906490a16498b3a0b386b140b1b4a1a6b091b061b0b4906490b960b720b31084baa3b8a1b8a0b140b1b4a1b781b351b251b051) = box23072_15_gram70_run32 :=
  run_from_eq row23072Orientation.signs 32 19 0xa072a0b1a271a23171baa1b4b481b490b960b4a1903184baa1b4918484b1a2b1b4a1b490984084baa16440b1b4a18461a6b0b4906490a16498b3a0b386b140b1b4a1a6b091b061b0b4906490b960b720b31084baa3b8a1b8a0b140b1b4a1b781b351b251b051 box23072_15_gram70_run0_eq (box23072_15_gram70_run32_eq)

def box23072_15_gram70 : Tree 12 := .close 51 0xa072a0b1a271a23171baa1b4b481b490b960b4a1903184baa1b4918484b1a2b1b4a1b490984084baa16440b1b4a18461a6b0b4906490a16498b3a0b386b140b1b4a1a6b091b061b0b4906490b960b720b31084baa3b8a1b8a0b140b1b4a1b781b351b251b051
private theorem box23072_15_gram70_checked : box23072_15_gram70.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram70_run (by decide +kernel)

def box23072_15_gram68 : Tree 12 := .split 29 0xa16440516490a0877052753254b14051b490a1b8a187713254b140b1a86161b0b490b960b460712032107385805360527032b051325021505310 1 11 (88635463576268) box23072_15_gram69 box23072_15_gram70
private theorem box23072_15_gram68_checked : box23072_15_gram68.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram68_run box23072_15_gram68_left_eq box23072_15_gram68_right_eq box23072_15_gram69_checked box23072_15_gram70_checked

private def box23072_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram67_right.bind (run row23072Orientation.signs 21 0xa1b8a164a13240b1a861a3b061b0b490b960b4603210a3b8a2b38153a0b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_15_gram71_run0 : Option (Grid 12) := box23072_15_gram71_run0Rows.map Grid.ofRows
private theorem box23072_15_gram71_run0_eq : (box23072_15_gram67_right.bind (run row23072Orientation.signs 21 0xa1b8a164a13240b1a861a3b061b0b490b960b4603210a3b8a2b38153a0b1b351b251b051325021505310)) = box23072_15_gram71_run0 := by decide +kernel

private theorem box23072_15_gram71_run : box23072_15_gram67_right.bind (run row23072Orientation.signs 21 0xa1b8a164a13240b1a861a3b061b0b490b960b4603210a3b8a2b38153a0b1b351b251b051325021505310) = box23072_15_gram71_run0 :=
  box23072_15_gram71_run0_eq

private def box23072_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram71_run0 0 0 1 11 (88635463576268) false).map Grid.toRows)
private def box23072_15_gram71_left : Option (Grid 12) := box23072_15_gram71_leftRows.map Grid.ofRows
private theorem box23072_15_gram71_left_eq : splitChild? row23072Orientation.signs box23072_15_gram71_run0 0 0 1 11 (88635463576268) false = box23072_15_gram71_left := by decide +kernel

private def box23072_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram71_run0 0 0 1 11 (88635463576268) true).map Grid.toRows)
private def box23072_15_gram71_right : Option (Grid 12) := box23072_15_gram71_rightRows.map Grid.ofRows
private theorem box23072_15_gram71_right_eq : splitChild? row23072Orientation.signs box23072_15_gram71_run0 0 0 1 11 (88635463576268) true = box23072_15_gram71_right := by decide +kernel

private def box23072_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram71_left.bind (run row23072Orientation.signs 32 0x803181baa1b8a1b481b48153a8b185b184b1b481b49084ba81baa1b8a1b4815385b184b140b1b4a1b4908490b96084baa1b8a16498b381538053a8b185b140b1b4a1b05161b06490b310))).map Grid.toRows)
private def box23072_15_gram72_run0 : Option (Grid 12) := box23072_15_gram72_run0Rows.map Grid.ofRows
private theorem box23072_15_gram72_run0_eq : (box23072_15_gram71_left.bind (run row23072Orientation.signs 32 0x803181baa1b8a1b481b48153a8b185b184b1b481b49084ba81baa1b8a1b4815385b184b140b1b4a1b4908490b96084baa1b8a16498b381538053a8b185b140b1b4a1b05161b06490b310)) = box23072_15_gram72_run0 := by decide +kernel

private def box23072_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram72_run0.bind (run row23072Orientation.signs 5 0x803181baa1b8a1b481b4))).map Grid.toRows)
private def box23072_15_gram72_run32 : Option (Grid 12) := box23072_15_gram72_run32Rows.map Grid.ofRows
private theorem box23072_15_gram72_run32_eq : (box23072_15_gram72_run0.bind (run row23072Orientation.signs 5 0x803181baa1b8a1b481b4)) = box23072_15_gram72_run32 := by decide +kernel

private theorem box23072_15_gram72_run : box23072_15_gram71_left.bind (run row23072Orientation.signs 37 0x803181baa1b8a1b481b48153a8b185b184b1b481b49084ba81baa1b8a1b4815385b184b140b1b4a1b4908490b96084baa1b8a16498b381538053a8b185b140b1b4a1b05161b06490b310) = box23072_15_gram72_run32 :=
  run_from_eq row23072Orientation.signs 32 5 0x803181baa1b8a1b481b48153a8b185b184b1b481b49084ba81baa1b8a1b4815385b184b140b1b4a1b4908490b96084baa1b8a16498b381538053a8b185b140b1b4a1b05161b06490b310 box23072_15_gram72_run0_eq (box23072_15_gram72_run32_eq)

def box23072_15_gram72 : Tree 12 := .close 37 0x803181baa1b8a1b481b48153a8b185b184b1b481b49084ba81baa1b8a1b4815385b184b140b1b4a1b4908490b96084baa1b8a16498b381538053a8b185b140b1b4a1b05161b06490b310
private theorem box23072_15_gram72_checked : box23072_15_gram72.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram72_run (by decide +kernel)

private def box23072_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram71_right.bind (run row23072Orientation.signs 32 0xb1949184916498b3b48164b0b94084ba40b1b481b49084ba815385b184b140b1b4a0b490a0b340b1b4a161b0b4908490b960b31084baa3b8a1b8a16498b381538053a8b185b140b1b4a1b351b0516490))).map Grid.toRows)
private def box23072_15_gram73_run0 : Option (Grid 12) := box23072_15_gram73_run0Rows.map Grid.ofRows
private theorem box23072_15_gram73_run0_eq : (box23072_15_gram71_right.bind (run row23072Orientation.signs 32 0xb1949184916498b3b48164b0b94084ba40b1b481b49084ba815385b184b140b1b4a0b490a0b340b1b4a161b0b4908490b960b31084baa3b8a1b8a16498b381538053a8b185b140b1b4a1b351b0516490)) = box23072_15_gram73_run0 := by decide +kernel

private def box23072_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram73_run0.bind (run row23072Orientation.signs 8 0xb1949184916498b3b48164b0b94084ba))).map Grid.toRows)
private def box23072_15_gram73_run32 : Option (Grid 12) := box23072_15_gram73_run32Rows.map Grid.ofRows
private theorem box23072_15_gram73_run32_eq : (box23072_15_gram73_run0.bind (run row23072Orientation.signs 8 0xb1949184916498b3b48164b0b94084ba)) = box23072_15_gram73_run32 := by decide +kernel

private theorem box23072_15_gram73_run : box23072_15_gram71_right.bind (run row23072Orientation.signs 40 0xb1949184916498b3b48164b0b94084ba40b1b481b49084ba815385b184b140b1b4a0b490a0b340b1b4a161b0b4908490b960b31084baa3b8a1b8a16498b381538053a8b185b140b1b4a1b351b0516490) = box23072_15_gram73_run32 :=
  run_from_eq row23072Orientation.signs 32 8 0xb1949184916498b3b48164b0b94084ba40b1b481b49084ba815385b184b140b1b4a0b490a0b340b1b4a161b0b4908490b960b31084baa3b8a1b8a16498b381538053a8b185b140b1b4a1b351b0516490 box23072_15_gram73_run0_eq (box23072_15_gram73_run32_eq)

def box23072_15_gram73 : Tree 12 := .close 40 0xb1949184916498b3b48164b0b94084ba40b1b481b49084ba815385b184b140b1b4a0b490a0b340b1b4a161b0b4908490b960b31084baa3b8a1b8a16498b381538053a8b185b140b1b4a1b351b0516490
private theorem box23072_15_gram73_checked : box23072_15_gram73.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram73_run (by decide +kernel)

def box23072_15_gram71 : Tree 12 := .split 21 0xa1b8a164a13240b1a861a3b061b0b490b960b4603210a3b8a2b38153a0b1b351b251b051325021505310 1 11 (88635463576268) box23072_15_gram72 box23072_15_gram73
private theorem box23072_15_gram71_checked : box23072_15_gram71.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram71_run box23072_15_gram71_left_eq box23072_15_gram71_right_eq box23072_15_gram72_checked box23072_15_gram73_checked

def box23072_15_gram67 : Tree 12 := .split 13 0xa3b8a861a164a19486b191b061b06490b960605265b0b351b051 0 5 (193583128298724) box23072_15_gram68 box23072_15_gram71
private theorem box23072_15_gram67_checked : box23072_15_gram67.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram67_run box23072_15_gram67_left_eq box23072_15_gram67_right_eq box23072_15_gram68_checked box23072_15_gram71_checked

def box23072_15_gram63 : Tree 12 := .split 6 0x712070328051325021505310 1 11 (83293727974208) box23072_15_gram64 box23072_15_gram67
private theorem box23072_15_gram63_checked : box23072_15_gram63.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram63_run box23072_15_gram63_left_eq box23072_15_gram63_right_eq box23072_15_gram64_checked box23072_15_gram67_checked

private def box23072_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram62_right.bind (run row23072Orientation.signs 2 0x21505310))).map Grid.toRows)
private def box23072_15_gram74_run0 : Option (Grid 12) := box23072_15_gram74_run0Rows.map Grid.ofRows
private theorem box23072_15_gram74_run0_eq : (box23072_15_gram62_right.bind (run row23072Orientation.signs 2 0x21505310)) = box23072_15_gram74_run0 := by decide +kernel

private theorem box23072_15_gram74_run : box23072_15_gram62_right.bind (run row23072Orientation.signs 2 0x21505310) = box23072_15_gram74_run0 :=
  box23072_15_gram74_run0_eq

private def box23072_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram74_run0 0 0 1 11 (83293727974208) false).map Grid.toRows)
private def box23072_15_gram74_left : Option (Grid 12) := box23072_15_gram74_leftRows.map Grid.ofRows
private theorem box23072_15_gram74_left_eq : splitChild? row23072Orientation.signs box23072_15_gram74_run0 0 0 1 11 (83293727974208) false = box23072_15_gram74_left := by decide +kernel

private def box23072_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram74_run0 0 0 1 11 (83293727974208) true).map Grid.toRows)
private def box23072_15_gram74_right : Option (Grid 12) := box23072_15_gram74_rightRows.map Grid.ofRows
private theorem box23072_15_gram74_right_eq : splitChild? row23072Orientation.signs box23072_15_gram74_run0 0 0 1 11 (83293727974208) true = box23072_15_gram74_right := by decide +kernel

private def box23072_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram74_left.bind (run row23072Orientation.signs 11 0xa19454b191b0b490b960b460a3b8a8b2b351b251b051))).map Grid.toRows)
private def box23072_15_gram75_run0 : Option (Grid 12) := box23072_15_gram75_run0Rows.map Grid.ofRows
private theorem box23072_15_gram75_run0_eq : (box23072_15_gram74_left.bind (run row23072Orientation.signs 11 0xa19454b191b0b490b960b460a3b8a8b2b351b251b051)) = box23072_15_gram75_run0 := by decide +kernel

private theorem box23072_15_gram75_run : box23072_15_gram74_left.bind (run row23072Orientation.signs 11 0xa19454b191b0b490b960b460a3b8a8b2b351b251b051) = box23072_15_gram75_run0 :=
  box23072_15_gram75_run0_eq

private def box23072_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram75_run0 0 0 0 5 (204326947865867) false).map Grid.toRows)
private def box23072_15_gram75_left : Option (Grid 12) := box23072_15_gram75_leftRows.map Grid.ofRows
private theorem box23072_15_gram75_left_eq : splitChild? row23072Orientation.signs box23072_15_gram75_run0 0 0 0 5 (204326947865867) false = box23072_15_gram75_left := by decide +kernel

private def box23072_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram75_run0 0 0 0 5 (204326947865867) true).map Grid.toRows)
private def box23072_15_gram75_right : Option (Grid 12) := box23072_15_gram75_rightRows.map Grid.ofRows
private theorem box23072_15_gram75_right_eq : splitChild? row23072Orientation.signs box23072_15_gram75_run0 0 0 0 5 (204326947865867) true = box23072_15_gram75_right := by decide +kernel

private def box23072_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram75_left.bind (run row23072Orientation.signs 32 0x804343814351803184ba81ba43b8a1b8a1b481b480b4a8b184b154b1b481b490b96084baa1b4605284b165b0b490b9606052843242b140b1b4a1a16484938253435165b043b061b0b4903210a1b898b38153a8b2b251b05121505310))).map Grid.toRows)
private def box23072_15_gram76_run0 : Option (Grid 12) := box23072_15_gram76_run0Rows.map Grid.ofRows
private theorem box23072_15_gram76_run0_eq : (box23072_15_gram75_left.bind (run row23072Orientation.signs 32 0x804343814351803184ba81ba43b8a1b8a1b481b480b4a8b184b154b1b481b490b96084baa1b4605284b165b0b490b9606052843242b140b1b4a1a16484938253435165b043b061b0b4903210a1b898b38153a8b2b251b05121505310)) = box23072_15_gram76_run0 := by decide +kernel

private def box23072_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram76_run0.bind (run row23072Orientation.signs 14 0x804343814351803184ba81ba43b8a1b8a1b481b480b4a8b184b154b1))).map Grid.toRows)
private def box23072_15_gram76_run32 : Option (Grid 12) := box23072_15_gram76_run32Rows.map Grid.ofRows
private theorem box23072_15_gram76_run32_eq : (box23072_15_gram76_run0.bind (run row23072Orientation.signs 14 0x804343814351803184ba81ba43b8a1b8a1b481b480b4a8b184b154b1)) = box23072_15_gram76_run32 := by decide +kernel

private theorem box23072_15_gram76_run : box23072_15_gram75_left.bind (run row23072Orientation.signs 46 0x804343814351803184ba81ba43b8a1b8a1b481b480b4a8b184b154b1b481b490b96084baa1b4605284b165b0b490b9606052843242b140b1b4a1a16484938253435165b043b061b0b4903210a1b898b38153a8b2b251b05121505310) = box23072_15_gram76_run32 :=
  run_from_eq row23072Orientation.signs 32 14 0x804343814351803184ba81ba43b8a1b8a1b481b480b4a8b184b154b1b481b490b96084baa1b4605284b165b0b490b9606052843242b140b1b4a1a16484938253435165b043b061b0b4903210a1b898b38153a8b2b251b05121505310 box23072_15_gram76_run0_eq (box23072_15_gram76_run32_eq)

def box23072_15_gram76 : Tree 12 := .close 46 0x804343814351803184ba81ba43b8a1b8a1b481b480b4a8b184b154b1b481b490b96084baa1b4605284b165b0b490b9606052843242b140b1b4a1a16484938253435165b043b061b0b4903210a1b898b38153a8b2b251b05121505310
private theorem box23072_15_gram76_checked : box23072_15_gram76.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram76_run (by decide +kernel)

private def box23072_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram75_right.bind (run row23072Orientation.signs 32 0x853181baa1b8a1b4a8b1b481b49084baa164815385b184b140b1b4a0b4906490a0b3843242b140b161b0b4a04390b9603210a3b8a0b38493985382538153a8b240b1b3514351b251b051953143503250215095305310))).map Grid.toRows)
private def box23072_15_gram77_run0 : Option (Grid 12) := box23072_15_gram77_run0Rows.map Grid.ofRows
private theorem box23072_15_gram77_run0_eq : (box23072_15_gram75_right.bind (run row23072Orientation.signs 32 0x853181baa1b8a1b4a8b1b481b49084baa164815385b184b140b1b4a0b4906490a0b3843242b140b161b0b4a04390b9603210a3b8a0b38493985382538153a8b240b1b3514351b251b051953143503250215095305310)) = box23072_15_gram77_run0 := by decide +kernel

private def box23072_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram77_run0.bind (run row23072Orientation.signs 11 0x853181baa1b8a1b4a8b1b481b49084baa164815385b1))).map Grid.toRows)
private def box23072_15_gram77_run32 : Option (Grid 12) := box23072_15_gram77_run32Rows.map Grid.ofRows
private theorem box23072_15_gram77_run32_eq : (box23072_15_gram77_run0.bind (run row23072Orientation.signs 11 0x853181baa1b8a1b4a8b1b481b49084baa164815385b1)) = box23072_15_gram77_run32 := by decide +kernel

private theorem box23072_15_gram77_run : box23072_15_gram75_right.bind (run row23072Orientation.signs 43 0x853181baa1b8a1b4a8b1b481b49084baa164815385b184b140b1b4a0b4906490a0b3843242b140b161b0b4a04390b9603210a3b8a0b38493985382538153a8b240b1b3514351b251b051953143503250215095305310) = box23072_15_gram77_run32 :=
  run_from_eq row23072Orientation.signs 32 11 0x853181baa1b8a1b4a8b1b481b49084baa164815385b184b140b1b4a0b4906490a0b3843242b140b161b0b4a04390b9603210a3b8a0b38493985382538153a8b240b1b3514351b251b051953143503250215095305310 box23072_15_gram77_run0_eq (box23072_15_gram77_run32_eq)

def box23072_15_gram77 : Tree 12 := .close 43 0x853181baa1b8a1b4a8b1b481b49084baa164815385b184b140b1b4a0b4906490a0b3843242b140b161b0b4a04390b9603210a3b8a0b38493985382538153a8b240b1b3514351b251b051953143503250215095305310
private theorem box23072_15_gram77_checked : box23072_15_gram77.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram75_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram77_run (by decide +kernel)

def box23072_15_gram75 : Tree 12 := .split 11 0xa19454b191b0b490b960b460a3b8a8b2b351b251b051 0 5 (204326947865867) box23072_15_gram76 box23072_15_gram77
private theorem box23072_15_gram75_checked : box23072_15_gram75.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram75_run box23072_15_gram75_left_eq box23072_15_gram75_right_eq box23072_15_gram76_checked box23072_15_gram77_checked

private def box23072_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram74_right.bind (run row23072Orientation.signs 2 0xb960b051))).map Grid.toRows)
private def box23072_15_gram78_run0 : Option (Grid 12) := box23072_15_gram78_run0Rows.map Grid.ofRows
private theorem box23072_15_gram78_run0_eq : (box23072_15_gram74_right.bind (run row23072Orientation.signs 2 0xb960b051)) = box23072_15_gram78_run0 := by decide +kernel

private theorem box23072_15_gram78_run : box23072_15_gram74_right.bind (run row23072Orientation.signs 2 0xb960b051) = box23072_15_gram78_run0 :=
  box23072_15_gram78_run0_eq

private def box23072_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram78_run0 0 0 0 5 (204326947865867) false).map Grid.toRows)
private def box23072_15_gram78_left : Option (Grid 12) := box23072_15_gram78_leftRows.map Grid.ofRows
private theorem box23072_15_gram78_left_eq : splitChild? row23072Orientation.signs box23072_15_gram78_run0 0 0 0 5 (204326947865867) false = box23072_15_gram78_left := by decide +kernel

private def box23072_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram78_run0 0 0 0 5 (204326947865867) true).map Grid.toRows)
private def box23072_15_gram78_right : Option (Grid 12) := box23072_15_gram78_rightRows.map Grid.ofRows
private theorem box23072_15_gram78_right_eq : splitChild? row23072Orientation.signs box23072_15_gram78_run0 0 0 0 5 (204326947865867) true = box23072_15_gram78_right := by decide +kernel

private def box23072_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram78_left.bind (run row23072Orientation.signs 32 0x40b1b4a1a164b490649040b1b4a1a3b8a1b88153a13285b1a861a164a3b061b0b4906490b960a194a2b38153605286b185b140b191b061b0b490b4603210a3b88153a8b265b2b351b251b05121505310))).map Grid.toRows)
private def box23072_15_gram79_run0 : Option (Grid 12) := box23072_15_gram79_run0Rows.map Grid.ofRows
private theorem box23072_15_gram79_run0_eq : (box23072_15_gram78_left.bind (run row23072Orientation.signs 32 0x40b1b4a1a164b490649040b1b4a1a3b8a1b88153a13285b1a861a164a3b061b0b4906490b960a194a2b38153605286b185b140b191b061b0b490b4603210a3b88153a8b265b2b351b251b05121505310)) = box23072_15_gram79_run0 := by decide +kernel

private def box23072_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram79_run0.bind (run row23072Orientation.signs 8 0x40b1b4a1a164b490649040b1b4a1a3b8))).map Grid.toRows)
private def box23072_15_gram79_run32 : Option (Grid 12) := box23072_15_gram79_run32Rows.map Grid.ofRows
private theorem box23072_15_gram79_run32_eq : (box23072_15_gram79_run0.bind (run row23072Orientation.signs 8 0x40b1b4a1a164b490649040b1b4a1a3b8)) = box23072_15_gram79_run32 := by decide +kernel

private theorem box23072_15_gram79_run : box23072_15_gram78_left.bind (run row23072Orientation.signs 40 0x40b1b4a1a164b490649040b1b4a1a3b8a1b88153a13285b1a861a164a3b061b0b4906490b960a194a2b38153605286b185b140b191b061b0b490b4603210a3b88153a8b265b2b351b251b05121505310) = box23072_15_gram79_run32 :=
  run_from_eq row23072Orientation.signs 32 8 0x40b1b4a1a164b490649040b1b4a1a3b8a1b88153a13285b1a861a164a3b061b0b4906490b960a194a2b38153605286b185b140b191b061b0b490b4603210a3b88153a8b265b2b351b251b05121505310 box23072_15_gram79_run0_eq (box23072_15_gram79_run32_eq)

private def box23072_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram79_run32 0 0 1 11 (88635463576268) false).map Grid.toRows)
private def box23072_15_gram79_left : Option (Grid 12) := box23072_15_gram79_leftRows.map Grid.ofRows
private theorem box23072_15_gram79_left_eq : splitChild? row23072Orientation.signs box23072_15_gram79_run32 0 0 1 11 (88635463576268) false = box23072_15_gram79_left := by decide +kernel

private def box23072_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram79_run32 0 0 1 11 (88635463576268) true).map Grid.toRows)
private def box23072_15_gram79_right : Option (Grid 12) := box23072_15_gram79_rightRows.map Grid.ofRows
private theorem box23072_15_gram79_right_eq : splitChild? row23072Orientation.signs box23072_15_gram79_run32 0 0 1 11 (88635463576268) true = box23072_15_gram79_right := by decide +kernel

private def box23072_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram79_left.bind (run row23072Orientation.signs 32 0x813081baa1b8a196a8b4a1b481b480b46194918498b3b9a38153804385b184b140b1b4814351a341a6b064b0b4a0b490a94084ba81baa3b843b8a1b8a1b4a0b4a0b381538053a8b185b184b154b140b1b4a18461435161b0b490b960b31084baa3b8a1b8a1648153a8b185b154b140b1b4a1b351b05161b0b4906490))).map Grid.toRows)
private def box23072_15_gram80_run0 : Option (Grid 12) := box23072_15_gram80_run0Rows.map Grid.ofRows
private theorem box23072_15_gram80_run0_eq : (box23072_15_gram79_left.bind (run row23072Orientation.signs 32 0x813081baa1b8a196a8b4a1b481b480b46194918498b3b9a38153804385b184b140b1b4814351a341a6b064b0b4a0b490a94084ba81baa3b843b8a1b8a1b4a0b4a0b381538053a8b185b184b154b140b1b4a18461435161b0b490b960b31084baa3b8a1b8a1648153a8b185b154b140b1b4a1b351b05161b0b4906490)) = box23072_15_gram80_run0 := by decide +kernel

private def box23072_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram80_run0.bind (run row23072Orientation.signs 30 0x813081baa1b8a196a8b4a1b481b480b46194918498b3b9a38153804385b184b140b1b4814351a341a6b064b0b4a0b490a94084ba81baa3b843b8a1b8))).map Grid.toRows)
private def box23072_15_gram80_run32 : Option (Grid 12) := box23072_15_gram80_run32Rows.map Grid.ofRows
private theorem box23072_15_gram80_run32_eq : (box23072_15_gram80_run0.bind (run row23072Orientation.signs 30 0x813081baa1b8a196a8b4a1b481b480b46194918498b3b9a38153804385b184b140b1b4814351a341a6b064b0b4a0b490a94084ba81baa3b843b8a1b8)) = box23072_15_gram80_run32 := by decide +kernel

private theorem box23072_15_gram80_run : box23072_15_gram79_left.bind (run row23072Orientation.signs 62 0x813081baa1b8a196a8b4a1b481b480b46194918498b3b9a38153804385b184b140b1b4814351a341a6b064b0b4a0b490a94084ba81baa3b843b8a1b8a1b4a0b4a0b381538053a8b185b184b154b140b1b4a18461435161b0b490b960b31084baa3b8a1b8a1648153a8b185b154b140b1b4a1b351b05161b0b4906490) = box23072_15_gram80_run32 :=
  run_from_eq row23072Orientation.signs 32 30 0x813081baa1b8a196a8b4a1b481b480b46194918498b3b9a38153804385b184b140b1b4814351a341a6b064b0b4a0b490a94084ba81baa3b843b8a1b8a1b4a0b4a0b381538053a8b185b184b154b140b1b4a18461435161b0b490b960b31084baa3b8a1b8a1648153a8b185b154b140b1b4a1b351b05161b0b4906490 box23072_15_gram80_run0_eq (box23072_15_gram80_run32_eq)

def box23072_15_gram80 : Tree 12 := .close 62 0x813081baa1b8a196a8b4a1b481b480b46194918498b3b9a38153804385b184b140b1b4814351a341a6b064b0b4a0b490a94084ba81baa3b843b8a1b8a1b4a0b4a0b381538053a8b185b184b154b140b1b4a18461435161b0b490b960b31084baa3b8a1b8a1648153a8b185b154b140b1b4a1b351b05161b0b4906490
private theorem box23072_15_gram80_checked : box23072_15_gram80.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram80_run (by decide +kernel)

private def box23072_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram79_right.bind (run row23072Orientation.signs 32 0x419691b461949184916498b3815385b1b48164b0b4906490b94084ba815385b140b1b481b4a0b49084baa0b3815340b161b0b4a0b4908490b960b31084baa3b898b3a0b38053a8b185b180b140b1b4a1b351b051))).map Grid.toRows)
private def box23072_15_gram81_run0 : Option (Grid 12) := box23072_15_gram81_run0Rows.map Grid.ofRows
private theorem box23072_15_gram81_run0_eq : (box23072_15_gram79_right.bind (run row23072Orientation.signs 32 0x419691b461949184916498b3815385b1b48164b0b4906490b94084ba815385b140b1b481b4a0b49084baa0b3815340b161b0b4a0b4908490b960b31084baa3b898b3a0b38053a8b185b180b140b1b4a1b351b051)) = box23072_15_gram81_run0 := by decide +kernel

private def box23072_15_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram81_run0.bind (run row23072Orientation.signs 10 0x419691b461949184916498b3815385b1b48164b0))).map Grid.toRows)
private def box23072_15_gram81_run32 : Option (Grid 12) := box23072_15_gram81_run32Rows.map Grid.ofRows
private theorem box23072_15_gram81_run32_eq : (box23072_15_gram81_run0.bind (run row23072Orientation.signs 10 0x419691b461949184916498b3815385b1b48164b0)) = box23072_15_gram81_run32 := by decide +kernel

private theorem box23072_15_gram81_run : box23072_15_gram79_right.bind (run row23072Orientation.signs 42 0x419691b461949184916498b3815385b1b48164b0b4906490b94084ba815385b140b1b481b4a0b49084baa0b3815340b161b0b4a0b4908490b960b31084baa3b898b3a0b38053a8b185b180b140b1b4a1b351b051) = box23072_15_gram81_run32 :=
  run_from_eq row23072Orientation.signs 32 10 0x419691b461949184916498b3815385b1b48164b0b4906490b94084ba815385b140b1b481b4a0b49084baa0b3815340b161b0b4a0b4908490b960b31084baa3b898b3a0b38053a8b185b180b140b1b4a1b351b051 box23072_15_gram81_run0_eq (box23072_15_gram81_run32_eq)

def box23072_15_gram81 : Tree 12 := .close 42 0x419691b461949184916498b3815385b1b48164b0b4906490b94084ba815385b140b1b481b4a0b49084baa0b3815340b161b0b4a0b4908490b960b31084baa3b898b3a0b38053a8b185b180b140b1b4a1b351b051
private theorem box23072_15_gram81_checked : box23072_15_gram81.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram81_run (by decide +kernel)

def box23072_15_gram79 : Tree 12 := .split 40 0x40b1b4a1a164b490649040b1b4a1a3b8a1b88153a13285b1a861a164a3b061b0b4906490b960a194a2b38153605286b185b140b191b061b0b490b4603210a3b88153a8b265b2b351b251b05121505310 1 11 (88635463576268) box23072_15_gram80 box23072_15_gram81
private theorem box23072_15_gram79_checked : box23072_15_gram79.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram79_run box23072_15_gram79_left_eq box23072_15_gram79_right_eq box23072_15_gram80_checked box23072_15_gram81_checked

private def box23072_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram78_right.bind (run row23072Orientation.signs 32 0x61949184916498b38153853164b06490b94084ba81baa1b8a1b481b440b1b481b49084ba84b140b1b481b49084ba8153a8b185b184b140b1b4a1b490849084baa1b8a1648153a8b185b140b1b4a1b4906490a1b8a1648153805385b140b1b4a0b4906490a19498b3a0b38153a13285b140b1a3b091b061b0b490b960b460a3b88153a8b2a2b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_15_gram82_run0 : Option (Grid 12) := box23072_15_gram82_run0Rows.map Grid.ofRows
private theorem box23072_15_gram82_run0_eq : (box23072_15_gram78_right.bind (run row23072Orientation.signs 32 0x61949184916498b38153853164b06490b94084ba81baa1b8a1b481b440b1b481b49084ba84b140b1b481b49084ba8153a8b185b184b140b1b4a1b490849084baa1b8a1648153a8b185b140b1b4a1b4906490a1b8a1648153805385b140b1b4a0b4906490a19498b3a0b38153a13285b140b1a3b091b061b0b490b960b460a3b88153a8b2a2b1b351b251b051325021505310)) = box23072_15_gram82_run0 := by decide +kernel

private def box23072_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram82_run0.bind (run row23072Orientation.signs 32 0x61949184916498b38153853164b06490b94084ba81baa1b8a1b481b440b1b481b49084ba84b140b1b481b49084ba8153a8b185b184b140b1b4a1b490849084baa1b8a1648153a8b185b140b1b4a1b4906490))).map Grid.toRows)
private def box23072_15_gram82_run32 : Option (Grid 12) := box23072_15_gram82_run32Rows.map Grid.ofRows
private theorem box23072_15_gram82_run32_eq : (box23072_15_gram82_run0.bind (run row23072Orientation.signs 32 0x61949184916498b38153853164b06490b94084ba81baa1b8a1b481b440b1b481b49084ba84b140b1b481b49084ba8153a8b185b184b140b1b4a1b490849084baa1b8a1648153a8b185b140b1b4a1b4906490)) = box23072_15_gram82_run32 := by decide +kernel

private def box23072_15_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram82_run32.bind (run row23072Orientation.signs 9 0x61949184916498b38153853164b06490b940))).map Grid.toRows)
private def box23072_15_gram82_run64 : Option (Grid 12) := box23072_15_gram82_run64Rows.map Grid.ofRows
private theorem box23072_15_gram82_run64_eq : (box23072_15_gram82_run32.bind (run row23072Orientation.signs 9 0x61949184916498b38153853164b06490b940)) = box23072_15_gram82_run64 := by decide +kernel

private theorem box23072_15_gram82_run : box23072_15_gram78_right.bind (run row23072Orientation.signs 73 0x61949184916498b38153853164b06490b94084ba81baa1b8a1b481b440b1b481b49084ba84b140b1b481b49084ba8153a8b185b184b140b1b4a1b490849084baa1b8a1648153a8b185b140b1b4a1b4906490a1b8a1648153805385b140b1b4a0b4906490a19498b3a0b38153a13285b140b1a3b091b061b0b490b960b460a3b88153a8b2a2b1b351b251b051325021505310) = box23072_15_gram82_run64 :=
  run_from_eq row23072Orientation.signs 32 41 0x61949184916498b38153853164b06490b94084ba81baa1b8a1b481b440b1b481b49084ba84b140b1b481b49084ba8153a8b185b184b140b1b4a1b490849084baa1b8a1648153a8b185b140b1b4a1b4906490a1b8a1648153805385b140b1b4a0b4906490a19498b3a0b38153a13285b140b1a3b091b061b0b490b960b460a3b88153a8b2a2b1b351b251b051325021505310 box23072_15_gram82_run0_eq (run_from_eq row23072Orientation.signs 32 9 0x61949184916498b38153853164b06490b94084ba81baa1b8a1b481b440b1b481b49084ba84b140b1b481b49084ba8153a8b185b184b140b1b4a1b490849084baa1b8a1648153a8b185b140b1b4a1b4906490 box23072_15_gram82_run32_eq (box23072_15_gram82_run64_eq))

def box23072_15_gram82 : Tree 12 := .close 73 0x61949184916498b38153853164b06490b94084ba81baa1b8a1b481b440b1b481b49084ba84b140b1b481b49084ba8153a8b185b184b140b1b4a1b490849084baa1b8a1648153a8b185b140b1b4a1b4906490a1b8a1648153805385b140b1b4a0b4906490a19498b3a0b38153a13285b140b1a3b091b061b0b490b960b460a3b88153a8b2a2b1b351b251b051325021505310
private theorem box23072_15_gram82_checked : box23072_15_gram82.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram82_run (by decide +kernel)

def box23072_15_gram78 : Tree 12 := .split 2 0xb960b051 0 5 (204326947865867) box23072_15_gram79 box23072_15_gram82
private theorem box23072_15_gram78_checked : box23072_15_gram78.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram78_run box23072_15_gram78_left_eq box23072_15_gram78_right_eq box23072_15_gram79_checked box23072_15_gram82_checked

def box23072_15_gram74 : Tree 12 := .split 2 0x21505310 1 11 (83293727974208) box23072_15_gram75 box23072_15_gram78
private theorem box23072_15_gram74_checked : box23072_15_gram74.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram74_run box23072_15_gram74_left_eq box23072_15_gram74_right_eq box23072_15_gram75_checked box23072_15_gram78_checked

def box23072_15_gram62 : Tree 12 := .split 1 0x61b5 0 5 (198955038082296) box23072_15_gram63 box23072_15_gram74
theorem box23072_15_gram62_checked : box23072_15_gram62.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram62_run box23072_15_gram62_left_eq box23072_15_gram62_right_eq box23072_15_gram63_checked box23072_15_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
