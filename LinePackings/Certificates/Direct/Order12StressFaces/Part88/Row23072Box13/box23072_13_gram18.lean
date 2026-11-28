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
private def box23072_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram17_left.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_13_gram18_run0 : Option (Grid 12) := box23072_13_gram18_run0Rows.map Grid.ofRows
private theorem box23072_13_gram18_run0_eq : (box23072_13_gram17_left.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_13_gram18_run0 := by decide +kernel

private theorem box23072_13_gram18_run : box23072_13_gram17_left.bind (run row23072Orientation.signs 1 0x61b5) = box23072_13_gram18_run0 :=
  box23072_13_gram18_run0_eq

private def box23072_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram18_run0 0 0 0 5 (187478418084601) false).map Grid.toRows)
private def box23072_13_gram18_left : Option (Grid 12) := box23072_13_gram18_leftRows.map Grid.ofRows
private theorem box23072_13_gram18_left_eq : splitChild? row23072Orientation.signs box23072_13_gram18_run0 0 0 0 5 (187478418084601) false = box23072_13_gram18_left := by decide +kernel

private def box23072_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram18_run0 0 0 0 5 (187478418084601) true).map Grid.toRows)
private def box23072_13_gram18_right : Option (Grid 12) := box23072_13_gram18_rightRows.map Grid.ofRows
private theorem box23072_13_gram18_right_eq : splitChild? row23072Orientation.signs box23072_13_gram18_run0 0 0 0 5 (187478418084601) true = box23072_13_gram18_right := by decide +kernel

private def box23072_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram18_left.bind (run row23072Orientation.signs 3 0x605265b0b051))).map Grid.toRows)
private def box23072_13_gram19_run0 : Option (Grid 12) := box23072_13_gram19_run0Rows.map Grid.ofRows
private theorem box23072_13_gram19_run0_eq : (box23072_13_gram18_left.bind (run row23072Orientation.signs 3 0x605265b0b051)) = box23072_13_gram19_run0 := by decide +kernel

private theorem box23072_13_gram19_run : box23072_13_gram18_left.bind (run row23072Orientation.signs 3 0x605265b0b051) = box23072_13_gram19_run0 :=
  box23072_13_gram19_run0_eq

private def box23072_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram19_run0 0 0 1 11 (82387224324215) false).map Grid.toRows)
private def box23072_13_gram19_left : Option (Grid 12) := box23072_13_gram19_leftRows.map Grid.ofRows
private theorem box23072_13_gram19_left_eq : splitChild? row23072Orientation.signs box23072_13_gram19_run0 0 0 1 11 (82387224324215) false = box23072_13_gram19_left := by decide +kernel

private def box23072_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram19_run0 0 0 1 11 (82387224324215) true).map Grid.toRows)
private def box23072_13_gram19_right : Option (Grid 12) := box23072_13_gram19_rightRows.map Grid.ofRows
private theorem box23072_13_gram19_right_eq : splitChild? row23072Orientation.signs box23072_13_gram19_run0 0 0 1 11 (82387224324215) true = box23072_13_gram19_right := by decide +kernel

private def box23072_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram19_left.bind (run row23072Orientation.signs 32 0xb094b06440b1b48184bab481b490b96084ba605284b140b1b4a18461b490b960651084baa1b8a1646052a8b1a861405161b06490651061b5a164605286b154b16490651061b5a1b4605265b061b0b490b960b460b051))).map Grid.toRows)
private def box23072_13_gram20_run0 : Option (Grid 12) := box23072_13_gram20_run0Rows.map Grid.ofRows
private theorem box23072_13_gram20_run0_eq : (box23072_13_gram19_left.bind (run row23072Orientation.signs 32 0xb094b06440b1b48184bab481b490b96084ba605284b140b1b4a18461b490b960651084baa1b8a1646052a8b1a861405161b06490651061b5a164605286b154b16490651061b5a1b4605265b061b0b490b960b460b051)) = box23072_13_gram20_run0 := by decide +kernel

private def box23072_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram20_run0.bind (run row23072Orientation.signs 11 0xb094b06440b1b48184bab481b490b96084ba605284b1))).map Grid.toRows)
private def box23072_13_gram20_run32 : Option (Grid 12) := box23072_13_gram20_run32Rows.map Grid.ofRows
private theorem box23072_13_gram20_run32_eq : (box23072_13_gram20_run0.bind (run row23072Orientation.signs 11 0xb094b06440b1b48184bab481b490b96084ba605284b1)) = box23072_13_gram20_run32 := by decide +kernel

private theorem box23072_13_gram20_run : box23072_13_gram19_left.bind (run row23072Orientation.signs 43 0xb094b06440b1b48184bab481b490b96084ba605284b140b1b4a18461b490b960651084baa1b8a1646052a8b1a861405161b06490651061b5a164605286b154b16490651061b5a1b4605265b061b0b490b960b460b051) = box23072_13_gram20_run32 :=
  run_from_eq row23072Orientation.signs 32 11 0xb094b06440b1b48184bab481b490b96084ba605284b140b1b4a18461b490b960651084baa1b8a1646052a8b1a861405161b06490651061b5a164605286b154b16490651061b5a1b4605265b061b0b490b960b460b051 box23072_13_gram20_run0_eq (box23072_13_gram20_run32_eq)

def box23072_13_gram20 : Tree 12 := .close 43 0xb094b06440b1b48184bab481b490b96084ba605284b140b1b4a18461b490b960651084baa1b8a1646052a8b1a861405161b06490651061b5a164605286b154b16490651061b5a1b4605265b061b0b490b960b460b051
private theorem box23072_13_gram20_checked : box23072_13_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram20_run (by decide +kernel)

private def box23072_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram19_right.bind (run row23072Orientation.signs 22 0x54b1b4a1846184baa1b8a8614061b49061b5a164605286b1406161b06490b960651061b5605265b0b05161b0))).map Grid.toRows)
private def box23072_13_gram21_run0 : Option (Grid 12) := box23072_13_gram21_run0Rows.map Grid.ofRows
private theorem box23072_13_gram21_run0_eq : (box23072_13_gram19_right.bind (run row23072Orientation.signs 22 0x54b1b4a1846184baa1b8a8614061b49061b5a164605286b1406161b06490b960651061b5605265b0b05161b0)) = box23072_13_gram21_run0 := by decide +kernel

private theorem box23072_13_gram21_run : box23072_13_gram19_right.bind (run row23072Orientation.signs 22 0x54b1b4a1846184baa1b8a8614061b49061b5a164605286b1406161b06490b960651061b5605265b0b05161b0) = box23072_13_gram21_run0 :=
  box23072_13_gram21_run0_eq

private def box23072_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram21_run0 0 0 0 5 (176737634209115) false).map Grid.toRows)
private def box23072_13_gram21_left : Option (Grid 12) := box23072_13_gram21_leftRows.map Grid.ofRows
private theorem box23072_13_gram21_left_eq : splitChild? row23072Orientation.signs box23072_13_gram21_run0 0 0 0 5 (176737634209115) false = box23072_13_gram21_left := by decide +kernel

private def box23072_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram21_run0 0 0 0 5 (176737634209115) true).map Grid.toRows)
private def box23072_13_gram21_right : Option (Grid 12) := box23072_13_gram21_rightRows.map Grid.ofRows
private theorem box23072_13_gram21_right_eq : splitChild? row23072Orientation.signs box23072_13_gram21_run0 0 0 0 5 (176737634209115) true = box23072_13_gram21_right := by decide +kernel

private def box23072_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram21_left.bind (run row23072Orientation.signs 24 0xb094906464b1b481405184ba61b454b1b481b490649084ba84b1b4a1406161b0b4906490b960a1646052b05140516490))).map Grid.toRows)
private def box23072_13_gram22_run0 : Option (Grid 12) := box23072_13_gram22_run0Rows.map Grid.ofRows
private theorem box23072_13_gram22_run0_eq : (box23072_13_gram21_left.bind (run row23072Orientation.signs 24 0xb094906464b1b481405184ba61b454b1b481b490649084ba84b1b4a1406161b0b4906490b960a1646052b05140516490)) = box23072_13_gram22_run0 := by decide +kernel

private theorem box23072_13_gram22_run : box23072_13_gram21_left.bind (run row23072Orientation.signs 24 0xb094906464b1b481405184ba61b454b1b481b490649084ba84b1b4a1406161b0b4906490b960a1646052b05140516490) = box23072_13_gram22_run0 :=
  box23072_13_gram22_run0_eq

def box23072_13_gram22 : Tree 12 := .close 24 0xb094906464b1b481405184ba61b454b1b481b490649084ba84b1b4a1406161b0b4906490b960a1646052b05140516490
private theorem box23072_13_gram22_checked : box23072_13_gram22.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram22_run (by decide +kernel)

private def box23072_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram21_right.bind (run row23072Orientation.signs 16 0xb094b06440b1b48184bab481b49084ba84b140b1b4a1b4906490b960a164b051))).map Grid.toRows)
private def box23072_13_gram23_run0 : Option (Grid 12) := box23072_13_gram23_run0Rows.map Grid.ofRows
private theorem box23072_13_gram23_run0_eq : (box23072_13_gram21_right.bind (run row23072Orientation.signs 16 0xb094b06440b1b48184bab481b49084ba84b140b1b4a1b4906490b960a164b051)) = box23072_13_gram23_run0 := by decide +kernel

private theorem box23072_13_gram23_run : box23072_13_gram21_right.bind (run row23072Orientation.signs 16 0xb094b06440b1b48184bab481b49084ba84b140b1b4a1b4906490b960a164b051) = box23072_13_gram23_run0 :=
  box23072_13_gram23_run0_eq

def box23072_13_gram23 : Tree 12 := .close 16 0xb094b06440b1b48184bab481b49084ba84b140b1b4a1b4906490b960a164b051
private theorem box23072_13_gram23_checked : box23072_13_gram23.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram23_run (by decide +kernel)

def box23072_13_gram21 : Tree 12 := .split 22 0x54b1b4a1846184baa1b8a8614061b49061b5a164605286b1406161b06490b960651061b5605265b0b05161b0 0 5 (176737634209115) box23072_13_gram22 box23072_13_gram23
private theorem box23072_13_gram21_checked : box23072_13_gram21.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram21_run box23072_13_gram21_left_eq box23072_13_gram21_right_eq box23072_13_gram22_checked box23072_13_gram23_checked

def box23072_13_gram19 : Tree 12 := .split 3 0x605265b0b051 1 11 (82387224324215) box23072_13_gram20 box23072_13_gram21
private theorem box23072_13_gram19_checked : box23072_13_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram19_run box23072_13_gram19_left_eq box23072_13_gram19_right_eq box23072_13_gram20_checked box23072_13_gram21_checked

private theorem box23072_13_gram24_run : box23072_13_gram18_right.bind (run row23072Orientation.signs 0 0x0) = box23072_13_gram18_right :=
  run_from_zero row23072Orientation.signs 0 box23072_13_gram18_right

private def box23072_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram18_right 0 0 1 11 (82387224324215) false).map Grid.toRows)
private def box23072_13_gram24_left : Option (Grid 12) := box23072_13_gram24_leftRows.map Grid.ofRows
private theorem box23072_13_gram24_left_eq : splitChild? row23072Orientation.signs box23072_13_gram18_right 0 0 1 11 (82387224324215) false = box23072_13_gram24_left := by decide +kernel

private def box23072_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram18_right 0 0 1 11 (82387224324215) true).map Grid.toRows)
private def box23072_13_gram24_right : Option (Grid 12) := box23072_13_gram24_rightRows.map Grid.ofRows
private theorem box23072_13_gram24_right_eq : splitChild? row23072Orientation.signs box23072_13_gram18_right 0 0 1 11 (82387224324215) true = box23072_13_gram24_right := by decide +kernel

private def box23072_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram24_left.bind (run row23072Orientation.signs 4 0xa19491b0b960b051))).map Grid.toRows)
private def box23072_13_gram25_run0 : Option (Grid 12) := box23072_13_gram25_run0Rows.map Grid.ofRows
private theorem box23072_13_gram25_run0_eq : (box23072_13_gram24_left.bind (run row23072Orientation.signs 4 0xa19491b0b960b051)) = box23072_13_gram25_run0 := by decide +kernel

private theorem box23072_13_gram25_run : box23072_13_gram24_left.bind (run row23072Orientation.signs 4 0xa19491b0b960b051) = box23072_13_gram25_run0 :=
  box23072_13_gram25_run0_eq

private def box23072_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram25_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23072_13_gram25_left : Option (Grid 12) := box23072_13_gram25_leftRows.map Grid.ofRows
private theorem box23072_13_gram25_left_eq : splitChild? row23072Orientation.signs box23072_13_gram25_run0 0 0 0 5 (198219201960087) false = box23072_13_gram25_left := by decide +kernel

private def box23072_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram25_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23072_13_gram25_right : Option (Grid 12) := box23072_13_gram25_rightRows.map Grid.ofRows
private theorem box23072_13_gram25_right_eq : splitChild? row23072Orientation.signs box23072_13_gram25_run0 0 0 0 5 (198219201960087) true = box23072_13_gram25_right := by decide +kernel

private def box23072_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram25_left.bind (run row23072Orientation.signs 32 0xb094b064605265b140b1b48184ba81baa1b461a4b4a18461b4906490b96084baa1b8a1646052a8b1a861405165b061b0a164605286b154b165b061b0b490b460b051))).map Grid.toRows)
private def box23072_13_gram26_run0 : Option (Grid 12) := box23072_13_gram26_run0Rows.map Grid.ofRows
private theorem box23072_13_gram26_run0_eq : (box23072_13_gram25_left.bind (run row23072Orientation.signs 32 0xb094b064605265b140b1b48184ba81baa1b461a4b4a18461b4906490b96084baa1b8a1646052a8b1a861405165b061b0a164605286b154b165b061b0b490b460b051)) = box23072_13_gram26_run0 := by decide +kernel

private def box23072_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram26_run0.bind (run row23072Orientation.signs 1 0xb094))).map Grid.toRows)
private def box23072_13_gram26_run32 : Option (Grid 12) := box23072_13_gram26_run32Rows.map Grid.ofRows
private theorem box23072_13_gram26_run32_eq : (box23072_13_gram26_run0.bind (run row23072Orientation.signs 1 0xb094)) = box23072_13_gram26_run32 := by decide +kernel

private theorem box23072_13_gram26_run : box23072_13_gram25_left.bind (run row23072Orientation.signs 33 0xb094b064605265b140b1b48184ba81baa1b461a4b4a18461b4906490b96084baa1b8a1646052a8b1a861405165b061b0a164605286b154b165b061b0b490b460b051) = box23072_13_gram26_run32 :=
  run_from_eq row23072Orientation.signs 32 1 0xb094b064605265b140b1b48184ba81baa1b461a4b4a18461b4906490b96084baa1b8a1646052a8b1a861405165b061b0a164605286b154b165b061b0b490b460b051 box23072_13_gram26_run0_eq (box23072_13_gram26_run32_eq)

def box23072_13_gram26 : Tree 12 := .close 33 0xb094b064605265b140b1b48184ba81baa1b461a4b4a18461b4906490b96084baa1b8a1646052a8b1a861405165b061b0a164605286b154b165b061b0b490b460b051
private theorem box23072_13_gram26_checked : box23072_13_gram26.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram26_run (by decide +kernel)

private def box23072_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram25_right.bind (run row23072Orientation.signs 26 0xb094b06440b1b48184ba84b1b4a1a1b8a8618461a16484934351a19498b386b154b143b091b061b0b490b960b460b351b0515310))).map Grid.toRows)
private def box23072_13_gram27_run0 : Option (Grid 12) := box23072_13_gram27_run0Rows.map Grid.ofRows
private theorem box23072_13_gram27_run0_eq : (box23072_13_gram25_right.bind (run row23072Orientation.signs 26 0xb094b06440b1b48184ba84b1b4a1a1b8a8618461a16484934351a19498b386b154b143b091b061b0b490b960b460b351b0515310)) = box23072_13_gram27_run0 := by decide +kernel

private theorem box23072_13_gram27_run : box23072_13_gram25_right.bind (run row23072Orientation.signs 26 0xb094b06440b1b48184ba84b1b4a1a1b8a8618461a16484934351a19498b386b154b143b091b061b0b490b960b460b351b0515310) = box23072_13_gram27_run0 :=
  box23072_13_gram27_run0_eq

def box23072_13_gram27 : Tree 12 := .close 26 0xb094b06440b1b48184ba84b1b4a1a1b8a8618461a16484934351a19498b386b154b143b091b061b0b490b960b460b351b0515310
private theorem box23072_13_gram27_checked : box23072_13_gram27.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram27_run (by decide +kernel)

def box23072_13_gram25 : Tree 12 := .split 4 0xa19491b0b960b051 0 5 (198219201960087) box23072_13_gram26 box23072_13_gram27
private theorem box23072_13_gram25_checked : box23072_13_gram25.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram25_run box23072_13_gram25_left_eq box23072_13_gram25_right_eq box23072_13_gram26_checked box23072_13_gram27_checked

private def box23072_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram24_right.bind (run row23072Orientation.signs 2 0xb960b051))).map Grid.toRows)
private def box23072_13_gram28_run0 : Option (Grid 12) := box23072_13_gram28_run0Rows.map Grid.ofRows
private theorem box23072_13_gram28_run0_eq : (box23072_13_gram24_right.bind (run row23072Orientation.signs 2 0xb960b051)) = box23072_13_gram28_run0 := by decide +kernel

private theorem box23072_13_gram28_run : box23072_13_gram24_right.bind (run row23072Orientation.signs 2 0xb960b051) = box23072_13_gram28_run0 :=
  box23072_13_gram28_run0_eq

private def box23072_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram28_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23072_13_gram28_left : Option (Grid 12) := box23072_13_gram28_leftRows.map Grid.ofRows
private theorem box23072_13_gram28_left_eq : splitChild? row23072Orientation.signs box23072_13_gram28_run0 0 0 0 5 (198219201960087) false = box23072_13_gram28_left := by decide +kernel

private def box23072_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram28_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23072_13_gram28_right : Option (Grid 12) := box23072_13_gram28_rightRows.map Grid.ofRows
private theorem box23072_13_gram28_right_eq : splitChild? row23072Orientation.signs box23072_13_gram28_run0 0 0 0 5 (198219201960087) true = box23072_13_gram28_right := by decide +kernel

private def box23072_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram28_left.bind (run row23072Orientation.signs 32 0xb094b06440b1b481b490649084ba40b1b481b49084ba84b140b1b4a18461b4906490a1b4618486b140b1b4a184baa1b4b490649061a440b1b4a16490a1b8a164a8b1a86140516490a16486b154b140b161b0b4906490b960b460a194605265b091b0b051))).map Grid.toRows)
private def box23072_13_gram29_run0 : Option (Grid 12) := box23072_13_gram29_run0Rows.map Grid.ofRows
private theorem box23072_13_gram29_run0_eq : (box23072_13_gram28_left.bind (run row23072Orientation.signs 32 0xb094b06440b1b481b490649084ba40b1b481b49084ba84b140b1b4a18461b4906490a1b4618486b140b1b4a184baa1b4b490649061a440b1b4a16490a1b8a164a8b1a86140516490a16486b154b140b161b0b4906490b960b460a194605265b091b0b051)) = box23072_13_gram29_run0 := by decide +kernel

private def box23072_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram29_run0.bind (run row23072Orientation.signs 18 0xb094b06440b1b481b490649084ba40b1b481b49084ba84b140b1b4a18461b4906490a1b4))).map Grid.toRows)
private def box23072_13_gram29_run32 : Option (Grid 12) := box23072_13_gram29_run32Rows.map Grid.ofRows
private theorem box23072_13_gram29_run32_eq : (box23072_13_gram29_run0.bind (run row23072Orientation.signs 18 0xb094b06440b1b481b490649084ba40b1b481b49084ba84b140b1b4a18461b4906490a1b4)) = box23072_13_gram29_run32 := by decide +kernel

private theorem box23072_13_gram29_run : box23072_13_gram28_left.bind (run row23072Orientation.signs 50 0xb094b06440b1b481b490649084ba40b1b481b49084ba84b140b1b4a18461b4906490a1b4618486b140b1b4a184baa1b4b490649061a440b1b4a16490a1b8a164a8b1a86140516490a16486b154b140b161b0b4906490b960b460a194605265b091b0b051) = box23072_13_gram29_run32 :=
  run_from_eq row23072Orientation.signs 32 18 0xb094b06440b1b481b490649084ba40b1b481b49084ba84b140b1b4a18461b4906490a1b4618486b140b1b4a184baa1b4b490649061a440b1b4a16490a1b8a164a8b1a86140516490a16486b154b140b161b0b4906490b960b460a194605265b091b0b051 box23072_13_gram29_run0_eq (box23072_13_gram29_run32_eq)

def box23072_13_gram29 : Tree 12 := .close 50 0xb094b06440b1b481b490649084ba40b1b481b49084ba84b140b1b4a18461b4906490a1b4618486b140b1b4a184baa1b4b490649061a440b1b4a16490a1b8a164a8b1a86140516490a16486b154b140b161b0b4906490b960b460a194605265b091b0b051
private theorem box23072_13_gram29_checked : box23072_13_gram29.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram29_run (by decide +kernel)

private def box23072_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram28_right.bind (run row23072Orientation.signs 22 0xa3b03210a3b8a861a16484934351a194a06498b386b154b143b091b061b0b490b960b460b351b05121505310))).map Grid.toRows)
private def box23072_13_gram30_run0 : Option (Grid 12) := box23072_13_gram30_run0Rows.map Grid.ofRows
private theorem box23072_13_gram30_run0_eq : (box23072_13_gram28_right.bind (run row23072Orientation.signs 22 0xa3b03210a3b8a861a16484934351a194a06498b386b154b143b091b061b0b490b960b460b351b05121505310)) = box23072_13_gram30_run0 := by decide +kernel

private theorem box23072_13_gram30_run : box23072_13_gram28_right.bind (run row23072Orientation.signs 22 0xa3b03210a3b8a861a16484934351a194a06498b386b154b143b091b061b0b490b960b460b351b05121505310) = box23072_13_gram30_run0 :=
  box23072_13_gram30_run0_eq

private def box23072_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram30_run0 0 0 1 11 (87857717546404) false).map Grid.toRows)
private def box23072_13_gram30_left : Option (Grid 12) := box23072_13_gram30_leftRows.map Grid.ofRows
private theorem box23072_13_gram30_left_eq : splitChild? row23072Orientation.signs box23072_13_gram30_run0 0 0 1 11 (87857717546404) false = box23072_13_gram30_left := by decide +kernel

private def box23072_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram30_run0 0 0 1 11 (87857717546404) true).map Grid.toRows)
private def box23072_13_gram30_right : Option (Grid 12) := box23072_13_gram30_rightRows.map Grid.ofRows
private theorem box23072_13_gram30_right_eq : splitChild? row23072Orientation.signs box23072_13_gram30_run0 0 0 1 11 (87857717546404) true = box23072_13_gram30_right := by decide +kernel

private def box23072_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram30_left.bind (run row23072Orientation.signs 28 0xb194918498b3815385b1b481b490b94084ba81baa1b440b1b4a1a861846161b0b490b960a1b8a164a13286b1a2b140b1b351b251b05161b0))).map Grid.toRows)
private def box23072_13_gram31_run0 : Option (Grid 12) := box23072_13_gram31_run0Rows.map Grid.ofRows
private theorem box23072_13_gram31_run0_eq : (box23072_13_gram30_left.bind (run row23072Orientation.signs 28 0xb194918498b3815385b1b481b490b94084ba81baa1b440b1b4a1a861846161b0b490b960a1b8a164a13286b1a2b140b1b351b251b05161b0)) = box23072_13_gram31_run0 := by decide +kernel

private theorem box23072_13_gram31_run : box23072_13_gram30_left.bind (run row23072Orientation.signs 28 0xb194918498b3815385b1b481b490b94084ba81baa1b440b1b4a1a861846161b0b490b960a1b8a164a13286b1a2b140b1b351b251b05161b0) = box23072_13_gram31_run0 :=
  box23072_13_gram31_run0_eq

def box23072_13_gram31 : Tree 12 := .close 28 0xb194918498b3815385b1b481b490b94084ba81baa1b440b1b4a1a861846161b0b490b960a1b8a164a13286b1a2b140b1b351b251b05161b0
private theorem box23072_13_gram31_checked : box23072_13_gram31.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram31_run (by decide +kernel)

private def box23072_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram30_right.bind (run row23072Orientation.signs 32 0x1083804343814351803184ba81ba43b8a1b8a1b481b4a8b154b1b481b49084ba84b140b1b4a1b490a1b8a1648453a13254b140b1a8614351a3b061b0b4a0b4906490b960a3b8a2b3a0b354b1a0b140b18461b351b251b051))).map Grid.toRows)
private def box23072_13_gram32_run0 : Option (Grid 12) := box23072_13_gram32_run0Rows.map Grid.ofRows
private theorem box23072_13_gram32_run0_eq : (box23072_13_gram30_right.bind (run row23072Orientation.signs 32 0x1083804343814351803184ba81ba43b8a1b8a1b481b4a8b154b1b481b49084ba84b140b1b4a1b490a1b8a1648453a13254b140b1a8614351a3b061b0b4a0b4906490b960a3b8a2b3a0b354b1a0b140b18461b351b251b051)) = box23072_13_gram32_run0 := by decide +kernel

private def box23072_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram32_run0.bind (run row23072Orientation.signs 12 0x1083804343814351803184ba81ba43b8a1b8a1b481b4a8b1))).map Grid.toRows)
private def box23072_13_gram32_run32 : Option (Grid 12) := box23072_13_gram32_run32Rows.map Grid.ofRows
private theorem box23072_13_gram32_run32_eq : (box23072_13_gram32_run0.bind (run row23072Orientation.signs 12 0x1083804343814351803184ba81ba43b8a1b8a1b481b4a8b1)) = box23072_13_gram32_run32 := by decide +kernel

private theorem box23072_13_gram32_run : box23072_13_gram30_right.bind (run row23072Orientation.signs 44 0x1083804343814351803184ba81ba43b8a1b8a1b481b4a8b154b1b481b49084ba84b140b1b4a1b490a1b8a1648453a13254b140b1a8614351a3b061b0b4a0b4906490b960a3b8a2b3a0b354b1a0b140b18461b351b251b051) = box23072_13_gram32_run32 :=
  run_from_eq row23072Orientation.signs 32 12 0x1083804343814351803184ba81ba43b8a1b8a1b481b4a8b154b1b481b49084ba84b140b1b4a1b490a1b8a1648453a13254b140b1a8614351a3b061b0b4a0b4906490b960a3b8a2b3a0b354b1a0b140b18461b351b251b051 box23072_13_gram32_run0_eq (box23072_13_gram32_run32_eq)

def box23072_13_gram32 : Tree 12 := .close 44 0x1083804343814351803184ba81ba43b8a1b8a1b481b4a8b154b1b481b49084ba84b140b1b4a1b490a1b8a1648453a13254b140b1a8614351a3b061b0b4a0b4906490b960a3b8a2b3a0b354b1a0b140b18461b351b251b051
private theorem box23072_13_gram32_checked : box23072_13_gram32.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram32_run (by decide +kernel)

def box23072_13_gram30 : Tree 12 := .split 22 0xa3b03210a3b8a861a16484934351a194a06498b386b154b143b091b061b0b490b960b460b351b05121505310 1 11 (87857717546404) box23072_13_gram31 box23072_13_gram32
private theorem box23072_13_gram30_checked : box23072_13_gram30.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram30_run box23072_13_gram30_left_eq box23072_13_gram30_right_eq box23072_13_gram31_checked box23072_13_gram32_checked

def box23072_13_gram28 : Tree 12 := .split 2 0xb960b051 0 5 (198219201960087) box23072_13_gram29 box23072_13_gram30
private theorem box23072_13_gram28_checked : box23072_13_gram28.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram28_run box23072_13_gram28_left_eq box23072_13_gram28_right_eq box23072_13_gram29_checked box23072_13_gram30_checked

def box23072_13_gram24 : Tree 12 := .split 0 0x0 1 11 (82387224324215) box23072_13_gram25 box23072_13_gram28
private theorem box23072_13_gram24_checked : box23072_13_gram24.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram24_run box23072_13_gram24_left_eq box23072_13_gram24_right_eq box23072_13_gram25_checked box23072_13_gram28_checked

def box23072_13_gram18 : Tree 12 := .split 1 0x61b5 0 5 (187478418084601) box23072_13_gram19 box23072_13_gram24
theorem box23072_13_gram18_checked : box23072_13_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram18_run box23072_13_gram18_left_eq box23072_13_gram18_right_eq box23072_13_gram19_checked box23072_13_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
