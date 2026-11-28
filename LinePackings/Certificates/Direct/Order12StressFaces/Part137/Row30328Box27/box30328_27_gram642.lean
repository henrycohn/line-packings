module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram641_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_27_gram642_run0 : Option (Grid 12) := box30328_27_gram642_run0Rows.map Grid.ofRows
private theorem box30328_27_gram642_run0_eq : (box30328_27_gram641_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram642_run0 := by decide +kernel

private theorem box30328_27_gram642_run : box30328_27_gram641_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram642_run0 :=
  box30328_27_gram642_run0_eq

private def box30328_27_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram642_run0 0 0 0 7 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram642_left : Option (Grid 12) := box30328_27_gram642_leftRows.map Grid.ofRows
private theorem box30328_27_gram642_left_eq : splitChild? row30328Orientation.signs box30328_27_gram642_run0 0 0 0 7 (141186272924059) false = box30328_27_gram642_left := by decide +kernel

private def box30328_27_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram642_run0 0 0 0 7 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram642_right : Option (Grid 12) := box30328_27_gram642_rightRows.map Grid.ofRows
private theorem box30328_27_gram642_right_eq : splitChild? row30328Orientation.signs box30328_27_gram642_run0 0 0 0 7 (141186272924059) true = box30328_27_gram642_right := by decide +kernel

private def box30328_27_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram642_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_27_gram643_run0 : Option (Grid 12) := box30328_27_gram643_run0Rows.map Grid.ofRows
private theorem box30328_27_gram643_run0_eq : (box30328_27_gram642_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_27_gram643_run0 := by decide +kernel

private theorem box30328_27_gram643_run : box30328_27_gram642_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_27_gram643_run0 :=
  box30328_27_gram643_run0_eq

private def box30328_27_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram643_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram643_left : Option (Grid 12) := box30328_27_gram643_leftRows.map Grid.ofRows
private theorem box30328_27_gram643_left_eq : splitChild? row30328Orientation.signs box30328_27_gram643_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram643_left := by decide +kernel

private def box30328_27_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram643_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram643_right : Option (Grid 12) := box30328_27_gram643_rightRows.map Grid.ofRows
private theorem box30328_27_gram643_right_eq : splitChild? row30328Orientation.signs box30328_27_gram643_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram643_right := by decide +kernel

private def box30328_27_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram643_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram644_run0 : Option (Grid 12) := box30328_27_gram644_run0Rows.map Grid.ofRows
private theorem box30328_27_gram644_run0_eq : (box30328_27_gram643_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75)) = box30328_27_gram644_run0 := by decide +kernel

private theorem box30328_27_gram644_run : box30328_27_gram643_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75) = box30328_27_gram644_run0 :=
  box30328_27_gram644_run0_eq

private def box30328_27_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram644_run0 0 0 0 5 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram644_left : Option (Grid 12) := box30328_27_gram644_leftRows.map Grid.ofRows
private theorem box30328_27_gram644_left_eq : splitChild? row30328Orientation.signs box30328_27_gram644_run0 0 0 0 5 (129890654105473) false = box30328_27_gram644_left := by decide +kernel

private def box30328_27_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram644_run0 0 0 0 5 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram644_right : Option (Grid 12) := box30328_27_gram644_rightRows.map Grid.ofRows
private theorem box30328_27_gram644_right_eq : splitChild? row30328Orientation.signs box30328_27_gram644_run0 0 0 0 5 (129890654105473) true = box30328_27_gram644_right := by decide +kernel

private def box30328_27_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram644_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_27_gram645_run0 : Option (Grid 12) := box30328_27_gram645_run0Rows.map Grid.ofRows
private theorem box30328_27_gram645_run0_eq : (box30328_27_gram644_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_27_gram645_run0 := by decide +kernel

private theorem box30328_27_gram645_run : box30328_27_gram644_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_27_gram645_run0 :=
  box30328_27_gram645_run0_eq

private def box30328_27_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram645_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram645_left : Option (Grid 12) := box30328_27_gram645_leftRows.map Grid.ofRows
private theorem box30328_27_gram645_left_eq : splitChild? row30328Orientation.signs box30328_27_gram645_run0 0 0 0 7 (129890654105473) false = box30328_27_gram645_left := by decide +kernel

private def box30328_27_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram645_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram645_right : Option (Grid 12) := box30328_27_gram645_rightRows.map Grid.ofRows
private theorem box30328_27_gram645_right_eq : splitChild? row30328Orientation.signs box30328_27_gram645_run0 0 0 0 7 (129890654105473) true = box30328_27_gram645_right := by decide +kernel

private def box30328_27_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram645_left.bind (run row30328Orientation.signs 32 0x706360526370762063b865878765658360738732653286b08730321063b882b680b686538053531063b880738753317265b072a0b37063708650321053b7b0738073875365723172a072607265b0b3a072a05310b210321053b7b073a3723172b052b3a0b2103210b073a3723172a0726072b052b271b3a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120))).map Grid.toRows)
private def box30328_27_gram646_run0 : Option (Grid 12) := box30328_27_gram646_run0Rows.map Grid.ofRows
private theorem box30328_27_gram646_run0_eq : (box30328_27_gram645_left.bind (run row30328Orientation.signs 32 0x706360526370762063b865878765658360738732653286b08730321063b882b680b686538053531063b880738753317265b072a0b37063708650321053b7b0738073875365723172a072607265b0b3a072a05310b210321053b7b073a3723172b052b3a0b2103210b073a3723172a0726072b052b271b3a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120)) = box30328_27_gram646_run0 := by decide +kernel

private def box30328_27_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram646_run0.bind (run row30328Orientation.signs 32 0x706360526370762063b865878765658360738732653286b08730321063b882b680b686538053531063b880738753317265b072a0b37063708650321053b7b0738073875365723172a072607265b0b3a072a05310b2103210))).map Grid.toRows)
private def box30328_27_gram646_run32 : Option (Grid 12) := box30328_27_gram646_run32Rows.map Grid.ofRows
private theorem box30328_27_gram646_run32_eq : (box30328_27_gram646_run0.bind (run row30328Orientation.signs 32 0x706360526370762063b865878765658360738732653286b08730321063b882b680b686538053531063b880738753317265b072a0b37063708650321053b7b0738073875365723172a072607265b0b3a072a05310b2103210)) = box30328_27_gram646_run32 := by decide +kernel

private def box30328_27_gram646_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram646_run32.bind (run row30328Orientation.signs 12 0x706360526370762063b865878765658360738732653286b0))).map Grid.toRows)
private def box30328_27_gram646_run64 : Option (Grid 12) := box30328_27_gram646_run64Rows.map Grid.ofRows
private theorem box30328_27_gram646_run64_eq : (box30328_27_gram646_run32.bind (run row30328Orientation.signs 12 0x706360526370762063b865878765658360738732653286b0)) = box30328_27_gram646_run64 := by decide +kernel

private theorem box30328_27_gram646_run : box30328_27_gram645_left.bind (run row30328Orientation.signs 76 0x706360526370762063b865878765658360738732653286b08730321063b882b680b686538053531063b880738753317265b072a0b37063708650321053b7b0738073875365723172a072607265b0b3a072a05310b210321053b7b073a3723172b052b3a0b2103210b073a3723172a0726072b052b271b3a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120) = box30328_27_gram646_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x706360526370762063b865878765658360738732653286b08730321063b882b680b686538053531063b880738753317265b072a0b37063708650321053b7b0738073875365723172a072607265b0b3a072a05310b210321053b7b073a3723172b052b3a0b2103210b073a3723172a0726072b052b271b3a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120 box30328_27_gram646_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x706360526370762063b865878765658360738732653286b08730321063b882b680b686538053531063b880738753317265b072a0b37063708650321053b7b0738073875365723172a072607265b0b3a072a05310b2103210 box30328_27_gram646_run32_eq (box30328_27_gram646_run64_eq))

def box30328_27_gram646 : Tree 12 := .close 76 0x706360526370762063b865878765658360738732653286b08730321063b882b680b686538053531063b880738753317265b072a0b37063708650321053b7b0738073875365723172a072607265b0b3a072a05310b210321053b7b073a3723172b052b3a0b2103210b073a3723172a0726072b052b271b3a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120
private theorem box30328_27_gram646_checked : box30328_27_gram646.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram645_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram646_run (by decide +kernel)

private def box30328_27_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram645_right.bind (run row30328Orientation.signs 32 0x7632321063b8865365b0637031505320321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b052605272a071203120b210b2a7b0a5a07380736572a072327072507230))).map Grid.toRows)
private def box30328_27_gram647_run0 : Option (Grid 12) := box30328_27_gram647_run0Rows.map Grid.ofRows
private theorem box30328_27_gram647_run0_eq : (box30328_27_gram645_right.bind (run row30328Orientation.signs 32 0x7632321063b8865365b0637031505320321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b052605272a071203120b210b2a7b0a5a07380736572a072327072507230)) = box30328_27_gram647_run0 := by decide +kernel

private def box30328_27_gram647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram647_run0.bind (run row30328Orientation.signs 6 0x7632321063b8865365b06370))).map Grid.toRows)
private def box30328_27_gram647_run32 : Option (Grid 12) := box30328_27_gram647_run32Rows.map Grid.ofRows
private theorem box30328_27_gram647_run32_eq : (box30328_27_gram647_run0.bind (run row30328Orientation.signs 6 0x7632321063b8865365b06370)) = box30328_27_gram647_run32 := by decide +kernel

private theorem box30328_27_gram647_run : box30328_27_gram645_right.bind (run row30328Orientation.signs 38 0x7632321063b8865365b0637031505320321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b052605272a071203120b210b2a7b0a5a07380736572a072327072507230) = box30328_27_gram647_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x7632321063b8865365b0637031505320321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b052605272a071203120b210b2a7b0a5a07380736572a072327072507230 box30328_27_gram647_run0_eq (box30328_27_gram647_run32_eq)

def box30328_27_gram647 : Tree 12 := .close 38 0x7632321063b8865365b0637031505320321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b052605272a071203120b210b2a7b0a5a07380736572a072327072507230
private theorem box30328_27_gram647_checked : box30328_27_gram647.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram645_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram647_run (by decide +kernel)

def box30328_27_gram645 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (129890654105473) box30328_27_gram646 box30328_27_gram647
private theorem box30328_27_gram645_checked : box30328_27_gram645.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram644_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram645_run box30328_27_gram645_left_eq box30328_27_gram645_right_eq box30328_27_gram646_checked box30328_27_gram647_checked

private def box30328_27_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram644_right.bind (run row30328Orientation.signs 6 0xa0b5b052b210b0a5b0522150))).map Grid.toRows)
private def box30328_27_gram648_run0 : Option (Grid 12) := box30328_27_gram648_run0Rows.map Grid.ofRows
private theorem box30328_27_gram648_run0_eq : (box30328_27_gram644_right.bind (run row30328Orientation.signs 6 0xa0b5b052b210b0a5b0522150)) = box30328_27_gram648_run0 := by decide +kernel

private theorem box30328_27_gram648_run : box30328_27_gram644_right.bind (run row30328Orientation.signs 6 0xa0b5b052b210b0a5b0522150) = box30328_27_gram648_run0 :=
  box30328_27_gram648_run0_eq

private def box30328_27_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram648_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram648_left : Option (Grid 12) := box30328_27_gram648_leftRows.map Grid.ofRows
private theorem box30328_27_gram648_left_eq : splitChild? row30328Orientation.signs box30328_27_gram648_run0 0 0 0 7 (129890654105473) false = box30328_27_gram648_left := by decide +kernel

private def box30328_27_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram648_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram648_right : Option (Grid 12) := box30328_27_gram648_rightRows.map Grid.ofRows
private theorem box30328_27_gram648_right_eq : splitChild? row30328Orientation.signs box30328_27_gram648_run0 0 0 0 7 (129890654105473) true = box30328_27_gram648_right := by decide +kernel

private def box30328_27_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram648_left.bind (run row30328Orientation.signs 32 0x86508073875353b7b3706370b073b0526052b3a0b2a0b0736572a372b052b3a0b2a072a032a0b073a372a072b052b3a0b2a072a032a0b073a372a072b052b3a0b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a0a372a07272a03270725071203120))).map Grid.toRows)
private def box30328_27_gram649_run0 : Option (Grid 12) := box30328_27_gram649_run0Rows.map Grid.ofRows
private theorem box30328_27_gram649_run0_eq : (box30328_27_gram648_left.bind (run row30328Orientation.signs 32 0x86508073875353b7b3706370b073b0526052b3a0b2a0b0736572a372b052b3a0b2a072a032a0b073a372a072b052b3a0b2a072a032a0b073a372a072b052b3a0b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a0a372a07272a03270725071203120)) = box30328_27_gram649_run0 := by decide +kernel

private def box30328_27_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram649_run0.bind (run row30328Orientation.signs 20 0x86508073875353b7b3706370b073b0526052b3a0b2a0b0736572a372b052b3a0b2a072a032a0b073))).map Grid.toRows)
private def box30328_27_gram649_run32 : Option (Grid 12) := box30328_27_gram649_run32Rows.map Grid.ofRows
private theorem box30328_27_gram649_run32_eq : (box30328_27_gram649_run0.bind (run row30328Orientation.signs 20 0x86508073875353b7b3706370b073b0526052b3a0b2a0b0736572a372b052b3a0b2a072a032a0b073)) = box30328_27_gram649_run32 := by decide +kernel

private theorem box30328_27_gram649_run : box30328_27_gram648_left.bind (run row30328Orientation.signs 52 0x86508073875353b7b3706370b073b0526052b3a0b2a0b0736572a372b052b3a0b2a072a032a0b073a372a072b052b3a0b2a072a032a0b073a372a072b052b3a0b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a0a372a07272a03270725071203120) = box30328_27_gram649_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x86508073875353b7b3706370b073b0526052b3a0b2a0b0736572a372b052b3a0b2a072a032a0b073a372a072b052b3a0b2a072a032a0b073a372a072b052b3a0b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a0a372a07272a03270725071203120 box30328_27_gram649_run0_eq (box30328_27_gram649_run32_eq)

private def box30328_27_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram649_run32 0 0 5 7 (-158351945938245) false).map Grid.toRows)
private def box30328_27_gram649_left : Option (Grid 12) := box30328_27_gram649_leftRows.map Grid.ofRows
private theorem box30328_27_gram649_left_eq : splitChild? row30328Orientation.signs box30328_27_gram649_run32 0 0 5 7 (-158351945938245) false = box30328_27_gram649_left := by decide +kernel

private def box30328_27_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram649_run32 0 0 5 7 (-158351945938245) true).map Grid.toRows)
private def box30328_27_gram649_right : Option (Grid 12) := box30328_27_gram649_rightRows.map Grid.ofRows
private theorem box30328_27_gram649_right_eq : splitChild? row30328Orientation.signs box30328_27_gram649_run32 0 0 5 7 (-158351945938245) true = box30328_27_gram649_right := by decide +kernel

private def box30328_27_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram649_left.bind (run row30328Orientation.signs 23 0x7063605263b8658386b086a0637080b6a0b586738073a8538753a6726052a8b063b8a8b753b7ba75807387536572))).map Grid.toRows)
private def box30328_27_gram650_run0 : Option (Grid 12) := box30328_27_gram650_run0Rows.map Grid.ofRows
private theorem box30328_27_gram650_run0_eq : (box30328_27_gram649_left.bind (run row30328Orientation.signs 23 0x7063605263b8658386b086a0637080b6a0b586738073a8538753a6726052a8b063b8a8b753b7ba75807387536572)) = box30328_27_gram650_run0 := by decide +kernel

private theorem box30328_27_gram650_run : box30328_27_gram649_left.bind (run row30328Orientation.signs 23 0x7063605263b8658386b086a0637080b6a0b586738073a8538753a6726052a8b063b8a8b753b7ba75807387536572) = box30328_27_gram650_run0 :=
  box30328_27_gram650_run0_eq

def box30328_27_gram650 : Tree 12 := .close 23 0x7063605263b8658386b086a0637080b6a0b586738073a8538753a6726052a8b063b8a8b753b7ba75807387536572
private theorem box30328_27_gram650_checked : box30328_27_gram650.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram649_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram650_run (by decide +kernel)

private def box30328_27_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram649_right.bind (run row30328Orientation.signs 24 0x8563865363727632653272a05310321063b8a2b586738753a0723170b21063b853b731b7b3a7a2b5b1a571a5ba75a175))).map Grid.toRows)
private def box30328_27_gram651_run0 : Option (Grid 12) := box30328_27_gram651_run0Rows.map Grid.ofRows
private theorem box30328_27_gram651_run0_eq : (box30328_27_gram649_right.bind (run row30328Orientation.signs 24 0x8563865363727632653272a05310321063b8a2b586738753a0723170b21063b853b731b7b3a7a2b5b1a571a5ba75a175)) = box30328_27_gram651_run0 := by decide +kernel

private theorem box30328_27_gram651_run : box30328_27_gram649_right.bind (run row30328Orientation.signs 24 0x8563865363727632653272a05310321063b8a2b586738753a0723170b21063b853b731b7b3a7a2b5b1a571a5ba75a175) = box30328_27_gram651_run0 :=
  box30328_27_gram651_run0_eq

def box30328_27_gram651 : Tree 12 := .close 24 0x8563865363727632653272a05310321063b8a2b586738753a0723170b21063b853b731b7b3a7a2b5b1a571a5ba75a175
private theorem box30328_27_gram651_checked : box30328_27_gram651.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram649_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram651_run (by decide +kernel)

def box30328_27_gram649 : Tree 12 := .split 52 0x86508073875353b7b3706370b073b0526052b3a0b2a0b0736572a372b052b3a0b2a072a032a0b073a372a072b052b3a0b2a072a032a0b073a372a072b052b3a0b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a0a372a07272a03270725071203120 5 7 (-158351945938245) box30328_27_gram650 box30328_27_gram651
private theorem box30328_27_gram649_checked : box30328_27_gram649.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram648_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram649_run box30328_27_gram649_left_eq box30328_27_gram649_right_eq box30328_27_gram650_checked box30328_27_gram651_checked

private def box30328_27_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram648_right.bind (run row30328Orientation.signs 32 0x7063605263b8658386a0a830531063b853b780b6b073a853a672a3723172a072b0526052b3a0b2a072a032a063708650531053b771a56572a372a1723172a072b0526052b3a072a0a1207120b210b2a7b0a5a07380736572a3723270725072303120))).map Grid.toRows)
private def box30328_27_gram652_run0 : Option (Grid 12) := box30328_27_gram652_run0Rows.map Grid.ofRows
private theorem box30328_27_gram652_run0_eq : (box30328_27_gram648_right.bind (run row30328Orientation.signs 32 0x7063605263b8658386a0a830531063b853b780b6b073a853a672a3723172a072b0526052b3a0b2a072a032a063708650531053b771a56572a372a1723172a072b0526052b3a072a0a1207120b210b2a7b0a5a07380736572a3723270725072303120)) = box30328_27_gram652_run0 := by decide +kernel

private def box30328_27_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram652_run0.bind (run row30328Orientation.signs 17 0x7063605263b8658386a0a830531063b853b780b6b073a853a672a3723172a072b052))).map Grid.toRows)
private def box30328_27_gram652_run32 : Option (Grid 12) := box30328_27_gram652_run32Rows.map Grid.ofRows
private theorem box30328_27_gram652_run32_eq : (box30328_27_gram652_run0.bind (run row30328Orientation.signs 17 0x7063605263b8658386a0a830531063b853b780b6b073a853a672a3723172a072b052)) = box30328_27_gram652_run32 := by decide +kernel

private theorem box30328_27_gram652_run : box30328_27_gram648_right.bind (run row30328Orientation.signs 49 0x7063605263b8658386a0a830531063b853b780b6b073a853a672a3723172a072b0526052b3a0b2a072a032a063708650531053b771a56572a372a1723172a072b0526052b3a072a0a1207120b210b2a7b0a5a07380736572a3723270725072303120) = box30328_27_gram652_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x7063605263b8658386a0a830531063b853b780b6b073a853a672a3723172a072b0526052b3a0b2a072a032a063708650531053b771a56572a372a1723172a072b0526052b3a072a0a1207120b210b2a7b0a5a07380736572a3723270725072303120 box30328_27_gram652_run0_eq (box30328_27_gram652_run32_eq)

def box30328_27_gram652 : Tree 12 := .close 49 0x7063605263b8658386a0a830531063b853b780b6b073a853a672a3723172a072b0526052b3a0b2a072a032a063708650531053b771a56572a372a1723172a072b0526052b3a072a0a1207120b210b2a7b0a5a07380736572a3723270725072303120
private theorem box30328_27_gram652_checked : box30328_27_gram652.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram648_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram652_run (by decide +kernel)

def box30328_27_gram648 : Tree 12 := .split 6 0xa0b5b052b210b0a5b0522150 0 7 (129890654105473) box30328_27_gram649 box30328_27_gram652
private theorem box30328_27_gram648_checked : box30328_27_gram648.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram644_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram648_run box30328_27_gram648_left_eq box30328_27_gram648_right_eq box30328_27_gram649_checked box30328_27_gram652_checked

def box30328_27_gram644 : Tree 12 := .split 4 0xa1b5b2a5b0a5ba75 0 5 (129890654105473) box30328_27_gram645 box30328_27_gram648
private theorem box30328_27_gram644_checked : box30328_27_gram644.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram643_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram644_run box30328_27_gram644_left_eq box30328_27_gram644_right_eq box30328_27_gram645_checked box30328_27_gram648_checked

private def box30328_27_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram643_right.bind (run row30328Orientation.signs 3 0x65a787b5ba75))).map Grid.toRows)
private def box30328_27_gram653_run0 : Option (Grid 12) := box30328_27_gram653_run0Rows.map Grid.ofRows
private theorem box30328_27_gram653_run0_eq : (box30328_27_gram643_right.bind (run row30328Orientation.signs 3 0x65a787b5ba75)) = box30328_27_gram653_run0 := by decide +kernel

private theorem box30328_27_gram653_run : box30328_27_gram643_right.bind (run row30328Orientation.signs 3 0x65a787b5ba75) = box30328_27_gram653_run0 :=
  box30328_27_gram653_run0_eq

private def box30328_27_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram653_run0 0 0 0 5 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram653_left : Option (Grid 12) := box30328_27_gram653_leftRows.map Grid.ofRows
private theorem box30328_27_gram653_left_eq : splitChild? row30328Orientation.signs box30328_27_gram653_run0 0 0 0 5 (129890654105473) false = box30328_27_gram653_left := by decide +kernel

private def box30328_27_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram653_run0 0 0 0 5 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram653_right : Option (Grid 12) := box30328_27_gram653_rightRows.map Grid.ofRows
private theorem box30328_27_gram653_right_eq : splitChild? row30328Orientation.signs box30328_27_gram653_run0 0 0 0 5 (129890654105473) true = box30328_27_gram653_right := by decide +kernel

private def box30328_27_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram653_left.bind (run row30328Orientation.signs 9 0x72a03120a0b571a5b052a1b7b2a671202150))).map Grid.toRows)
private def box30328_27_gram654_run0 : Option (Grid 12) := box30328_27_gram654_run0Rows.map Grid.ofRows
private theorem box30328_27_gram654_run0_eq : (box30328_27_gram653_left.bind (run row30328Orientation.signs 9 0x72a03120a0b571a5b052a1b7b2a671202150)) = box30328_27_gram654_run0 := by decide +kernel

private theorem box30328_27_gram654_run : box30328_27_gram653_left.bind (run row30328Orientation.signs 9 0x72a03120a0b571a5b052a1b7b2a671202150) = box30328_27_gram654_run0 :=
  box30328_27_gram654_run0_eq

private def box30328_27_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram654_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram654_left : Option (Grid 12) := box30328_27_gram654_leftRows.map Grid.ofRows
private theorem box30328_27_gram654_left_eq : splitChild? row30328Orientation.signs box30328_27_gram654_run0 0 0 0 7 (129890654105473) false = box30328_27_gram654_left := by decide +kernel

private def box30328_27_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram654_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram654_right : Option (Grid 12) := box30328_27_gram654_rightRows.map Grid.ofRows
private theorem box30328_27_gram654_right_eq : splitChild? row30328Orientation.signs box30328_27_gram654_run0 0 0 0 7 (129890654105473) true = box30328_27_gram654_right := by decide +kernel

private def box30328_27_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram654_left.bind (run row30328Orientation.signs 14 0x207570a3a372a072507272a0a27032707250a072725172a071507120))).map Grid.toRows)
private def box30328_27_gram655_run0 : Option (Grid 12) := box30328_27_gram655_run0Rows.map Grid.ofRows
private theorem box30328_27_gram655_run0_eq : (box30328_27_gram654_left.bind (run row30328Orientation.signs 14 0x207570a3a372a072507272a0a27032707250a072725172a071507120)) = box30328_27_gram655_run0 := by decide +kernel

private theorem box30328_27_gram655_run : box30328_27_gram654_left.bind (run row30328Orientation.signs 14 0x207570a3a372a072507272a0a27032707250a072725172a071507120) = box30328_27_gram655_run0 :=
  box30328_27_gram655_run0_eq

def box30328_27_gram655 : Tree 12 := .close 14 0x207570a3a372a072507272a0a27032707250a072725172a071507120
private theorem box30328_27_gram655_checked : box30328_27_gram655.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram654_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram655_run (by decide +kernel)

private def box30328_27_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram654_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6b07386538053657263726072b05272a0b370b3105310b210321063b853b731b7a2b5b3a5b1a571a5a175a372a172a072b05272a0327086505320a1207120b210b3a753a7b2a7b0a772a6a0738073a6726572a372a072607232707230))).map Grid.toRows)
private def box30328_27_gram656_run0 : Option (Grid 12) := box30328_27_gram656_run0Rows.map Grid.ofRows
private theorem box30328_27_gram656_run0_eq : (box30328_27_gram654_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6b07386538053657263726072b05272a0b370b3105310b210321063b853b731b7a2b5b3a5b1a571a5a175a372a172a072b05272a0327086505320a1207120b210b3a753a7b2a7b0a772a6a0738073a6726572a372a072607232707230)) = box30328_27_gram656_run0 := by decide +kernel

private def box30328_27_gram656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram656_run0.bind (run row30328Orientation.signs 18 0x763063b860b880b6b07386538053657263726072b05272a0b370b3105310b210321063b8))).map Grid.toRows)
private def box30328_27_gram656_run32 : Option (Grid 12) := box30328_27_gram656_run32Rows.map Grid.ofRows
private theorem box30328_27_gram656_run32_eq : (box30328_27_gram656_run0.bind (run row30328Orientation.signs 18 0x763063b860b880b6b07386538053657263726072b05272a0b370b3105310b210321063b8)) = box30328_27_gram656_run32 := by decide +kernel

private theorem box30328_27_gram656_run : box30328_27_gram654_right.bind (run row30328Orientation.signs 50 0x763063b860b880b6b07386538053657263726072b05272a0b370b3105310b210321063b853b731b7a2b5b3a5b1a571a5a175a372a172a072b05272a0327086505320a1207120b210b3a753a7b2a7b0a772a6a0738073a6726572a372a072607232707230) = box30328_27_gram656_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x763063b860b880b6b07386538053657263726072b05272a0b370b3105310b210321063b853b731b7a2b5b3a5b1a571a5a175a372a172a072b05272a0327086505320a1207120b210b3a753a7b2a7b0a772a6a0738073a6726572a372a072607232707230 box30328_27_gram656_run0_eq (box30328_27_gram656_run32_eq)

def box30328_27_gram656 : Tree 12 := .close 50 0x763063b860b880b6b07386538053657263726072b05272a0b370b3105310b210321063b853b731b7a2b5b3a5b1a571a5a175a372a172a072b05272a0327086505320a1207120b210b3a753a7b2a7b0a772a6a0738073a6726572a372a072607232707230
private theorem box30328_27_gram656_checked : box30328_27_gram656.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram654_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram656_run (by decide +kernel)

def box30328_27_gram654 : Tree 12 := .split 9 0x72a03120a0b571a5b052a1b7b2a671202150 0 7 (129890654105473) box30328_27_gram655 box30328_27_gram656
private theorem box30328_27_gram654_checked : box30328_27_gram654.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram653_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram654_run box30328_27_gram654_left_eq box30328_27_gram654_right_eq box30328_27_gram655_checked box30328_27_gram656_checked

private def box30328_27_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram653_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052b2a62150))).map Grid.toRows)
private def box30328_27_gram657_run0 : Option (Grid 12) := box30328_27_gram657_run0Rows.map Grid.ofRows
private theorem box30328_27_gram657_run0_eq : (box30328_27_gram653_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052b2a62150)) = box30328_27_gram657_run0 := by decide +kernel

private theorem box30328_27_gram657_run : box30328_27_gram653_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052b2a62150) = box30328_27_gram657_run0 :=
  box30328_27_gram657_run0_eq

private def box30328_27_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram657_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram657_left : Option (Grid 12) := box30328_27_gram657_leftRows.map Grid.ofRows
private theorem box30328_27_gram657_left_eq : splitChild? row30328Orientation.signs box30328_27_gram657_run0 0 0 0 7 (129890654105473) false = box30328_27_gram657_left := by decide +kernel

private def box30328_27_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram657_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram657_right : Option (Grid 12) := box30328_27_gram657_rightRows.map Grid.ofRows
private theorem box30328_27_gram657_right_eq : splitChild? row30328Orientation.signs box30328_27_gram657_run0 0 0 0 7 (129890654105473) true = box30328_27_gram657_right := by decide +kernel

private def box30328_27_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram657_left.bind (run row30328Orientation.signs 32 0x653263b853b78675b3756583867387536572637272a05310321063b853b7b3a586756572a372a07272a0317053103210a2b5b275317272a032a0b210b1a571a5a372a07272a032703120a1b7b3a7b0a7a07272a07120))).map Grid.toRows)
private def box30328_27_gram658_run0 : Option (Grid 12) := box30328_27_gram658_run0Rows.map Grid.ofRows
private theorem box30328_27_gram658_run0_eq : (box30328_27_gram657_left.bind (run row30328Orientation.signs 32 0x653263b853b78675b3756583867387536572637272a05310321063b853b7b3a586756572a372a07272a0317053103210a2b5b275317272a032a0b210b1a571a5a372a07272a032703120a1b7b3a7b0a7a07272a07120)) = box30328_27_gram658_run0 := by decide +kernel

private def box30328_27_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram658_run0.bind (run row30328Orientation.signs 11 0x653263b853b78675b3756583867387536572637272a0))).map Grid.toRows)
private def box30328_27_gram658_run32 : Option (Grid 12) := box30328_27_gram658_run32Rows.map Grid.ofRows
private theorem box30328_27_gram658_run32_eq : (box30328_27_gram658_run0.bind (run row30328Orientation.signs 11 0x653263b853b78675b3756583867387536572637272a0)) = box30328_27_gram658_run32 := by decide +kernel

private theorem box30328_27_gram658_run : box30328_27_gram657_left.bind (run row30328Orientation.signs 43 0x653263b853b78675b3756583867387536572637272a05310321063b853b7b3a586756572a372a07272a0317053103210a2b5b275317272a032a0b210b1a571a5a372a07272a032703120a1b7b3a7b0a7a07272a07120) = box30328_27_gram658_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x653263b853b78675b3756583867387536572637272a05310321063b853b7b3a586756572a372a07272a0317053103210a2b5b275317272a032a0b210b1a571a5a372a07272a032703120a1b7b3a7b0a7a07272a07120 box30328_27_gram658_run0_eq (box30328_27_gram658_run32_eq)

def box30328_27_gram658 : Tree 12 := .close 43 0x653263b853b78675b3756583867387536572637272a05310321063b853b7b3a586756572a372a07272a0317053103210a2b5b275317272a032a0b210b1a571a5a372a07272a032703120a1b7b3a7b0a7a07272a07120
private theorem box30328_27_gram658_checked : box30328_27_gram658.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram657_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram658_run (by decide +kernel)

private def box30328_27_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram657_right.bind (run row30328Orientation.signs 32 0xa320a3b732a772868276a2b5b3a58765b26565838763875386538253a3726372653272a0873082305310b210321063b853b782b680b6a2b5b275b0733172a0726072b052b271b3a072a032a08650b1a571a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a0738073a07232707230))).map Grid.toRows)
private def box30328_27_gram659_run0 : Option (Grid 12) := box30328_27_gram659_run0Rows.map Grid.ofRows
private theorem box30328_27_gram659_run0_eq : (box30328_27_gram657_right.bind (run row30328Orientation.signs 32 0xa320a3b732a772868276a2b5b3a58765b26565838763875386538253a3726372653272a0873082305310b210321063b853b782b680b6a2b5b275b0733172a0726072b052b271b3a072a032a08650b1a571a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a0738073a07232707230)) = box30328_27_gram659_run0 := by decide +kernel

private def box30328_27_gram659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram659_run0.bind (run row30328Orientation.signs 28 0xa320a3b732a772868276a2b5b3a58765b26565838763875386538253a3726372653272a0873082305310b210321063b853b782b680b6a2b5))).map Grid.toRows)
private def box30328_27_gram659_run32 : Option (Grid 12) := box30328_27_gram659_run32Rows.map Grid.ofRows
private theorem box30328_27_gram659_run32_eq : (box30328_27_gram659_run0.bind (run row30328Orientation.signs 28 0xa320a3b732a772868276a2b5b3a58765b26565838763875386538253a3726372653272a0873082305310b210321063b853b782b680b6a2b5)) = box30328_27_gram659_run32 := by decide +kernel

private theorem box30328_27_gram659_run : box30328_27_gram657_right.bind (run row30328Orientation.signs 60 0xa320a3b732a772868276a2b5b3a58765b26565838763875386538253a3726372653272a0873082305310b210321063b853b782b680b6a2b5b275b0733172a0726072b052b271b3a072a032a08650b1a571a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a0738073a07232707230) = box30328_27_gram659_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0xa320a3b732a772868276a2b5b3a58765b26565838763875386538253a3726372653272a0873082305310b210321063b853b782b680b6a2b5b275b0733172a0726072b052b271b3a072a032a08650b1a571a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a0738073a07232707230 box30328_27_gram659_run0_eq (box30328_27_gram659_run32_eq)

def box30328_27_gram659 : Tree 12 := .close 60 0xa320a3b732a772868276a2b5b3a58765b26565838763875386538253a3726372653272a0873082305310b210321063b853b782b680b6a2b5b275b0733172a0726072b052b271b3a072a032a08650b1a571a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a0738073a07232707230
private theorem box30328_27_gram659_checked : box30328_27_gram659.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram657_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram659_run (by decide +kernel)

def box30328_27_gram657 : Tree 12 := .split 5 0x72a0a0b5b052b2a62150 0 7 (129890654105473) box30328_27_gram658 box30328_27_gram659
private theorem box30328_27_gram657_checked : box30328_27_gram657.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram653_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram657_run box30328_27_gram657_left_eq box30328_27_gram657_right_eq box30328_27_gram658_checked box30328_27_gram659_checked

def box30328_27_gram653 : Tree 12 := .split 3 0x65a787b5ba75 0 5 (129890654105473) box30328_27_gram654 box30328_27_gram657
private theorem box30328_27_gram653_checked : box30328_27_gram653.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram643_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram653_run box30328_27_gram653_left_eq box30328_27_gram653_right_eq box30328_27_gram654_checked box30328_27_gram657_checked

def box30328_27_gram643 : Tree 12 := .split 2 0x63723270 5 7 (-148230337958779) box30328_27_gram644 box30328_27_gram653
private theorem box30328_27_gram643_checked : box30328_27_gram643.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram642_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram643_run box30328_27_gram643_left_eq box30328_27_gram643_right_eq box30328_27_gram644_checked box30328_27_gram653_checked

private def box30328_27_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram642_right.bind (run row30328Orientation.signs 11 0x605260a26572a372637272a6a0738073a67232707230))).map Grid.toRows)
private def box30328_27_gram660_run0 : Option (Grid 12) := box30328_27_gram660_run0Rows.map Grid.ofRows
private theorem box30328_27_gram660_run0_eq : (box30328_27_gram642_right.bind (run row30328Orientation.signs 11 0x605260a26572a372637272a6a0738073a67232707230)) = box30328_27_gram660_run0 := by decide +kernel

private theorem box30328_27_gram660_run : box30328_27_gram642_right.bind (run row30328Orientation.signs 11 0x605260a26572a372637272a6a0738073a67232707230) = box30328_27_gram660_run0 :=
  box30328_27_gram660_run0_eq

private def box30328_27_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram660_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram660_left : Option (Grid 12) := box30328_27_gram660_leftRows.map Grid.ofRows
private theorem box30328_27_gram660_left_eq : splitChild? row30328Orientation.signs box30328_27_gram660_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram660_left := by decide +kernel

private def box30328_27_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram660_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram660_right : Option (Grid 12) := box30328_27_gram660_rightRows.map Grid.ofRows
private theorem box30328_27_gram660_right_eq : splitChild? row30328Orientation.signs box30328_27_gram660_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram660_right := by decide +kernel

private def box30328_27_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram660_left.bind (run row30328Orientation.signs 32 0xb086b08380736073805287b086b086508250823063b882b680b68073b05287b086a0b3a0b2a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572))).map Grid.toRows)
private def box30328_27_gram661_run0 : Option (Grid 12) := box30328_27_gram661_run0Rows.map Grid.ofRows
private theorem box30328_27_gram661_run0_eq : (box30328_27_gram660_left.bind (run row30328Orientation.signs 32 0xb086b08380736073805287b086b086508250823063b882b680b68073b05287b086a0b3a0b2a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572)) = box30328_27_gram661_run0 := by decide +kernel

private theorem box30328_27_gram661_run : box30328_27_gram660_left.bind (run row30328Orientation.signs 32 0xb086b08380736073805287b086b086508250823063b882b680b68073b05287b086a0b3a0b2a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572) = box30328_27_gram661_run0 :=
  box30328_27_gram661_run0_eq

def box30328_27_gram661 : Tree 12 := .close 32 0xb086b08380736073805287b086b086508250823063b882b680b68073b05287b086a0b3a0b2a0a850a83080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572
private theorem box30328_27_gram661_checked : box30328_27_gram661.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram660_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram661_run (by decide +kernel)

private def box30328_27_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram660_right.bind (run row30328Orientation.signs 32 0x5320538732878576827676858675876587323270726082507620652053b782b6867560738052873063b882b68052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b0a7b2a687b5ba75))).map Grid.toRows)
private def box30328_27_gram662_run0 : Option (Grid 12) := box30328_27_gram662_run0Rows.map Grid.ofRows
private theorem box30328_27_gram662_run0_eq : (box30328_27_gram660_right.bind (run row30328Orientation.signs 32 0x5320538732878576827676858675876587323270726082507620652053b782b6867560738052873063b882b68052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b0a7b2a687b5ba75)) = box30328_27_gram662_run0 := by decide +kernel

private def box30328_27_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram662_run0.bind (run row30328Orientation.signs 6 0x532053873287857682767685))).map Grid.toRows)
private def box30328_27_gram662_run32 : Option (Grid 12) := box30328_27_gram662_run32Rows.map Grid.ofRows
private theorem box30328_27_gram662_run32_eq : (box30328_27_gram662_run0.bind (run row30328Orientation.signs 6 0x532053873287857682767685)) = box30328_27_gram662_run32 := by decide +kernel

private theorem box30328_27_gram662_run : box30328_27_gram660_right.bind (run row30328Orientation.signs 38 0x5320538732878576827676858675876587323270726082507620652053b782b6867560738052873063b882b68052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b0a7b2a687b5ba75) = box30328_27_gram662_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x5320538732878576827676858675876587323270726082507620652053b782b6867560738052873063b882b68052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b0a7b2a687b5ba75 box30328_27_gram662_run0_eq (box30328_27_gram662_run32_eq)

def box30328_27_gram662 : Tree 12 := .close 38 0x5320538732878576827676858675876587323270726082507620652053b782b6867560738052873063b882b68052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b0a7b2a687b5ba75
private theorem box30328_27_gram662_checked : box30328_27_gram662.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram660_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram662_run (by decide +kernel)

def box30328_27_gram660 : Tree 12 := .split 11 0x605260a26572a372637272a6a0738073a67232707230 5 7 (-148230337958779) box30328_27_gram661 box30328_27_gram662
private theorem box30328_27_gram660_checked : box30328_27_gram660.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram642_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram660_run box30328_27_gram660_left_eq box30328_27_gram660_right_eq box30328_27_gram661_checked box30328_27_gram662_checked

def box30328_27_gram642 : Tree 12 := .split 1 0x2150 0 7 (141186272924059) box30328_27_gram643 box30328_27_gram660
theorem box30328_27_gram642_checked : box30328_27_gram642.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram641_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram642_run box30328_27_gram642_left_eq box30328_27_gram642_right_eq box30328_27_gram643_checked box30328_27_gram660_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
