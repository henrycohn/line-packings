module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram233_run : box17503_2_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram1_right

private def box17503_2_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1_right 0 0 1 8 (95603459572557) false).map Grid.toRows)
private def box17503_2_gram233_left : Option (Grid 11) := box17503_2_gram233_leftRows.map Grid.ofRows
private theorem box17503_2_gram233_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1_right 0 0 1 8 (95603459572557) false = box17503_2_gram233_left := by decide +kernel

private def box17503_2_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1_right 0 0 1 8 (95603459572557) true).map Grid.toRows)
private def box17503_2_gram233_right : Option (Grid 11) := box17503_2_gram233_rightRows.map Grid.ofRows
private theorem box17503_2_gram233_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1_right 0 0 1 8 (95603459572557) true = box17503_2_gram233_right := by decide +kernel

private def box17503_2_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram233_left.bind (run row17503Orientation.signs 8 0x873181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a387a87187a1))).map Grid.toRows)
private def box17503_2_gram234_run0 : Option (Grid 11) := box17503_2_gram234_run0Rows.map Grid.ofRows
private theorem box17503_2_gram234_run0_eq : (box17503_2_gram233_left.bind (run row17503Orientation.signs 8 0x873181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a387a87187a1)) = box17503_2_gram234_run0 := by decide +kernel

private def box17503_2_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram234_run0.bind (run row17503Orientation.signs 8 0x873181a7a18787a3a871a38787a3a871))).map Grid.toRows)
private def box17503_2_gram234_run8 : Option (Grid 11) := box17503_2_gram234_run8Rows.map Grid.ofRows
private theorem box17503_2_gram234_run8_eq : (box17503_2_gram234_run0.bind (run row17503Orientation.signs 8 0x873181a7a18787a3a871a38787a3a871)) = box17503_2_gram234_run8 := by decide +kernel

private theorem box17503_2_gram234_run : box17503_2_gram233_left.bind (run row17503Orientation.signs 16 0x873181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a387a87187a1) = box17503_2_gram234_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x873181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a387a87187a1 box17503_2_gram234_run0_eq (box17503_2_gram234_run8_eq)

def box17503_2_gram234 : Tree 11 := .close 16 0x873181a7a18787a3a871a38787a3a871a38787a3a871a38787a3a387a87187a1
private theorem box17503_2_gram234_checked : box17503_2_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram233_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram234_run (by decide +kernel)

private theorem box17503_2_gram235_run : box17503_2_gram233_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram233_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram233_right

private def box17503_2_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram233_right 0 0 8 10 (-40569534647558) false).map Grid.toRows)
private def box17503_2_gram235_left : Option (Grid 11) := box17503_2_gram235_leftRows.map Grid.ofRows
private theorem box17503_2_gram235_left_eq : splitChild? row17503Orientation.signs box17503_2_gram233_right 0 0 8 10 (-40569534647558) false = box17503_2_gram235_left := by decide +kernel

private def box17503_2_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram233_right 0 0 8 10 (-40569534647558) true).map Grid.toRows)
private def box17503_2_gram235_right : Option (Grid 11) := box17503_2_gram235_rightRows.map Grid.ofRows
private theorem box17503_2_gram235_right_eq : splitChild? row17503Orientation.signs box17503_2_gram233_right 0 0 8 10 (-40569534647558) true = box17503_2_gram235_right := by decide +kernel

private theorem box17503_2_gram236_run : box17503_2_gram235_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram235_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram235_left

private def box17503_2_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram235_left 0 0 1 10 (40569534647557) false).map Grid.toRows)
private def box17503_2_gram236_left : Option (Grid 11) := box17503_2_gram236_leftRows.map Grid.ofRows
private theorem box17503_2_gram236_left_eq : splitChild? row17503Orientation.signs box17503_2_gram235_left 0 0 1 10 (40569534647557) false = box17503_2_gram236_left := by decide +kernel

private def box17503_2_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram235_left 0 0 1 10 (40569534647557) true).map Grid.toRows)
private def box17503_2_gram236_right : Option (Grid 11) := box17503_2_gram236_rightRows.map Grid.ofRows
private theorem box17503_2_gram236_right_eq : splitChild? row17503Orientation.signs box17503_2_gram235_left 0 0 1 10 (40569534647557) true = box17503_2_gram236_right := by decide +kernel

private theorem box17503_2_gram237_run : box17503_2_gram236_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram236_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram236_left

private def box17503_2_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram236_left 0 0 1 8 (145555394350447) false).map Grid.toRows)
private def box17503_2_gram237_left : Option (Grid 11) := box17503_2_gram237_leftRows.map Grid.ofRows
private theorem box17503_2_gram237_left_eq : splitChild? row17503Orientation.signs box17503_2_gram236_left 0 0 1 8 (145555394350447) false = box17503_2_gram237_left := by decide +kernel

private def box17503_2_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram236_left 0 0 1 8 (145555394350447) true).map Grid.toRows)
private def box17503_2_gram237_right : Option (Grid 11) := box17503_2_gram237_rightRows.map Grid.ofRows
private theorem box17503_2_gram237_right_eq : splitChild? row17503Orientation.signs box17503_2_gram236_left 0 0 1 8 (145555394350447) true = box17503_2_gram237_right := by decide +kernel

private def box17503_2_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram237_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_2_gram238_run0 : Option (Grid 11) := box17503_2_gram238_run0Rows.map Grid.ofRows
private theorem box17503_2_gram238_run0_eq : (box17503_2_gram237_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_2_gram238_run0 := by decide +kernel

private theorem box17503_2_gram238_run : box17503_2_gram237_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_2_gram238_run0 :=
  box17503_2_gram238_run0_eq

def box17503_2_gram238 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_2_gram238_checked : box17503_2_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram237_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram238_run (by decide +kernel)

private theorem box17503_2_gram239_run : box17503_2_gram237_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram237_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram237_right

private def box17503_2_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram237_right 0 0 1 10 (14746568900760) false).map Grid.toRows)
private def box17503_2_gram239_left : Option (Grid 11) := box17503_2_gram239_leftRows.map Grid.ofRows
private theorem box17503_2_gram239_left_eq : splitChild? row17503Orientation.signs box17503_2_gram237_right 0 0 1 10 (14746568900760) false = box17503_2_gram239_left := by decide +kernel

private def box17503_2_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram237_right 0 0 1 10 (14746568900760) true).map Grid.toRows)
private def box17503_2_gram239_right : Option (Grid 11) := box17503_2_gram239_rightRows.map Grid.ofRows
private theorem box17503_2_gram239_right_eq : splitChild? row17503Orientation.signs box17503_2_gram237_right 0 0 1 10 (14746568900760) true = box17503_2_gram239_right := by decide +kernel

private def box17503_2_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram239_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_2_gram240_run0 : Option (Grid 11) := box17503_2_gram240_run0Rows.map Grid.ofRows
private theorem box17503_2_gram240_run0_eq : (box17503_2_gram239_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_2_gram240_run0 := by decide +kernel

private theorem box17503_2_gram240_run : box17503_2_gram239_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_2_gram240_run0 :=
  box17503_2_gram240_run0_eq

def box17503_2_gram240 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_2_gram240_checked : box17503_2_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram239_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram240_run (by decide +kernel)

private theorem box17503_2_gram241_run : box17503_2_gram239_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram239_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram239_right

private def box17503_2_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram239_right 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram241_left : Option (Grid 11) := box17503_2_gram241_leftRows.map Grid.ofRows
private theorem box17503_2_gram241_left_eq : splitChild? row17503Orientation.signs box17503_2_gram239_right 0 0 8 10 (-66392500394355) false = box17503_2_gram241_left := by decide +kernel

private def box17503_2_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram239_right 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram241_right : Option (Grid 11) := box17503_2_gram241_rightRows.map Grid.ofRows
private theorem box17503_2_gram241_right_eq : splitChild? row17503Orientation.signs box17503_2_gram239_right 0 0 8 10 (-66392500394355) true = box17503_2_gram241_right := by decide +kernel

private def box17503_2_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram241_left.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a19781a25121a0a980a25091a851a850a881a7a1875187a0875087708387a17481a87187318431803175a871a881a787a3a381))).map Grid.toRows)
private def box17503_2_gram242_run0 : Option (Grid 11) := box17503_2_gram242_run0Rows.map Grid.ofRows
private theorem box17503_2_gram242_run0_eq : (box17503_2_gram241_left.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a19781a25121a0a980a25091a851a850a881a7a1875187a0875087708387a17481a87187318431803175a871a881a787a3a381)) = box17503_2_gram242_run0 := by decide +kernel

private def box17503_2_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram242_run0.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a19781a25121a0a980a25091a851a850a881a7a1875187a0875087708387a17481a871))).map Grid.toRows)
private def box17503_2_gram242_run8 : Option (Grid 11) := box17503_2_gram242_run8Rows.map Grid.ofRows
private theorem box17503_2_gram242_run8_eq : (box17503_2_gram242_run0.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a19781a25121a0a980a25091a851a850a881a7a1875187a0875087708387a17481a871)) = box17503_2_gram242_run8 := by decide +kernel

private def box17503_2_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram242_run8.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a19781a25121a0a980a25091a851a850a881a7))).map Grid.toRows)
private def box17503_2_gram242_run16 : Option (Grid 11) := box17503_2_gram242_run16Rows.map Grid.ofRows
private theorem box17503_2_gram242_run16_eq : (box17503_2_gram242_run8.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a19781a25121a0a980a25091a851a850a881a7)) = box17503_2_gram242_run16 := by decide +kernel

private def box17503_2_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram242_run16.bind (run row17503Orientation.signs 7 0x9784976284a174a192a172a19781))).map Grid.toRows)
private def box17503_2_gram242_run24 : Option (Grid 11) := box17503_2_gram242_run24Rows.map Grid.ofRows
private theorem box17503_2_gram242_run24_eq : (box17503_2_gram242_run16.bind (run row17503Orientation.signs 7 0x9784976284a174a192a172a19781)) = box17503_2_gram242_run24 := by decide +kernel

private theorem box17503_2_gram242_run : box17503_2_gram241_left.bind (run row17503Orientation.signs 31 0x9784976284a174a192a172a19781a25121a0a980a25091a851a850a881a7a1875187a0875087708387a17481a87187318431803175a871a881a787a3a381) = box17503_2_gram242_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9784976284a174a192a172a19781a25121a0a980a25091a851a850a881a7a1875187a0875087708387a17481a87187318431803175a871a881a787a3a381 box17503_2_gram242_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9784976284a174a192a172a19781a25121a0a980a25091a851a850a881a7a1875187a0875087708387a17481a871 box17503_2_gram242_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9784976284a174a192a172a19781a25121a0a980a25091a851a850a881a7 box17503_2_gram242_run16_eq (box17503_2_gram242_run24_eq)))

def box17503_2_gram242 : Tree 11 := .close 31 0x9784976284a174a192a172a19781a25121a0a980a25091a851a850a881a7a1875187a0875087708387a17481a87187318431803175a871a881a787a3a381
private theorem box17503_2_gram242_checked : box17503_2_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram241_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram242_run (by decide +kernel)

private def box17503_2_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram241_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_2_gram243_run0 : Option (Grid 11) := box17503_2_gram243_run0Rows.map Grid.ofRows
private theorem box17503_2_gram243_run0_eq : (box17503_2_gram241_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_2_gram243_run0 := by decide +kernel

private theorem box17503_2_gram243_run : box17503_2_gram241_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_2_gram243_run0 :=
  box17503_2_gram243_run0_eq

def box17503_2_gram243 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_2_gram243_checked : box17503_2_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram241_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram243_run (by decide +kernel)

def box17503_2_gram241 : Tree 11 := .split 0 0x0 8 10 (-66392500394355) box17503_2_gram242 box17503_2_gram243
private theorem box17503_2_gram241_checked : box17503_2_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram239_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram241_run box17503_2_gram241_left_eq box17503_2_gram241_right_eq box17503_2_gram242_checked box17503_2_gram243_checked

def box17503_2_gram239 : Tree 11 := .split 0 0x0 1 10 (14746568900760) box17503_2_gram240 box17503_2_gram241
private theorem box17503_2_gram239_checked : box17503_2_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram237_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram239_run box17503_2_gram239_left_eq box17503_2_gram239_right_eq box17503_2_gram240_checked box17503_2_gram241_checked

def box17503_2_gram237 : Tree 11 := .split 0 0x0 1 8 (145555394350447) box17503_2_gram238 box17503_2_gram239
private theorem box17503_2_gram237_checked : box17503_2_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram236_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram237_run box17503_2_gram237_left_eq box17503_2_gram237_right_eq box17503_2_gram238_checked box17503_2_gram239_checked

private theorem box17503_2_gram244_run : box17503_2_gram236_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram236_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram236_right

private def box17503_2_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram236_right 0 0 1 8 (145555394350447) false).map Grid.toRows)
private def box17503_2_gram244_left : Option (Grid 11) := box17503_2_gram244_leftRows.map Grid.ofRows
private theorem box17503_2_gram244_left_eq : splitChild? row17503Orientation.signs box17503_2_gram236_right 0 0 1 8 (145555394350447) false = box17503_2_gram244_left := by decide +kernel

private def box17503_2_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram236_right 0 0 1 8 (145555394350447) true).map Grid.toRows)
private def box17503_2_gram244_right : Option (Grid 11) := box17503_2_gram244_rightRows.map Grid.ofRows
private theorem box17503_2_gram244_right_eq : splitChild? row17503Orientation.signs box17503_2_gram236_right 0 0 1 8 (145555394350447) true = box17503_2_gram244_right := by decide +kernel

private def box17503_2_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram244_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram245_run0 : Option (Grid 11) := box17503_2_gram245_run0Rows.map Grid.ofRows
private theorem box17503_2_gram245_run0_eq : (box17503_2_gram244_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram245_run0 := by decide +kernel

private theorem box17503_2_gram245_run : box17503_2_gram244_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram245_run0 :=
  box17503_2_gram245_run0_eq

private def box17503_2_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram245_run0 0 0 1 10 (66392500394353) false).map Grid.toRows)
private def box17503_2_gram245_left : Option (Grid 11) := box17503_2_gram245_leftRows.map Grid.ofRows
private theorem box17503_2_gram245_left_eq : splitChild? row17503Orientation.signs box17503_2_gram245_run0 0 0 1 10 (66392500394353) false = box17503_2_gram245_left := by decide +kernel

private def box17503_2_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram245_run0 0 0 1 10 (66392500394353) true).map Grid.toRows)
private def box17503_2_gram245_right : Option (Grid 11) := box17503_2_gram245_rightRows.map Grid.ofRows
private theorem box17503_2_gram245_right_eq : splitChild? row17503Orientation.signs box17503_2_gram245_run0 0 0 1 10 (66392500394353) true = box17503_2_gram245_right := by decide +kernel

private def box17503_2_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram245_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_2_gram246_run0 : Option (Grid 11) := box17503_2_gram246_run0Rows.map Grid.ofRows
private theorem box17503_2_gram246_run0_eq : (box17503_2_gram245_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_2_gram246_run0 := by decide +kernel

private theorem box17503_2_gram246_run : box17503_2_gram245_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_2_gram246_run0 :=
  box17503_2_gram246_run0_eq

def box17503_2_gram246 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_2_gram246_checked : box17503_2_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram245_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram246_run (by decide +kernel)

private def box17503_2_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram245_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_2_gram247_run0 : Option (Grid 11) := box17503_2_gram247_run0Rows.map Grid.ofRows
private theorem box17503_2_gram247_run0_eq : (box17503_2_gram245_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_2_gram247_run0 := by decide +kernel

private theorem box17503_2_gram247_run : box17503_2_gram245_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_2_gram247_run0 :=
  box17503_2_gram247_run0_eq

private def box17503_2_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram247_run0 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram247_left : Option (Grid 11) := box17503_2_gram247_leftRows.map Grid.ofRows
private theorem box17503_2_gram247_left_eq : splitChild? row17503Orientation.signs box17503_2_gram247_run0 0 0 8 10 (-66392500394355) false = box17503_2_gram247_left := by decide +kernel

private def box17503_2_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram247_run0 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram247_right : Option (Grid 11) := box17503_2_gram247_rightRows.map Grid.ofRows
private theorem box17503_2_gram247_right_eq : splitChild? row17503Orientation.signs box17503_2_gram247_run0 0 0 8 10 (-66392500394355) true = box17503_2_gram247_right := by decide +kernel

private def box17503_2_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram247_left.bind (run row17503Orientation.signs 8 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a08787a575a175a2a28572a182a042a0a28582a0a285a07382a1a28582a1a25151a870a8518340a1a08153a887a3a083a381))).map Grid.toRows)
private def box17503_2_gram248_run0 : Option (Grid 11) := box17503_2_gram248_run0Rows.map Grid.ofRows
private theorem box17503_2_gram248_run0_eq : (box17503_2_gram247_left.bind (run row17503Orientation.signs 8 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a08787a575a175a2a28572a182a042a0a28582a0a285a07382a1a28582a1a25151a870a8518340a1a08153a887a3a083a381)) = box17503_2_gram248_run0 := by decide +kernel

private def box17503_2_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram248_run0.bind (run row17503Orientation.signs 8 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a08787a575a175a2a28572a182a042a0a28582a0a285a07382a1a28582a1a25151a8))).map Grid.toRows)
private def box17503_2_gram248_run8 : Option (Grid 11) := box17503_2_gram248_run8Rows.map Grid.ofRows
private theorem box17503_2_gram248_run8_eq : (box17503_2_gram248_run0.bind (run row17503Orientation.signs 8 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a08787a575a175a2a28572a182a042a0a28582a0a285a07382a1a28582a1a25151a8)) = box17503_2_gram248_run8 := by decide +kernel

private def box17503_2_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram248_run8.bind (run row17503Orientation.signs 8 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a08787a575a175a2a28572a182a042a0a285))).map Grid.toRows)
private def box17503_2_gram248_run16 : Option (Grid 11) := box17503_2_gram248_run16Rows.map Grid.ofRows
private theorem box17503_2_gram248_run16_eq : (box17503_2_gram248_run8.bind (run row17503Orientation.signs 8 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a08787a575a175a2a28572a182a042a0a285)) = box17503_2_gram248_run16 := by decide +kernel

private def box17503_2_gram248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram248_run16.bind (run row17503Orientation.signs 8 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a087))).map Grid.toRows)
private def box17503_2_gram248_run24 : Option (Grid 11) := box17503_2_gram248_run24Rows.map Grid.ofRows
private theorem box17503_2_gram248_run24_eq : (box17503_2_gram248_run16.bind (run row17503Orientation.signs 8 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a087)) = box17503_2_gram248_run24 := by decide +kernel

private def box17503_2_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram248_run24.bind (run row17503Orientation.signs 8 0x4298927692a4a97484a174a172a142a19781))).map Grid.toRows)
private def box17503_2_gram248_run32 : Option (Grid 11) := box17503_2_gram248_run32Rows.map Grid.ofRows
private theorem box17503_2_gram248_run32_eq : (box17503_2_gram248_run24.bind (run row17503Orientation.signs 8 0x4298927692a4a97484a174a172a142a19781)) = box17503_2_gram248_run32 := by decide +kernel

private def box17503_2_gram248_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram248_run32.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_2_gram248_run40 : Option (Grid 11) := box17503_2_gram248_run40Rows.map Grid.ofRows
private theorem box17503_2_gram248_run40_eq : (box17503_2_gram248_run32.bind (run row17503Orientation.signs 1 0x4298)) = box17503_2_gram248_run40 := by decide +kernel

private theorem box17503_2_gram248_run : box17503_2_gram247_left.bind (run row17503Orientation.signs 41 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a08787a575a175a2a28572a182a042a0a28582a0a285a07382a1a28582a1a25151a870a8518340a1a08153a887a3a083a381) = box17503_2_gram248_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a08787a575a175a2a28572a182a042a0a28582a0a285a07382a1a28582a1a25151a870a8518340a1a08153a887a3a083a381 box17503_2_gram248_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a08787a575a175a2a28572a182a042a0a28582a0a285a07382a1a28582a1a25151a8 box17503_2_gram248_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a08787a575a175a2a28572a182a042a0a285 box17503_2_gram248_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a087 box17503_2_gram248_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x4298927692a4a97484a174a172a142a19781 box17503_2_gram248_run32_eq (box17503_2_gram248_run40_eq)))))

def box17503_2_gram248 : Tree 11 := .close 41 0x4298927692a4a97484a174a172a142a197817481873184a082a021a071a881a7a08787a575a175a2a28572a182a042a0a28582a0a285a07382a1a28582a1a25151a870a8518340a1a08153a887a3a083a381
private theorem box17503_2_gram248_checked : box17503_2_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram247_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram248_run (by decide +kernel)

private def box17503_2_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram247_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_2_gram249_run0 : Option (Grid 11) := box17503_2_gram249_run0Rows.map Grid.ofRows
private theorem box17503_2_gram249_run0_eq : (box17503_2_gram247_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_2_gram249_run0 := by decide +kernel

private theorem box17503_2_gram249_run : box17503_2_gram247_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_2_gram249_run0 :=
  box17503_2_gram249_run0_eq

def box17503_2_gram249 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_2_gram249_checked : box17503_2_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram247_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram249_run (by decide +kernel)

def box17503_2_gram247 : Tree 11 := .split 2 0xa371a041 8 10 (-66392500394355) box17503_2_gram248 box17503_2_gram249
private theorem box17503_2_gram247_checked : box17503_2_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram245_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram247_run box17503_2_gram247_left_eq box17503_2_gram247_right_eq box17503_2_gram248_checked box17503_2_gram249_checked

def box17503_2_gram245 : Tree 11 := .split 1 0x8031 1 10 (66392500394353) box17503_2_gram246 box17503_2_gram247
private theorem box17503_2_gram245_checked : box17503_2_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram244_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram245_run box17503_2_gram245_left_eq box17503_2_gram245_right_eq box17503_2_gram246_checked box17503_2_gram247_checked

private def box17503_2_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram244_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_2_gram250_run0 : Option (Grid 11) := box17503_2_gram250_run0Rows.map Grid.ofRows
private theorem box17503_2_gram250_run0_eq : (box17503_2_gram244_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_2_gram250_run0 := by decide +kernel

private theorem box17503_2_gram250_run : box17503_2_gram244_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_2_gram250_run0 :=
  box17503_2_gram250_run0_eq

private def box17503_2_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram250_run0 0 0 1 10 (66392500394353) false).map Grid.toRows)
private def box17503_2_gram250_left : Option (Grid 11) := box17503_2_gram250_leftRows.map Grid.ofRows
private theorem box17503_2_gram250_left_eq : splitChild? row17503Orientation.signs box17503_2_gram250_run0 0 0 1 10 (66392500394353) false = box17503_2_gram250_left := by decide +kernel

private def box17503_2_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram250_run0 0 0 1 10 (66392500394353) true).map Grid.toRows)
private def box17503_2_gram250_right : Option (Grid 11) := box17503_2_gram250_rightRows.map Grid.ofRows
private theorem box17503_2_gram250_right_eq : splitChild? row17503Orientation.signs box17503_2_gram250_run0 0 0 1 10 (66392500394353) true = box17503_2_gram250_right := by decide +kernel

private theorem box17503_2_gram251_run : box17503_2_gram250_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram250_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram250_left

private def box17503_2_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram250_left 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram251_left : Option (Grid 11) := box17503_2_gram251_leftRows.map Grid.ofRows
private theorem box17503_2_gram251_left_eq : splitChild? row17503Orientation.signs box17503_2_gram250_left 0 0 8 10 (-66392500394355) false = box17503_2_gram251_left := by decide +kernel

private def box17503_2_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram250_left 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram251_right : Option (Grid 11) := box17503_2_gram251_rightRows.map Grid.ofRows
private theorem box17503_2_gram251_right_eq : splitChild? row17503Orientation.signs box17503_2_gram250_left 0 0 8 10 (-66392500394355) true = box17503_2_gram251_right := by decide +kernel

private def box17503_2_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram251_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_2_gram252_run0 : Option (Grid 11) := box17503_2_gram252_run0Rows.map Grid.ofRows
private theorem box17503_2_gram252_run0_eq : (box17503_2_gram251_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_2_gram252_run0 := by decide +kernel

private theorem box17503_2_gram252_run : box17503_2_gram251_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_2_gram252_run0 :=
  box17503_2_gram252_run0_eq

private def box17503_2_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram252_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram252_left : Option (Grid 11) := box17503_2_gram252_leftRows.map Grid.ofRows
private theorem box17503_2_gram252_left_eq : splitChild? row17503Orientation.signs box17503_2_gram252_run0 0 0 1 8 (170531361739392) false = box17503_2_gram252_left := by decide +kernel

private def box17503_2_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram252_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram252_right : Option (Grid 11) := box17503_2_gram252_rightRows.map Grid.ofRows
private theorem box17503_2_gram252_right_eq : splitChild? row17503Orientation.signs box17503_2_gram252_run0 0 0 1 8 (170531361739392) true = box17503_2_gram252_right := by decide +kernel

private def box17503_2_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram252_left.bind (run row17503Orientation.signs 8 0x521021a95187508792769184a974708387a175a184a174a172a197817481a25187318431803171a851a881a787a391835183a381))).map Grid.toRows)
private def box17503_2_gram253_run0 : Option (Grid 11) := box17503_2_gram253_run0Rows.map Grid.ofRows
private theorem box17503_2_gram253_run0_eq : (box17503_2_gram252_left.bind (run row17503Orientation.signs 8 0x521021a95187508792769184a974708387a175a184a174a172a197817481a25187318431803171a851a881a787a391835183a381)) = box17503_2_gram253_run0 := by decide +kernel

private def box17503_2_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram253_run0.bind (run row17503Orientation.signs 8 0x521021a95187508792769184a974708387a175a184a174a172a197817481a25187318431))).map Grid.toRows)
private def box17503_2_gram253_run8 : Option (Grid 11) := box17503_2_gram253_run8Rows.map Grid.ofRows
private theorem box17503_2_gram253_run8_eq : (box17503_2_gram253_run0.bind (run row17503Orientation.signs 8 0x521021a95187508792769184a974708387a175a184a174a172a197817481a25187318431)) = box17503_2_gram253_run8 := by decide +kernel

private def box17503_2_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram253_run8.bind (run row17503Orientation.signs 8 0x521021a95187508792769184a974708387a175a1))).map Grid.toRows)
private def box17503_2_gram253_run16 : Option (Grid 11) := box17503_2_gram253_run16Rows.map Grid.ofRows
private theorem box17503_2_gram253_run16_eq : (box17503_2_gram253_run8.bind (run row17503Orientation.signs 8 0x521021a95187508792769184a974708387a175a1)) = box17503_2_gram253_run16 := by decide +kernel

private def box17503_2_gram253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram253_run16.bind (run row17503Orientation.signs 2 0x521021a9))).map Grid.toRows)
private def box17503_2_gram253_run24 : Option (Grid 11) := box17503_2_gram253_run24Rows.map Grid.ofRows
private theorem box17503_2_gram253_run24_eq : (box17503_2_gram253_run16.bind (run row17503Orientation.signs 2 0x521021a9)) = box17503_2_gram253_run24 := by decide +kernel

private theorem box17503_2_gram253_run : box17503_2_gram252_left.bind (run row17503Orientation.signs 26 0x521021a95187508792769184a974708387a175a184a174a172a197817481a25187318431803171a851a881a787a391835183a381) = box17503_2_gram253_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x521021a95187508792769184a974708387a175a184a174a172a197817481a25187318431803171a851a881a787a391835183a381 box17503_2_gram253_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x521021a95187508792769184a974708387a175a184a174a172a197817481a25187318431 box17503_2_gram253_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x521021a95187508792769184a974708387a175a1 box17503_2_gram253_run16_eq (box17503_2_gram253_run24_eq)))

def box17503_2_gram253 : Tree 11 := .close 26 0x521021a95187508792769184a974708387a175a184a174a172a197817481a25187318431803171a851a881a787a391835183a381
private theorem box17503_2_gram253_checked : box17503_2_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram252_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram253_run (by decide +kernel)

private def box17503_2_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram252_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a19781a251725121a05187a974918375a174a1978174819381a25171a851a85187a0879183708387a19381a08175a887a39183a083a38184318031))).map Grid.toRows)
private def box17503_2_gram254_run0 : Option (Grid 11) := box17503_2_gram254_run0Rows.map Grid.ofRows
private theorem box17503_2_gram254_run0_eq : (box17503_2_gram252_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a19781a251725121a05187a974918375a174a1978174819381a25171a851a85187a0879183708387a19381a08175a887a39183a083a38184318031)) = box17503_2_gram254_run0 := by decide +kernel

private def box17503_2_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram254_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a19781a251725121a05187a974918375a174a1978174819381a25171a851a85187a0879183708387a19381))).map Grid.toRows)
private def box17503_2_gram254_run8 : Option (Grid 11) := box17503_2_gram254_run8Rows.map Grid.ofRows
private theorem box17503_2_gram254_run8_eq : (box17503_2_gram254_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a19781a251725121a05187a974918375a174a1978174819381a25171a851a85187a0879183708387a19381)) = box17503_2_gram254_run8 := by decide +kernel

private def box17503_2_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram254_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a19781a251725121a05187a974918375a174a1978174819381a251))).map Grid.toRows)
private def box17503_2_gram254_run16 : Option (Grid 11) := box17503_2_gram254_run16Rows.map Grid.ofRows
private theorem box17503_2_gram254_run16_eq : (box17503_2_gram254_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a19781a251725121a05187a974918375a174a1978174819381a251)) = box17503_2_gram254_run16 := by decide +kernel

private def box17503_2_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram254_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a19781a251725121a05187))).map Grid.toRows)
private def box17503_2_gram254_run24 : Option (Grid 11) := box17503_2_gram254_run24Rows.map Grid.ofRows
private theorem box17503_2_gram254_run24_eq : (box17503_2_gram254_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a974976292a19781a251725121a05187)) = box17503_2_gram254_run24 := by decide +kernel

private def box17503_2_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram254_run24.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_2_gram254_run32 : Option (Grid 11) := box17503_2_gram254_run32Rows.map Grid.ofRows
private theorem box17503_2_gram254_run32_eq : (box17503_2_gram254_run24.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_2_gram254_run32 := by decide +kernel

private theorem box17503_2_gram254_run : box17503_2_gram252_right.bind (run row17503Orientation.signs 35 0xa21021a99276a974976292a19781a251725121a05187a974918375a174a1978174819381a25171a851a85187a0879183708387a19381a08175a887a39183a083a38184318031) = box17503_2_gram254_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa21021a99276a974976292a19781a251725121a05187a974918375a174a1978174819381a25171a851a85187a0879183708387a19381a08175a887a39183a083a38184318031 box17503_2_gram254_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa21021a99276a974976292a19781a251725121a05187a974918375a174a1978174819381a25171a851a85187a0879183708387a19381 box17503_2_gram254_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a974976292a19781a251725121a05187a974918375a174a1978174819381a251 box17503_2_gram254_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a974976292a19781a251725121a05187 box17503_2_gram254_run24_eq (box17503_2_gram254_run32_eq))))

def box17503_2_gram254 : Tree 11 := .close 35 0xa21021a99276a974976292a19781a251725121a05187a974918375a174a1978174819381a25171a851a85187a0879183708387a19381a08175a887a39183a083a38184318031
private theorem box17503_2_gram254_checked : box17503_2_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram252_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram254_run (by decide +kernel)

def box17503_2_gram252 : Tree 11 := .split 2 0x53a8a381 1 8 (170531361739392) box17503_2_gram253 box17503_2_gram254
private theorem box17503_2_gram252_checked : box17503_2_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram251_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram252_run box17503_2_gram252_left_eq box17503_2_gram252_right_eq box17503_2_gram253_checked box17503_2_gram254_checked

private def box17503_2_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram251_right.bind (run row17503Orientation.signs 8 0x9276978592857285957474a154a1978174818270723075a871a851a881a7a1879183708387a187a575a1518375a853a887a3a381))).map Grid.toRows)
private def box17503_2_gram255_run0 : Option (Grid 11) := box17503_2_gram255_run0Rows.map Grid.ofRows
private theorem box17503_2_gram255_run0_eq : (box17503_2_gram251_right.bind (run row17503Orientation.signs 8 0x9276978592857285957474a154a1978174818270723075a871a851a881a7a1879183708387a187a575a1518375a853a887a3a381)) = box17503_2_gram255_run0 := by decide +kernel

private def box17503_2_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram255_run0.bind (run row17503Orientation.signs 8 0x9276978592857285957474a154a1978174818270723075a871a851a881a7a18791837083))).map Grid.toRows)
private def box17503_2_gram255_run8 : Option (Grid 11) := box17503_2_gram255_run8Rows.map Grid.ofRows
private theorem box17503_2_gram255_run8_eq : (box17503_2_gram255_run0.bind (run row17503Orientation.signs 8 0x9276978592857285957474a154a1978174818270723075a871a851a881a7a18791837083)) = box17503_2_gram255_run8 := by decide +kernel

private def box17503_2_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram255_run8.bind (run row17503Orientation.signs 8 0x9276978592857285957474a154a1978174818270))).map Grid.toRows)
private def box17503_2_gram255_run16 : Option (Grid 11) := box17503_2_gram255_run16Rows.map Grid.ofRows
private theorem box17503_2_gram255_run16_eq : (box17503_2_gram255_run8.bind (run row17503Orientation.signs 8 0x9276978592857285957474a154a1978174818270)) = box17503_2_gram255_run16 := by decide +kernel

private def box17503_2_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram255_run16.bind (run row17503Orientation.signs 2 0x92769785))).map Grid.toRows)
private def box17503_2_gram255_run24 : Option (Grid 11) := box17503_2_gram255_run24Rows.map Grid.ofRows
private theorem box17503_2_gram255_run24_eq : (box17503_2_gram255_run16.bind (run row17503Orientation.signs 2 0x92769785)) = box17503_2_gram255_run24 := by decide +kernel

private theorem box17503_2_gram255_run : box17503_2_gram251_right.bind (run row17503Orientation.signs 26 0x9276978592857285957474a154a1978174818270723075a871a851a881a7a1879183708387a187a575a1518375a853a887a3a381) = box17503_2_gram255_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9276978592857285957474a154a1978174818270723075a871a851a881a7a1879183708387a187a575a1518375a853a887a3a381 box17503_2_gram255_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9276978592857285957474a154a1978174818270723075a871a851a881a7a18791837083 box17503_2_gram255_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9276978592857285957474a154a1978174818270 box17503_2_gram255_run16_eq (box17503_2_gram255_run24_eq)))

def box17503_2_gram255 : Tree 11 := .close 26 0x9276978592857285957474a154a1978174818270723075a871a851a881a7a1879183708387a187a575a1518375a853a887a3a381
private theorem box17503_2_gram255_checked : box17503_2_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram251_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram255_run (by decide +kernel)

def box17503_2_gram251 : Tree 11 := .split 0 0x0 8 10 (-66392500394355) box17503_2_gram252 box17503_2_gram255
private theorem box17503_2_gram251_checked : box17503_2_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram250_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram251_run box17503_2_gram251_left_eq box17503_2_gram251_right_eq box17503_2_gram252_checked box17503_2_gram255_checked

private def box17503_2_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram250_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_2_gram256_run0 : Option (Grid 11) := box17503_2_gram256_run0Rows.map Grid.ofRows
private theorem box17503_2_gram256_run0_eq : (box17503_2_gram250_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_2_gram256_run0 := by decide +kernel

private theorem box17503_2_gram256_run : box17503_2_gram250_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_2_gram256_run0 :=
  box17503_2_gram256_run0_eq

private def box17503_2_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram256_run0 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram256_left : Option (Grid 11) := box17503_2_gram256_leftRows.map Grid.ofRows
private theorem box17503_2_gram256_left_eq : splitChild? row17503Orientation.signs box17503_2_gram256_run0 0 0 8 10 (-66392500394355) false = box17503_2_gram256_left := by decide +kernel

private def box17503_2_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram256_run0 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram256_right : Option (Grid 11) := box17503_2_gram256_rightRows.map Grid.ofRows
private theorem box17503_2_gram256_right_eq : splitChild? row17503Orientation.signs box17503_2_gram256_run0 0 0 8 10 (-66392500394355) true = box17503_2_gram256_right := by decide +kernel

private theorem box17503_2_gram257_run : box17503_2_gram256_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram256_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram256_left

private def box17503_2_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram256_left 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram257_left : Option (Grid 11) := box17503_2_gram257_leftRows.map Grid.ofRows
private theorem box17503_2_gram257_left_eq : splitChild? row17503Orientation.signs box17503_2_gram256_left 0 0 1 8 (170531361739392) false = box17503_2_gram257_left := by decide +kernel

private def box17503_2_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram256_left 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram257_right : Option (Grid 11) := box17503_2_gram257_rightRows.map Grid.ofRows
private theorem box17503_2_gram257_right_eq : splitChild? row17503Orientation.signs box17503_2_gram256_left 0 0 1 8 (170531361739392) true = box17503_2_gram257_right := by decide +kernel

private def box17503_2_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram257_left.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142a021a0321021a95187429692769184a97474a197817481a251725184a075a851a85187a087918387a1a0814081403175a887a3a08384a1a381938143818031))).map Grid.toRows)
private def box17503_2_gram258_run0 : Option (Grid 11) := box17503_2_gram258_run0Rows.map Grid.ofRows
private theorem box17503_2_gram258_run0_eq : (box17503_2_gram257_left.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142a021a0321021a95187429692769184a97474a197817481a251725184a075a851a85187a087918387a1a0814081403175a887a3a08384a1a381938143818031)) = box17503_2_gram258_run0 := by decide +kernel

private def box17503_2_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram258_run0.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142a021a0321021a95187429692769184a97474a197817481a251725184a075a851a85187a087918387a1a08140814031))).map Grid.toRows)
private def box17503_2_gram258_run8 : Option (Grid 11) := box17503_2_gram258_run8Rows.map Grid.ofRows
private theorem box17503_2_gram258_run8_eq : (box17503_2_gram258_run0.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142a021a0321021a95187429692769184a97474a197817481a251725184a075a851a85187a087918387a1a08140814031)) = box17503_2_gram258_run8 := by decide +kernel

private def box17503_2_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram258_run8.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142a021a0321021a95187429692769184a97474a197817481a251725184a075a8))).map Grid.toRows)
private def box17503_2_gram258_run16 : Option (Grid 11) := box17503_2_gram258_run16Rows.map Grid.ofRows
private theorem box17503_2_gram258_run16_eq : (box17503_2_gram258_run8.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142a021a0321021a95187429692769184a97474a197817481a251725184a075a8)) = box17503_2_gram258_run16 := by decide +kernel

private def box17503_2_gram258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram258_run16.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142a021a0321021a95187429692769184))).map Grid.toRows)
private def box17503_2_gram258_run24 : Option (Grid 11) := box17503_2_gram258_run24Rows.map Grid.ofRows
private theorem box17503_2_gram258_run24_eq : (box17503_2_gram258_run16.bind (run row17503Orientation.signs 8 0x9183934242a14381a25142a021a0321021a95187429692769184)) = box17503_2_gram258_run24 := by decide +kernel

private def box17503_2_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram258_run24.bind (run row17503Orientation.signs 5 0x9183934242a14381a251))).map Grid.toRows)
private def box17503_2_gram258_run32 : Option (Grid 11) := box17503_2_gram258_run32Rows.map Grid.ofRows
private theorem box17503_2_gram258_run32_eq : (box17503_2_gram258_run24.bind (run row17503Orientation.signs 5 0x9183934242a14381a251)) = box17503_2_gram258_run32 := by decide +kernel

private theorem box17503_2_gram258_run : box17503_2_gram257_left.bind (run row17503Orientation.signs 37 0x9183934242a14381a25142a021a0321021a95187429692769184a97474a197817481a251725184a075a851a85187a087918387a1a0814081403175a887a3a08384a1a381938143818031) = box17503_2_gram258_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9183934242a14381a25142a021a0321021a95187429692769184a97474a197817481a251725184a075a851a85187a087918387a1a0814081403175a887a3a08384a1a381938143818031 box17503_2_gram258_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9183934242a14381a25142a021a0321021a95187429692769184a97474a197817481a251725184a075a851a85187a087918387a1a08140814031 box17503_2_gram258_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9183934242a14381a25142a021a0321021a95187429692769184a97474a197817481a251725184a075a8 box17503_2_gram258_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9183934242a14381a25142a021a0321021a95187429692769184 box17503_2_gram258_run24_eq (box17503_2_gram258_run32_eq))))

def box17503_2_gram258 : Tree 11 := .close 37 0x9183934242a14381a25142a021a0321021a95187429692769184a97474a197817481a251725184a075a851a85187a087918387a1a0814081403175a887a3a08384a1a381938143818031
private theorem box17503_2_gram258_checked : box17503_2_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram257_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram258_run (by decide +kernel)

private def box17503_2_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram257_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_2_gram259_run0 : Option (Grid 11) := box17503_2_gram259_run0Rows.map Grid.ofRows
private theorem box17503_2_gram259_run0_eq : (box17503_2_gram257_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_2_gram259_run0 := by decide +kernel

private theorem box17503_2_gram259_run : box17503_2_gram257_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_2_gram259_run0 :=
  box17503_2_gram259_run0_eq

private def box17503_2_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram259_run0 0 0 1 10 (79303983267751) false).map Grid.toRows)
private def box17503_2_gram259_left : Option (Grid 11) := box17503_2_gram259_leftRows.map Grid.ofRows
private theorem box17503_2_gram259_left_eq : splitChild? row17503Orientation.signs box17503_2_gram259_run0 0 0 1 10 (79303983267751) false = box17503_2_gram259_left := by decide +kernel

private def box17503_2_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram259_run0 0 0 1 10 (79303983267751) true).map Grid.toRows)
private def box17503_2_gram259_right : Option (Grid 11) := box17503_2_gram259_rightRows.map Grid.ofRows
private theorem box17503_2_gram259_right_eq : splitChild? row17503Orientation.signs box17503_2_gram259_run0 0 0 1 10 (79303983267751) true = box17503_2_gram259_right := by decide +kernel

private def box17503_2_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram259_left.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a85187a08787a175a1a08175a8918487a3a08384a1a381a371))).map Grid.toRows)
private def box17503_2_gram260_run0 : Option (Grid 11) := box17503_2_gram260_run0Rows.map Grid.ofRows
private theorem box17503_2_gram260_run0_eq : (box17503_2_gram259_left.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a85187a08787a175a1a08175a8918487a3a08384a1a381a371)) = box17503_2_gram260_run0 := by decide +kernel

private def box17503_2_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram260_run0.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a85187a08787a175a1))).map Grid.toRows)
private def box17503_2_gram260_run8 : Option (Grid 11) := box17503_2_gram260_run8Rows.map Grid.ofRows
private theorem box17503_2_gram260_run8_eq : (box17503_2_gram260_run0.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a85187a08787a175a1)) = box17503_2_gram260_run8 := by decide +kernel

private def box17503_2_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram260_run8.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a174a1a251725121a0518797a471a475a1))).map Grid.toRows)
private def box17503_2_gram260_run16 : Option (Grid 11) := box17503_2_gram260_run16Rows.map Grid.ofRows
private theorem box17503_2_gram260_run16_eq : (box17503_2_gram260_run8.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a174a1a251725121a0518797a471a475a1)) = box17503_2_gram260_run16 := by decide +kernel

private def box17503_2_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram260_run16.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a1))).map Grid.toRows)
private def box17503_2_gram260_run24 : Option (Grid 11) := box17503_2_gram260_run24Rows.map Grid.ofRows
private theorem box17503_2_gram260_run24_eq : (box17503_2_gram260_run16.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a1)) = box17503_2_gram260_run24 := by decide +kernel

private theorem box17503_2_gram260_run : box17503_2_gram259_left.bind (run row17503Orientation.signs 32 0x512021a951875087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a85187a08787a175a1a08175a8918487a3a08384a1a381a371) = box17503_2_gram260_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x512021a951875087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a85187a08787a175a1a08175a8918487a3a08384a1a381a371 box17503_2_gram260_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x512021a951875087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a85187a08787a175a1 box17503_2_gram260_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x512021a951875087927697a4a97475a174a1a251725121a0518797a471a475a1 box17503_2_gram260_run16_eq (box17503_2_gram260_run24_eq)))

def box17503_2_gram260 : Tree 11 := .close 32 0x512021a951875087927697a4a97475a174a1a251725121a0518797a471a475a174a17481a25151a85187a08787a175a1a08175a8918487a3a08384a1a381a371
private theorem box17503_2_gram260_checked : box17503_2_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram259_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram260_run (by decide +kernel)

private def box17503_2_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram259_right.bind (run row17503Orientation.signs 4 0x54a151a851a4a371))).map Grid.toRows)
private def box17503_2_gram261_run0 : Option (Grid 11) := box17503_2_gram261_run0Rows.map Grid.ofRows
private theorem box17503_2_gram261_run0_eq : (box17503_2_gram259_right.bind (run row17503Orientation.signs 4 0x54a151a851a4a371)) = box17503_2_gram261_run0 := by decide +kernel

private theorem box17503_2_gram261_run : box17503_2_gram259_right.bind (run row17503Orientation.signs 4 0x54a151a851a4a371) = box17503_2_gram261_run0 :=
  box17503_2_gram261_run0_eq

private def box17503_2_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram261_run0 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram261_left : Option (Grid 11) := box17503_2_gram261_leftRows.map Grid.ofRows
private theorem box17503_2_gram261_left_eq : splitChild? row17503Orientation.signs box17503_2_gram261_run0 0 0 8 10 (-79303983267753) false = box17503_2_gram261_left := by decide +kernel

private def box17503_2_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram261_run0 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram261_right : Option (Grid 11) := box17503_2_gram261_rightRows.map Grid.ofRows
private theorem box17503_2_gram261_right_eq : splitChild? row17503Orientation.signs box17503_2_gram261_run0 0 0 8 10 (-79303983267753) true = box17503_2_gram261_right := by decide +kernel

private def box17503_2_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram261_left.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187927697a4a9749183708374a17251873187a597a471a4938475a174a14381a0817451a25175a851a8918487a384a1a381))).map Grid.toRows)
private def box17503_2_gram262_run0 : Option (Grid 11) := box17503_2_gram262_run0Rows.map Grid.ofRows
private theorem box17503_2_gram262_run0_eq : (box17503_2_gram261_left.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187927697a4a9749183708374a17251873187a597a471a4938475a174a14381a0817451a25175a851a8918487a384a1a381)) = box17503_2_gram262_run0 := by decide +kernel

private def box17503_2_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram262_run0.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187927697a4a9749183708374a17251873187a597a471a4938475a174a14381a081))).map Grid.toRows)
private def box17503_2_gram262_run8 : Option (Grid 11) := box17503_2_gram262_run8Rows.map Grid.ofRows
private theorem box17503_2_gram262_run8_eq : (box17503_2_gram262_run0.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187927697a4a9749183708374a17251873187a597a471a4938475a174a14381a081)) = box17503_2_gram262_run8 := by decide +kernel

private def box17503_2_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram262_run8.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187927697a4a9749183708374a172518731))).map Grid.toRows)
private def box17503_2_gram262_run16 : Option (Grid 11) := box17503_2_gram262_run16Rows.map Grid.ofRows
private theorem box17503_2_gram262_run16_eq : (box17503_2_gram262_run8.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187927697a4a9749183708374a172518731)) = box17503_2_gram262_run16 := by decide +kernel

private def box17503_2_gram262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram262_run16.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187))).map Grid.toRows)
private def box17503_2_gram262_run24 : Option (Grid 11) := box17503_2_gram262_run24Rows.map Grid.ofRows
private theorem box17503_2_gram262_run24_eq : (box17503_2_gram262_run16.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187)) = box17503_2_gram262_run24 := by decide +kernel

private def box17503_2_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram262_run24.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071))).map Grid.toRows)
private def box17503_2_gram262_run32 : Option (Grid 11) := box17503_2_gram262_run32Rows.map Grid.ofRows
private theorem box17503_2_gram262_run32_eq : (box17503_2_gram262_run24.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071)) = box17503_2_gram262_run32 := by decide +kernel

private def box17503_2_gram262_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram262_run32.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a941213051203210))).map Grid.toRows)
private def box17503_2_gram262_run40 : Option (Grid 11) := box17503_2_gram262_run40Rows.map Grid.ofRows
private theorem box17503_2_gram262_run40_eq : (box17503_2_gram262_run32.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a941213051203210)) = box17503_2_gram262_run40 := by decide +kernel

private def box17503_2_gram262_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram262_run40.bind (run row17503Orientation.signs 2 0x943292a1))).map Grid.toRows)
private def box17503_2_gram262_run48 : Option (Grid 11) := box17503_2_gram262_run48Rows.map Grid.ofRows
private theorem box17503_2_gram262_run48_eq : (box17503_2_gram262_run40.bind (run row17503Orientation.signs 2 0x943292a1)) = box17503_2_gram262_run48 := by decide +kernel

private theorem box17503_2_gram262_run : box17503_2_gram261_left.bind (run row17503Orientation.signs 50 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187927697a4a9749183708374a17251873187a597a471a4938475a174a14381a0817451a25175a851a8918487a384a1a381) = box17503_2_gram262_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187927697a4a9749183708374a17251873187a597a471a4938475a174a14381a0817451a25175a851a8918487a384a1a381 box17503_2_gram262_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187927697a4a9749183708374a17251873187a597a471a4938475a174a14381a081 box17503_2_gram262_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187927697a4a9749183708374a172518731 box17503_2_gram262_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187 box17503_2_gram262_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071 box17503_2_gram262_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x943292a142a19381a2514251a941213051203210 box17503_2_gram262_run40_eq (box17503_2_gram262_run48_eq))))))

def box17503_2_gram262 : Tree 11 := .close 50 0x943292a142a19381a2514251a94121305120321021a950a842969276a97491a292a1a071a251725170312130321021a964a75187927697a4a9749183708374a17251873187a597a471a4938475a174a14381a0817451a25175a851a8918487a384a1a381
private theorem box17503_2_gram262_checked : box17503_2_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram261_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram262_run (by decide +kernel)

private def box17503_2_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram261_right.bind (run row17503Orientation.signs 8 0x512021a950a851879276a285a97475a1a0717251703182a021a05187a08797a471a4708387a175a174a1a0817451a25175a851a8918487a3a08384a1a381))).map Grid.toRows)
private def box17503_2_gram263_run0 : Option (Grid 11) := box17503_2_gram263_run0Rows.map Grid.ofRows
private theorem box17503_2_gram263_run0_eq : (box17503_2_gram261_right.bind (run row17503Orientation.signs 8 0x512021a950a851879276a285a97475a1a0717251703182a021a05187a08797a471a4708387a175a174a1a0817451a25175a851a8918487a3a08384a1a381)) = box17503_2_gram263_run0 := by decide +kernel

private def box17503_2_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram263_run0.bind (run row17503Orientation.signs 8 0x512021a950a851879276a285a97475a1a0717251703182a021a05187a08797a471a4708387a175a174a1a0817451))).map Grid.toRows)
private def box17503_2_gram263_run8 : Option (Grid 11) := box17503_2_gram263_run8Rows.map Grid.ofRows
private theorem box17503_2_gram263_run8_eq : (box17503_2_gram263_run0.bind (run row17503Orientation.signs 8 0x512021a950a851879276a285a97475a1a0717251703182a021a05187a08797a471a4708387a175a174a1a0817451)) = box17503_2_gram263_run8 := by decide +kernel

private def box17503_2_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram263_run8.bind (run row17503Orientation.signs 8 0x512021a950a851879276a285a97475a1a0717251703182a021a05187a087))).map Grid.toRows)
private def box17503_2_gram263_run16 : Option (Grid 11) := box17503_2_gram263_run16Rows.map Grid.ofRows
private theorem box17503_2_gram263_run16_eq : (box17503_2_gram263_run8.bind (run row17503Orientation.signs 8 0x512021a950a851879276a285a97475a1a0717251703182a021a05187a087)) = box17503_2_gram263_run16 := by decide +kernel

private def box17503_2_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram263_run16.bind (run row17503Orientation.signs 7 0x512021a950a851879276a285a974))).map Grid.toRows)
private def box17503_2_gram263_run24 : Option (Grid 11) := box17503_2_gram263_run24Rows.map Grid.ofRows
private theorem box17503_2_gram263_run24_eq : (box17503_2_gram263_run16.bind (run row17503Orientation.signs 7 0x512021a950a851879276a285a974)) = box17503_2_gram263_run24 := by decide +kernel

private theorem box17503_2_gram263_run : box17503_2_gram261_right.bind (run row17503Orientation.signs 31 0x512021a950a851879276a285a97475a1a0717251703182a021a05187a08797a471a4708387a175a174a1a0817451a25175a851a8918487a3a08384a1a381) = box17503_2_gram263_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x512021a950a851879276a285a97475a1a0717251703182a021a05187a08797a471a4708387a175a174a1a0817451a25175a851a8918487a3a08384a1a381 box17503_2_gram263_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x512021a950a851879276a285a97475a1a0717251703182a021a05187a08797a471a4708387a175a174a1a0817451 box17503_2_gram263_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x512021a950a851879276a285a97475a1a0717251703182a021a05187a087 box17503_2_gram263_run16_eq (box17503_2_gram263_run24_eq)))

def box17503_2_gram263 : Tree 11 := .close 31 0x512021a950a851879276a285a97475a1a0717251703182a021a05187a08797a471a4708387a175a174a1a0817451a25175a851a8918487a3a08384a1a381
private theorem box17503_2_gram263_checked : box17503_2_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram261_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram263_run (by decide +kernel)

def box17503_2_gram261 : Tree 11 := .split 4 0x54a151a851a4a371 8 10 (-79303983267753) box17503_2_gram262 box17503_2_gram263
private theorem box17503_2_gram261_checked : box17503_2_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram259_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram261_run box17503_2_gram261_left_eq box17503_2_gram261_right_eq box17503_2_gram262_checked box17503_2_gram263_checked

def box17503_2_gram259 : Tree 11 := .split 2 0x84318031 1 10 (79303983267751) box17503_2_gram260 box17503_2_gram261
private theorem box17503_2_gram259_checked : box17503_2_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram257_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram259_run box17503_2_gram259_left_eq box17503_2_gram259_right_eq box17503_2_gram260_checked box17503_2_gram261_checked

def box17503_2_gram257 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram258 box17503_2_gram259
private theorem box17503_2_gram257_checked : box17503_2_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram256_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram257_run box17503_2_gram257_left_eq box17503_2_gram257_right_eq box17503_2_gram258_checked box17503_2_gram259_checked

private def box17503_2_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram256_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_2_gram264_run0 : Option (Grid 11) := box17503_2_gram264_run0Rows.map Grid.ofRows
private theorem box17503_2_gram264_run0_eq : (box17503_2_gram256_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_2_gram264_run0 := by decide +kernel

private theorem box17503_2_gram264_run : box17503_2_gram256_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_2_gram264_run0 :=
  box17503_2_gram264_run0_eq

private def box17503_2_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram264_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram264_left : Option (Grid 11) := box17503_2_gram264_leftRows.map Grid.ofRows
private theorem box17503_2_gram264_left_eq : splitChild? row17503Orientation.signs box17503_2_gram264_run0 0 0 1 8 (170531361739392) false = box17503_2_gram264_left := by decide +kernel

private def box17503_2_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram264_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram264_right : Option (Grid 11) := box17503_2_gram264_rightRows.map Grid.ofRows
private theorem box17503_2_gram264_right_eq : splitChild? row17503Orientation.signs box17503_2_gram264_run0 0 0 1 8 (170531361739392) true = box17503_2_gram264_right := by decide +kernel

private def box17503_2_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram264_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a08792767285a9747083817387a175a174a182a197817481a251873171a851a8918487a39183518384a1a38193818031))).map Grid.toRows)
private def box17503_2_gram265_run0 : Option (Grid 11) := box17503_2_gram265_run0Rows.map Grid.ofRows
private theorem box17503_2_gram265_run0_eq : (box17503_2_gram264_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a08792767285a9747083817387a175a174a182a197817481a251873171a851a8918487a39183518384a1a38193818031)) = box17503_2_gram265_run0 := by decide +kernel

private def box17503_2_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram265_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a08792767285a9747083817387a175a174a182a197817481a251873171a851a8))).map Grid.toRows)
private def box17503_2_gram265_run8 : Option (Grid 11) := box17503_2_gram265_run8Rows.map Grid.ofRows
private theorem box17503_2_gram265_run8_eq : (box17503_2_gram265_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a08792767285a9747083817387a175a174a182a197817481a251873171a851a8)) = box17503_2_gram265_run8 := by decide +kernel

private def box17503_2_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram265_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a08792767285a9747083817387a175a1))).map Grid.toRows)
private def box17503_2_gram265_run16 : Option (Grid 11) := box17503_2_gram265_run16Rows.map Grid.ofRows
private theorem box17503_2_gram265_run16_eq : (box17503_2_gram265_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187a08792767285a9747083817387a175a1)) = box17503_2_gram265_run16 := by decide +kernel

private def box17503_2_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram265_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187))).map Grid.toRows)
private def box17503_2_gram265_run24 : Option (Grid 11) := box17503_2_gram265_run24Rows.map Grid.ofRows
private theorem box17503_2_gram265_run24_eq : (box17503_2_gram265_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a021a9a1875187)) = box17503_2_gram265_run24 := by decide +kernel

private theorem box17503_2_gram265_run : box17503_2_gram264_left.bind (run row17503Orientation.signs 32 0x92a1a291a251a92121a021a9a1875187a08792767285a9747083817387a175a174a182a197817481a251873171a851a8918487a39183518384a1a38193818031) = box17503_2_gram265_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x92a1a291a251a92121a021a9a1875187a08792767285a9747083817387a175a174a182a197817481a251873171a851a8918487a39183518384a1a38193818031 box17503_2_gram265_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x92a1a291a251a92121a021a9a1875187a08792767285a9747083817387a175a174a182a197817481a251873171a851a8 box17503_2_gram265_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x92a1a291a251a92121a021a9a1875187a08792767285a9747083817387a175a1 box17503_2_gram265_run16_eq (box17503_2_gram265_run24_eq)))

def box17503_2_gram265 : Tree 11 := .close 32 0x92a1a291a251a92121a021a9a1875187a08792767285a9747083817387a175a174a182a197817481a251873171a851a8918487a39183518384a1a38193818031
private theorem box17503_2_gram265_checked : box17503_2_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram264_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram265_run (by decide +kernel)

private def box17503_2_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram264_right.bind (run row17503Orientation.signs 7 0x75a851a887a3a083a38184318031))).map Grid.toRows)
private def box17503_2_gram266_run0 : Option (Grid 11) := box17503_2_gram266_run0Rows.map Grid.ofRows
private theorem box17503_2_gram266_run0_eq : (box17503_2_gram264_right.bind (run row17503Orientation.signs 7 0x75a851a887a3a083a38184318031)) = box17503_2_gram266_run0 := by decide +kernel

private theorem box17503_2_gram266_run : box17503_2_gram264_right.bind (run row17503Orientation.signs 7 0x75a851a887a3a083a38184318031) = box17503_2_gram266_run0 :=
  box17503_2_gram266_run0_eq

private def box17503_2_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram266_run0 0 0 1 10 (79303983267751) false).map Grid.toRows)
private def box17503_2_gram266_left : Option (Grid 11) := box17503_2_gram266_leftRows.map Grid.ofRows
private theorem box17503_2_gram266_left_eq : splitChild? row17503Orientation.signs box17503_2_gram266_run0 0 0 1 10 (79303983267751) false = box17503_2_gram266_left := by decide +kernel

private def box17503_2_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram266_run0 0 0 1 10 (79303983267751) true).map Grid.toRows)
private def box17503_2_gram266_right : Option (Grid 11) := box17503_2_gram266_rightRows.map Grid.ofRows
private theorem box17503_2_gram266_right_eq : splitChild? row17503Orientation.signs box17503_2_gram266_run0 0 0 1 10 (79303983267751) true = box17503_2_gram266_right := by decide +kernel

private def box17503_2_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram266_left.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978182a071a85187a087708387a175a17451a25151a85187918487a3918375a184a154a1a381))).map Grid.toRows)
private def box17503_2_gram267_run0 : Option (Grid 11) := box17503_2_gram267_run0Rows.map Grid.ofRows
private theorem box17503_2_gram267_run0_eq : (box17503_2_gram266_left.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978182a071a85187a087708387a175a17451a25151a85187918487a3918375a184a154a1a381)) = box17503_2_gram267_run0 := by decide +kernel

private def box17503_2_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram267_run0.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978182a071a85187a087708387a175a17451a25151a8))).map Grid.toRows)
private def box17503_2_gram267_run8 : Option (Grid 11) := box17503_2_gram267_run8Rows.map Grid.ofRows
private theorem box17503_2_gram267_run8_eq : (box17503_2_gram267_run0.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978182a071a85187a087708387a175a17451a25151a8)) = box17503_2_gram267_run8 := by decide +kernel

private def box17503_2_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram267_run8.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978182a071a8))).map Grid.toRows)
private def box17503_2_gram267_run16 : Option (Grid 11) := box17503_2_gram267_run16Rows.map Grid.ofRows
private theorem box17503_2_gram267_run16_eq : (box17503_2_gram267_run8.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a1978182a071a8)) = box17503_2_gram267_run16 := by decide +kernel

private def box17503_2_gram267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram267_run16.bind (run row17503Orientation.signs 3 0x927697859285))).map Grid.toRows)
private def box17503_2_gram267_run24 : Option (Grid 11) := box17503_2_gram267_run24Rows.map Grid.ofRows
private theorem box17503_2_gram267_run24_eq : (box17503_2_gram267_run16.bind (run row17503Orientation.signs 3 0x927697859285)) = box17503_2_gram267_run24 := by decide +kernel

private theorem box17503_2_gram267_run : box17503_2_gram266_left.bind (run row17503Orientation.signs 27 0x9276978592857285957475a174a154a1978182a071a85187a087708387a175a17451a25151a85187918487a3918375a184a154a1a381) = box17503_2_gram267_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9276978592857285957475a174a154a1978182a071a85187a087708387a175a17451a25151a85187918487a3918375a184a154a1a381 box17503_2_gram267_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9276978592857285957475a174a154a1978182a071a85187a087708387a175a17451a25151a8 box17503_2_gram267_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9276978592857285957475a174a154a1978182a071a8 box17503_2_gram267_run16_eq (box17503_2_gram267_run24_eq)))

def box17503_2_gram267 : Tree 11 := .close 27 0x9276978592857285957475a174a154a1978182a071a85187a087708387a175a17451a25151a85187918487a3918375a184a154a1a381
private theorem box17503_2_gram267_checked : box17503_2_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram266_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram267_run (by decide +kernel)

private def box17503_2_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram266_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97497a175a174a1978182a071a4a97474a197817451a25151a85187a087918387a175a154a1938151a4918487a3918384a1a081a371))).map Grid.toRows)
private def box17503_2_gram268_run0 : Option (Grid 11) := box17503_2_gram268_run0Rows.map Grid.ofRows
private theorem box17503_2_gram268_run0_eq : (box17503_2_gram266_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97497a175a174a1978182a071a4a97474a197817451a25151a85187a087918387a175a154a1938151a4918487a3918384a1a081a371)) = box17503_2_gram268_run0 := by decide +kernel

private def box17503_2_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram268_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97497a175a174a1978182a071a4a97474a197817451a25151a85187a087918387a175a154a1))).map Grid.toRows)
private def box17503_2_gram268_run8 : Option (Grid 11) := box17503_2_gram268_run8Rows.map Grid.ofRows
private theorem box17503_2_gram268_run8_eq : (box17503_2_gram268_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97497a175a174a1978182a071a4a97474a197817451a25151a85187a087918387a175a154a1)) = box17503_2_gram268_run8 := by decide +kernel

private def box17503_2_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram268_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97497a175a174a1978182a071a4a97474a197817451))).map Grid.toRows)
private def box17503_2_gram268_run16 : Option (Grid 11) := box17503_2_gram268_run16Rows.map Grid.ofRows
private theorem box17503_2_gram268_run16_eq : (box17503_2_gram268_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97497a175a174a1978182a071a4a97474a197817451)) = box17503_2_gram268_run16 := by decide +kernel

private def box17503_2_gram268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram268_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97497a175a1))).map Grid.toRows)
private def box17503_2_gram268_run24 : Option (Grid 11) := box17503_2_gram268_run24Rows.map Grid.ofRows
private theorem box17503_2_gram268_run24_eq : (box17503_2_gram268_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97497a175a1)) = box17503_2_gram268_run24 := by decide +kernel

private theorem box17503_2_gram268_run : box17503_2_gram266_right.bind (run row17503Orientation.signs 32 0xa21021a99276a2857285a97497a175a174a1978182a071a4a97474a197817451a25151a85187a087918387a175a154a1938151a4918487a3918384a1a081a371) = box17503_2_gram268_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa21021a99276a2857285a97497a175a174a1978182a071a4a97474a197817451a25151a85187a087918387a175a154a1938151a4918487a3918384a1a081a371 box17503_2_gram268_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a2857285a97497a175a174a1978182a071a4a97474a197817451a25151a85187a087918387a175a154a1 box17503_2_gram268_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a2857285a97497a175a174a1978182a071a4a97474a197817451 box17503_2_gram268_run16_eq (box17503_2_gram268_run24_eq)))

def box17503_2_gram268 : Tree 11 := .close 32 0xa21021a99276a2857285a97497a175a174a1978182a071a4a97474a197817451a25151a85187a087918387a175a154a1938151a4918487a3918384a1a081a371
private theorem box17503_2_gram268_checked : box17503_2_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram266_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram268_run (by decide +kernel)

def box17503_2_gram266 : Tree 11 := .split 7 0x75a851a887a3a083a38184318031 1 10 (79303983267751) box17503_2_gram267 box17503_2_gram268
private theorem box17503_2_gram266_checked : box17503_2_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram264_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram266_run box17503_2_gram266_left_eq box17503_2_gram266_right_eq box17503_2_gram267_checked box17503_2_gram268_checked

def box17503_2_gram264 : Tree 11 := .split 2 0x53a8a381 1 8 (170531361739392) box17503_2_gram265 box17503_2_gram266
private theorem box17503_2_gram264_checked : box17503_2_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram256_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram264_run box17503_2_gram264_left_eq box17503_2_gram264_right_eq box17503_2_gram265_checked box17503_2_gram266_checked

def box17503_2_gram256 : Tree 11 := .split 2 0x51a4a371 8 10 (-66392500394355) box17503_2_gram257 box17503_2_gram264
private theorem box17503_2_gram256_checked : box17503_2_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram250_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram256_run box17503_2_gram256_left_eq box17503_2_gram256_right_eq box17503_2_gram257_checked box17503_2_gram264_checked

def box17503_2_gram250 : Tree 11 := .split 1 0x8431 1 10 (66392500394353) box17503_2_gram251 box17503_2_gram256
private theorem box17503_2_gram250_checked : box17503_2_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram244_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram250_run box17503_2_gram250_left_eq box17503_2_gram250_right_eq box17503_2_gram251_checked box17503_2_gram256_checked

def box17503_2_gram244 : Tree 11 := .split 0 0x0 1 8 (145555394350447) box17503_2_gram245 box17503_2_gram250
private theorem box17503_2_gram244_checked : box17503_2_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram236_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram244_run box17503_2_gram244_left_eq box17503_2_gram244_right_eq box17503_2_gram245_checked box17503_2_gram250_checked

def box17503_2_gram236 : Tree 11 := .split 0 0x0 1 10 (40569534647557) box17503_2_gram237 box17503_2_gram244
private theorem box17503_2_gram236_checked : box17503_2_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram235_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram236_run box17503_2_gram236_left_eq box17503_2_gram236_right_eq box17503_2_gram237_checked box17503_2_gram244_checked

private theorem box17503_2_gram269_run : box17503_2_gram235_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram235_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram235_right

private def box17503_2_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram235_right 0 0 1 10 (40569534647557) false).map Grid.toRows)
private def box17503_2_gram269_left : Option (Grid 11) := box17503_2_gram269_leftRows.map Grid.ofRows
private theorem box17503_2_gram269_left_eq : splitChild? row17503Orientation.signs box17503_2_gram235_right 0 0 1 10 (40569534647557) false = box17503_2_gram269_left := by decide +kernel

private def box17503_2_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram235_right 0 0 1 10 (40569534647557) true).map Grid.toRows)
private def box17503_2_gram269_right : Option (Grid 11) := box17503_2_gram269_rightRows.map Grid.ofRows
private theorem box17503_2_gram269_right_eq : splitChild? row17503Orientation.signs box17503_2_gram235_right 0 0 1 10 (40569534647557) true = box17503_2_gram269_right := by decide +kernel

private def box17503_2_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram269_left.bind (run row17503Orientation.signs 4 0xa87387a1a381a371))).map Grid.toRows)
private def box17503_2_gram270_run0 : Option (Grid 11) := box17503_2_gram270_run0Rows.map Grid.ofRows
private theorem box17503_2_gram270_run0_eq : (box17503_2_gram269_left.bind (run row17503Orientation.signs 4 0xa87387a1a381a371)) = box17503_2_gram270_run0 := by decide +kernel

private theorem box17503_2_gram270_run : box17503_2_gram269_left.bind (run row17503Orientation.signs 4 0xa87387a1a381a371) = box17503_2_gram270_run0 :=
  box17503_2_gram270_run0_eq

def box17503_2_gram270 : Tree 11 := .close 4 0xa87387a1a381a371
private theorem box17503_2_gram270_checked : box17503_2_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram269_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram270_run (by decide +kernel)

private theorem box17503_2_gram271_run : box17503_2_gram269_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram269_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram269_right

private def box17503_2_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram269_right 0 0 1 8 (145555394350447) false).map Grid.toRows)
private def box17503_2_gram271_left : Option (Grid 11) := box17503_2_gram271_leftRows.map Grid.ofRows
private theorem box17503_2_gram271_left_eq : splitChild? row17503Orientation.signs box17503_2_gram269_right 0 0 1 8 (145555394350447) false = box17503_2_gram271_left := by decide +kernel

private def box17503_2_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram269_right 0 0 1 8 (145555394350447) true).map Grid.toRows)
private def box17503_2_gram271_right : Option (Grid 11) := box17503_2_gram271_rightRows.map Grid.ofRows
private theorem box17503_2_gram271_right_eq : splitChild? row17503Orientation.signs box17503_2_gram269_right 0 0 1 8 (145555394350447) true = box17503_2_gram271_right := by decide +kernel

private def box17503_2_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram271_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_2_gram272_run0 : Option (Grid 11) := box17503_2_gram272_run0Rows.map Grid.ofRows
private theorem box17503_2_gram272_run0_eq : (box17503_2_gram271_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_2_gram272_run0 := by decide +kernel

private theorem box17503_2_gram272_run : box17503_2_gram271_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_2_gram272_run0 :=
  box17503_2_gram272_run0_eq

def box17503_2_gram272 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_2_gram272_checked : box17503_2_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram271_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram272_run (by decide +kernel)

private theorem box17503_2_gram273_run : box17503_2_gram271_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram271_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram271_right

private def box17503_2_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram271_right 0 0 8 10 (-14746568900761) false).map Grid.toRows)
private def box17503_2_gram273_left : Option (Grid 11) := box17503_2_gram273_leftRows.map Grid.ofRows
private theorem box17503_2_gram273_left_eq : splitChild? row17503Orientation.signs box17503_2_gram271_right 0 0 8 10 (-14746568900761) false = box17503_2_gram273_left := by decide +kernel

private def box17503_2_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram271_right 0 0 8 10 (-14746568900761) true).map Grid.toRows)
private def box17503_2_gram273_right : Option (Grid 11) := box17503_2_gram273_rightRows.map Grid.ofRows
private theorem box17503_2_gram273_right_eq : splitChild? row17503Orientation.signs box17503_2_gram271_right 0 0 8 10 (-14746568900761) true = box17503_2_gram273_right := by decide +kernel

private theorem box17503_2_gram274_run : box17503_2_gram273_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram273_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram273_left

private def box17503_2_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram273_left 0 0 1 10 (66392500394353) false).map Grid.toRows)
private def box17503_2_gram274_left : Option (Grid 11) := box17503_2_gram274_leftRows.map Grid.ofRows
private theorem box17503_2_gram274_left_eq : splitChild? row17503Orientation.signs box17503_2_gram273_left 0 0 1 10 (66392500394353) false = box17503_2_gram274_left := by decide +kernel

private def box17503_2_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram273_left 0 0 1 10 (66392500394353) true).map Grid.toRows)
private def box17503_2_gram274_right : Option (Grid 11) := box17503_2_gram274_rightRows.map Grid.ofRows
private theorem box17503_2_gram274_right_eq : splitChild? row17503Orientation.signs box17503_2_gram273_left 0 0 1 10 (66392500394353) true = box17503_2_gram274_right := by decide +kernel

private def box17503_2_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram274_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_2_gram275_run0 : Option (Grid 11) := box17503_2_gram275_run0Rows.map Grid.ofRows
private theorem box17503_2_gram275_run0_eq : (box17503_2_gram274_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_2_gram275_run0 := by decide +kernel

private theorem box17503_2_gram275_run : box17503_2_gram274_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_2_gram275_run0 :=
  box17503_2_gram275_run0_eq

def box17503_2_gram275 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_2_gram275_checked : box17503_2_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram274_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram275_run (by decide +kernel)

private def box17503_2_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram274_right.bind (run row17503Orientation.signs 4 0xa38787a3a381a041))).map Grid.toRows)
private def box17503_2_gram276_run0 : Option (Grid 11) := box17503_2_gram276_run0Rows.map Grid.ofRows
private theorem box17503_2_gram276_run0_eq : (box17503_2_gram274_right.bind (run row17503Orientation.signs 4 0xa38787a3a381a041)) = box17503_2_gram276_run0 := by decide +kernel

private theorem box17503_2_gram276_run : box17503_2_gram274_right.bind (run row17503Orientation.signs 4 0xa38787a3a381a041) = box17503_2_gram276_run0 :=
  box17503_2_gram276_run0_eq

private def box17503_2_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram276_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram276_left : Option (Grid 11) := box17503_2_gram276_leftRows.map Grid.ofRows
private theorem box17503_2_gram276_left_eq : splitChild? row17503Orientation.signs box17503_2_gram276_run0 0 0 1 8 (170531361739392) false = box17503_2_gram276_left := by decide +kernel

private def box17503_2_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram276_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram276_right : Option (Grid 11) := box17503_2_gram276_rightRows.map Grid.ofRows
private theorem box17503_2_gram276_right_eq : splitChild? row17503Orientation.signs box17503_2_gram276_run0 0 0 1 8 (170531361739392) true = box17503_2_gram276_right := by decide +kernel

private def box17503_2_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram276_left.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_2_gram277_run0 : Option (Grid 11) := box17503_2_gram277_run0Rows.map Grid.ofRows
private theorem box17503_2_gram277_run0_eq : (box17503_2_gram276_left.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_2_gram277_run0 := by decide +kernel

private theorem box17503_2_gram277_run : box17503_2_gram276_left.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_2_gram277_run0 :=
  box17503_2_gram277_run0_eq

def box17503_2_gram277 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_2_gram277_checked : box17503_2_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram276_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram277_run (by decide +kernel)

private def box17503_2_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram276_right.bind (run row17503Orientation.signs 8 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a881a7a187a0875183a083607387a1a871a37190418731703153a871a870a86194918487a39183a08384a1a38184318031))).map Grid.toRows)
private def box17503_2_gram278_run0 : Option (Grid 11) := box17503_2_gram278_run0Rows.map Grid.ofRows
private theorem box17503_2_gram278_run0_eq : (box17503_2_gram276_right.bind (run row17503Orientation.signs 8 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a881a7a187a0875183a083607387a1a871a37190418731703153a871a870a86194918487a39183a08384a1a38184318031)) = box17503_2_gram278_run0 := by decide +kernel

private def box17503_2_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram278_run0.bind (run row17503Orientation.signs 8 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a881a7a187a0875183a083607387a1a871a37190418731703153a871a870a86194))).map Grid.toRows)
private def box17503_2_gram278_run8 : Option (Grid 11) := box17503_2_gram278_run8Rows.map Grid.ofRows
private theorem box17503_2_gram278_run8_eq : (box17503_2_gram278_run0.bind (run row17503Orientation.signs 8 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a881a7a187a0875183a083607387a1a871a37190418731703153a871a870a86194)) = box17503_2_gram278_run8 := by decide +kernel

private def box17503_2_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram278_run8.bind (run row17503Orientation.signs 8 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a881a7a187a0875183a083607387a1a871))).map Grid.toRows)
private def box17503_2_gram278_run16 : Option (Grid 11) := box17503_2_gram278_run16Rows.map Grid.ofRows
private theorem box17503_2_gram278_run16_eq : (box17503_2_gram278_run8.bind (run row17503Orientation.signs 8 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a881a7a187a0875183a083607387a1a871)) = box17503_2_gram278_run16 := by decide +kernel

private def box17503_2_gram278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram278_run16.bind (run row17503Orientation.signs 8 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a8))).map Grid.toRows)
private def box17503_2_gram278_run24 : Option (Grid 11) := box17503_2_gram278_run24Rows.map Grid.ofRows
private theorem box17503_2_gram278_run24_eq : (box17503_2_gram278_run16.bind (run row17503Orientation.signs 8 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a8)) = box17503_2_gram278_run24 := by decide +kernel

private def box17503_2_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram278_run24.bind (run row17503Orientation.signs 7 0x80949062605284a192a140a1a081))).map Grid.toRows)
private def box17503_2_gram278_run32 : Option (Grid 11) := box17503_2_gram278_run32Rows.map Grid.ofRows
private theorem box17503_2_gram278_run32_eq : (box17503_2_gram278_run24.bind (run row17503Orientation.signs 7 0x80949062605284a192a140a1a081)) = box17503_2_gram278_run32 := by decide +kernel

private theorem box17503_2_gram278_run : box17503_2_gram276_right.bind (run row17503Orientation.signs 39 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a881a7a187a0875183a083607387a1a871a37190418731703153a871a870a86194918487a39183a08384a1a38184318031) = box17503_2_gram278_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a881a7a187a0875183a083607387a1a871a37190418731703153a871a870a86194918487a39183a08384a1a38184318031 box17503_2_gram278_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a881a7a187a0875183a083607387a1a871a37190418731703153a871a870a86194 box17503_2_gram278_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a881a7a187a0875183a083607387a1a871 box17503_2_gram278_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a8 box17503_2_gram278_run24_eq (box17503_2_gram278_run32_eq))))

def box17503_2_gram278 : Tree 11 := .close 39 0x80949062605284a192a140a1a0816571a251a9418031215075a851a850a881a7a187a0875183a083607387a1a871a37190418731703153a871a870a86194918487a39183a08384a1a38184318031
private theorem box17503_2_gram278_checked : box17503_2_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram276_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram278_run (by decide +kernel)

def box17503_2_gram276 : Tree 11 := .split 4 0xa38787a3a381a041 1 8 (170531361739392) box17503_2_gram277 box17503_2_gram278
private theorem box17503_2_gram276_checked : box17503_2_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram274_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram276_run box17503_2_gram276_left_eq box17503_2_gram276_right_eq box17503_2_gram277_checked box17503_2_gram278_checked

def box17503_2_gram274 : Tree 11 := .split 0 0x0 1 10 (66392500394353) box17503_2_gram275 box17503_2_gram276
private theorem box17503_2_gram274_checked : box17503_2_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram273_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram274_run box17503_2_gram274_left_eq box17503_2_gram274_right_eq box17503_2_gram275_checked box17503_2_gram276_checked

private def box17503_2_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram273_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_2_gram279_run0 : Option (Grid 11) := box17503_2_gram279_run0Rows.map Grid.ofRows
private theorem box17503_2_gram279_run0_eq : (box17503_2_gram273_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_2_gram279_run0 := by decide +kernel

private theorem box17503_2_gram279_run : box17503_2_gram273_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_2_gram279_run0 :=
  box17503_2_gram279_run0_eq

def box17503_2_gram279 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_2_gram279_checked : box17503_2_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram273_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram279_run (by decide +kernel)

def box17503_2_gram273 : Tree 11 := .split 0 0x0 8 10 (-14746568900761) box17503_2_gram274 box17503_2_gram279
private theorem box17503_2_gram273_checked : box17503_2_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram271_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram273_run box17503_2_gram273_left_eq box17503_2_gram273_right_eq box17503_2_gram274_checked box17503_2_gram279_checked

def box17503_2_gram271 : Tree 11 := .split 0 0x0 1 8 (145555394350447) box17503_2_gram272 box17503_2_gram273
private theorem box17503_2_gram271_checked : box17503_2_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram269_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram271_run box17503_2_gram271_left_eq box17503_2_gram271_right_eq box17503_2_gram272_checked box17503_2_gram273_checked

def box17503_2_gram269 : Tree 11 := .split 0 0x0 1 10 (40569534647557) box17503_2_gram270 box17503_2_gram271
private theorem box17503_2_gram269_checked : box17503_2_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram235_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram269_run box17503_2_gram269_left_eq box17503_2_gram269_right_eq box17503_2_gram270_checked box17503_2_gram271_checked

def box17503_2_gram235 : Tree 11 := .split 0 0x0 8 10 (-40569534647558) box17503_2_gram236 box17503_2_gram269
private theorem box17503_2_gram235_checked : box17503_2_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram233_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram235_run box17503_2_gram235_left_eq box17503_2_gram235_right_eq box17503_2_gram236_checked box17503_2_gram269_checked

def box17503_2_gram233 : Tree 11 := .split 0 0x0 1 8 (95603459572557) box17503_2_gram234 box17503_2_gram235
theorem box17503_2_gram233_checked : box17503_2_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram233_run box17503_2_gram233_left_eq box17503_2_gram233_right_eq box17503_2_gram234_checked box17503_2_gram235_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
