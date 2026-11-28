module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box03.Bounds

/-! # Gram checks for row 27823 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram0_left.bind (run row27823Orientation.signs 4 0xa38743b973b8b753))).map Grid.toRows)
private def box27823_3_gram1_run0 : Option (Grid 12) := box27823_3_gram1_run0Rows.map Grid.ofRows
private theorem box27823_3_gram1_run0_eq : (box27823_3_gram0_left.bind (run row27823Orientation.signs 4 0xa38743b973b8b753)) = box27823_3_gram1_run0 := by decide +kernel

private theorem box27823_3_gram1_run : box27823_3_gram0_left.bind (run row27823Orientation.signs 4 0xa38743b973b8b753) = box27823_3_gram1_run0 :=
  box27823_3_gram1_run0_eq

private def box27823_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram1_run0 0 0 1 11 (92249468418268) false).map Grid.toRows)
private def box27823_3_gram1_left : Option (Grid 12) := box27823_3_gram1_leftRows.map Grid.ofRows
private theorem box27823_3_gram1_left_eq : splitChild? row27823Orientation.signs box27823_3_gram1_run0 0 0 1 11 (92249468418268) false = box27823_3_gram1_left := by decide +kernel

private def box27823_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram1_run0 0 0 1 11 (92249468418268) true).map Grid.toRows)
private def box27823_3_gram1_right : Option (Grid 12) := box27823_3_gram1_rightRows.map Grid.ofRows
private theorem box27823_3_gram1_right_eq : splitChild? row27823Orientation.signs box27823_3_gram1_run0 0 0 1 11 (92249468418268) true = box27823_3_gram1_right := by decide +kernel

private theorem box27823_3_gram2_run : box27823_3_gram1_left.bind (run row27823Orientation.signs 0 0x0) = box27823_3_gram1_left :=
  run_from_zero row27823Orientation.signs 0 box27823_3_gram1_left

private def box27823_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram1_left 0 0 3 11 (-143094906321507) false).map Grid.toRows)
private def box27823_3_gram2_left : Option (Grid 12) := box27823_3_gram2_leftRows.map Grid.ofRows
private theorem box27823_3_gram2_left_eq : splitChild? row27823Orientation.signs box27823_3_gram1_left 0 0 3 11 (-143094906321507) false = box27823_3_gram2_left := by decide +kernel

private def box27823_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram1_left 0 0 3 11 (-143094906321507) true).map Grid.toRows)
private def box27823_3_gram2_right : Option (Grid 12) := box27823_3_gram2_rightRows.map Grid.ofRows
private theorem box27823_3_gram2_right_eq : splitChild? row27823Orientation.signs box27823_3_gram1_left 0 0 3 11 (-143094906321507) true = box27823_3_gram2_right := by decide +kernel

private def box27823_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram2_left.bind (run row27823Orientation.signs 32 0x42314321213043a742a732a7a39474939783a953a253a573a39498b373b8a387a9b4b341b490421073b8b783b083b07380739753b3414031b49073b8b783b083b073807353b243b1b341b49073b8b193b783b083b0738073b341914073b8b493b783403143b973b832b5b493b753b25343b1))).map Grid.toRows)
private def box27823_3_gram3_run0 : Option (Grid 12) := box27823_3_gram3_run0Rows.map Grid.ofRows
private theorem box27823_3_gram3_run0_eq : (box27823_3_gram2_left.bind (run row27823Orientation.signs 32 0x42314321213043a742a732a7a39474939783a953a253a573a39498b373b8a387a9b4b341b490421073b8b783b083b07380739753b3414031b49073b8b783b083b073807353b243b1b341b49073b8b193b783b083b0738073b341914073b8b493b783403143b973b832b5b493b753b25343b1)) = box27823_3_gram3_run0 := by decide +kernel

private def box27823_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram3_run0.bind (run row27823Orientation.signs 25 0x42314321213043a742a732a7a39474939783a953a253a573a39498b373b8a387a9b4b341b490421073b8b783b083b0738073))).map Grid.toRows)
private def box27823_3_gram3_run32 : Option (Grid 12) := box27823_3_gram3_run32Rows.map Grid.ofRows
private theorem box27823_3_gram3_run32_eq : (box27823_3_gram3_run0.bind (run row27823Orientation.signs 25 0x42314321213043a742a732a7a39474939783a953a253a573a39498b373b8a387a9b4b341b490421073b8b783b083b0738073)) = box27823_3_gram3_run32 := by decide +kernel

private theorem box27823_3_gram3_run : box27823_3_gram2_left.bind (run row27823Orientation.signs 57 0x42314321213043a742a732a7a39474939783a953a253a573a39498b373b8a387a9b4b341b490421073b8b783b083b07380739753b3414031b49073b8b783b083b073807353b243b1b341b49073b8b193b783b083b0738073b341914073b8b493b783403143b973b832b5b493b753b25343b1) = box27823_3_gram3_run32 :=
  run_from_eq row27823Orientation.signs 32 25 0x42314321213043a742a732a7a39474939783a953a253a573a39498b373b8a387a9b4b341b490421073b8b783b083b07380739753b3414031b49073b8b783b083b073807353b243b1b341b49073b8b193b783b083b0738073b341914073b8b493b783403143b973b832b5b493b753b25343b1 box27823_3_gram3_run0_eq (box27823_3_gram3_run32_eq)

def box27823_3_gram3 : Tree 12 := .close 57 0x42314321213043a742a732a7a39474939783a953a253a573a39498b373b8a387a9b4b341b490421073b8b783b083b07380739753b3414031b49073b8b783b083b073807353b243b1b341b49073b8b193b783b083b0738073b341914073b8b493b783403143b973b832b5b493b753b25343b1
private theorem box27823_3_gram3_checked : box27823_3_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram3_run (by decide +kernel)

private theorem box27823_3_gram4_run : box27823_3_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_3_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_3_gram2_right

private def box27823_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram2_right 0 0 1 11 (57553608218148) false).map Grid.toRows)
private def box27823_3_gram4_left : Option (Grid 12) := box27823_3_gram4_leftRows.map Grid.ofRows
private theorem box27823_3_gram4_left_eq : splitChild? row27823Orientation.signs box27823_3_gram2_right 0 0 1 11 (57553608218148) false = box27823_3_gram4_left := by decide +kernel

private def box27823_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram2_right 0 0 1 11 (57553608218148) true).map Grid.toRows)
private def box27823_3_gram4_right : Option (Grid 12) := box27823_3_gram4_rightRows.map Grid.ofRows
private theorem box27823_3_gram4_right_eq : splitChild? row27823Orientation.signs box27823_3_gram2_right 0 0 1 11 (57553608218148) true = box27823_3_gram4_right := by decide +kernel

private def box27823_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram4_left.bind (run row27823Orientation.signs 4 0x50214210321021b5))).map Grid.toRows)
private def box27823_3_gram5_run0 : Option (Grid 12) := box27823_3_gram5_run0Rows.map Grid.ofRows
private theorem box27823_3_gram5_run0_eq : (box27823_3_gram4_left.bind (run row27823Orientation.signs 4 0x50214210321021b5)) = box27823_3_gram5_run0 := by decide +kernel

private theorem box27823_3_gram5_run : box27823_3_gram4_left.bind (run row27823Orientation.signs 4 0x50214210321021b5) = box27823_3_gram5_run0 :=
  box27823_3_gram5_run0_eq

private def box27823_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram5_run0 0 0 3 11 (-122050466127363) false).map Grid.toRows)
private def box27823_3_gram5_left : Option (Grid 12) := box27823_3_gram5_leftRows.map Grid.ofRows
private theorem box27823_3_gram5_left_eq : splitChild? row27823Orientation.signs box27823_3_gram5_run0 0 0 3 11 (-122050466127363) false = box27823_3_gram5_left := by decide +kernel

private def box27823_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram5_run0 0 0 3 11 (-122050466127363) true).map Grid.toRows)
private def box27823_3_gram5_right : Option (Grid 12) := box27823_3_gram5_rightRows.map Grid.ofRows
private theorem box27823_3_gram5_right_eq : splitChild? row27823Orientation.signs box27823_3_gram5_run0 0 0 3 11 (-122050466127363) true = box27823_3_gram5_right := by decide +kernel

private def box27823_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram5_left.bind (run row27823Orientation.signs 10 0x85939783b0838073975343b973b898b3b753b253))).map Grid.toRows)
private def box27823_3_gram6_run0 : Option (Grid 12) := box27823_3_gram6_run0Rows.map Grid.ofRows
private theorem box27823_3_gram6_run0_eq : (box27823_3_gram5_left.bind (run row27823Orientation.signs 10 0x85939783b0838073975343b973b898b3b753b253)) = box27823_3_gram6_run0 := by decide +kernel

private theorem box27823_3_gram6_run : box27823_3_gram5_left.bind (run row27823Orientation.signs 10 0x85939783b0838073975343b973b898b3b753b253) = box27823_3_gram6_run0 :=
  box27823_3_gram6_run0_eq

private def box27823_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram6_run0 0 0 1 11 (40205678118088) false).map Grid.toRows)
private def box27823_3_gram6_left : Option (Grid 12) := box27823_3_gram6_leftRows.map Grid.ofRows
private theorem box27823_3_gram6_left_eq : splitChild? row27823Orientation.signs box27823_3_gram6_run0 0 0 1 11 (40205678118088) false = box27823_3_gram6_left := by decide +kernel

private def box27823_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram6_run0 0 0 1 11 (40205678118088) true).map Grid.toRows)
private def box27823_3_gram6_right : Option (Grid 12) := box27823_3_gram6_rightRows.map Grid.ofRows
private theorem box27823_3_gram6_right_eq : splitChild? row27823Orientation.signs box27823_3_gram6_run0 0 0 1 11 (40205678118088) true = box27823_3_gram6_right := by decide +kernel

private def box27823_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram6_left.bind (run row27823Orientation.signs 32 0x52a4a254a5b3a573a372ba4254b142b1a281b241b421532121b0b4905490321032b942a792b6a386a19491b39253905382b152b142b140b1a281b251b051502121b0b49074905310321063b991b821b57095968581b3b49365b243b182b150b1b251b051b031))).map Grid.toRows)
private def box27823_3_gram7_run0 : Option (Grid 12) := box27823_3_gram7_run0Rows.map Grid.ofRows
private theorem box27823_3_gram7_run0_eq : (box27823_3_gram6_left.bind (run row27823Orientation.signs 32 0x52a4a254a5b3a573a372ba4254b142b1a281b241b421532121b0b4905490321032b942a792b6a386a19491b39253905382b152b142b140b1a281b251b051502121b0b49074905310321063b991b821b57095968581b3b49365b243b182b150b1b251b051b031)) = box27823_3_gram7_run0 := by decide +kernel

private def box27823_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram7_run0.bind (run row27823Orientation.signs 19 0x52a4a254a5b3a573a372ba4254b142b1a281b241b421532121b0b4905490321032b942a792b6))).map Grid.toRows)
private def box27823_3_gram7_run32 : Option (Grid 12) := box27823_3_gram7_run32Rows.map Grid.ofRows
private theorem box27823_3_gram7_run32_eq : (box27823_3_gram7_run0.bind (run row27823Orientation.signs 19 0x52a4a254a5b3a573a372ba4254b142b1a281b241b421532121b0b4905490321032b942a792b6)) = box27823_3_gram7_run32 := by decide +kernel

private theorem box27823_3_gram7_run : box27823_3_gram6_left.bind (run row27823Orientation.signs 51 0x52a4a254a5b3a573a372ba4254b142b1a281b241b421532121b0b4905490321032b942a792b6a386a19491b39253905382b152b142b140b1a281b251b051502121b0b49074905310321063b991b821b57095968581b3b49365b243b182b150b1b251b051b031) = box27823_3_gram7_run32 :=
  run_from_eq row27823Orientation.signs 32 19 0x52a4a254a5b3a573a372ba4254b142b1a281b241b421532121b0b4905490321032b942a792b6a386a19491b39253905382b152b142b140b1a281b251b051502121b0b49074905310321063b991b821b57095968581b3b49365b243b182b150b1b251b051b031 box27823_3_gram7_run0_eq (box27823_3_gram7_run32_eq)

def box27823_3_gram7 : Tree 12 := .close 51 0x52a4a254a5b3a573a372ba4254b142b1a281b241b421532121b0b4905490321032b942a792b6a386a19491b39253905382b152b142b140b1a281b251b051502121b0b49074905310321063b991b821b57095968581b3b49365b243b182b150b1b251b051b031
private theorem box27823_3_gram7_checked : box27823_3_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram7_run (by decide +kernel)

private def box27823_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram6_right.bind (run row27823Orientation.signs 25 0xb052b0425042543252b1b2514231b240321042b621b661b46184b08380b1b0414231403164a8b493849384b154b143b1b031))).map Grid.toRows)
private def box27823_3_gram8_run0 : Option (Grid 12) := box27823_3_gram8_run0Rows.map Grid.ofRows
private theorem box27823_3_gram8_run0_eq : (box27823_3_gram6_right.bind (run row27823Orientation.signs 25 0xb052b0425042543252b1b2514231b240321042b621b661b46184b08380b1b0414231403164a8b493849384b154b143b1b031)) = box27823_3_gram8_run0 := by decide +kernel

private theorem box27823_3_gram8_run : box27823_3_gram6_right.bind (run row27823Orientation.signs 25 0xb052b0425042543252b1b2514231b240321042b621b661b46184b08380b1b0414231403164a8b493849384b154b143b1b031) = box27823_3_gram8_run0 :=
  box27823_3_gram8_run0_eq

def box27823_3_gram8 : Tree 12 := .close 25 0xb052b0425042543252b1b2514231b240321042b621b661b46184b08380b1b0414231403164a8b493849384b154b143b1b031
private theorem box27823_3_gram8_checked : box27823_3_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram8_run (by decide +kernel)

def box27823_3_gram6 : Tree 12 := .split 10 0x85939783b0838073975343b973b898b3b753b253 1 11 (40205678118088) box27823_3_gram7 box27823_3_gram8
private theorem box27823_3_gram6_checked : box27823_3_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram6_run box27823_3_gram6_left_eq box27823_3_gram6_right_eq box27823_3_gram7_checked box27823_3_gram8_checked

private def box27823_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram5_right.bind (run row27823Orientation.signs 10 0xb251b031b08380318193a19491b3849391b898b3))).map Grid.toRows)
private def box27823_3_gram9_run0 : Option (Grid 12) := box27823_3_gram9_run0Rows.map Grid.ofRows
private theorem box27823_3_gram9_run0_eq : (box27823_3_gram5_right.bind (run row27823Orientation.signs 10 0xb251b031b08380318193a19491b3849391b898b3)) = box27823_3_gram9_run0 := by decide +kernel

private theorem box27823_3_gram9_run : box27823_3_gram5_right.bind (run row27823Orientation.signs 10 0xb251b031b08380318193a19491b3849391b898b3) = box27823_3_gram9_run0 :=
  box27823_3_gram9_run0_eq

private def box27823_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram9_run0 0 0 1 11 (40205678118088) false).map Grid.toRows)
private def box27823_3_gram9_left : Option (Grid 12) := box27823_3_gram9_leftRows.map Grid.ofRows
private theorem box27823_3_gram9_left_eq : splitChild? row27823Orientation.signs box27823_3_gram9_run0 0 0 1 11 (40205678118088) false = box27823_3_gram9_left := by decide +kernel

private def box27823_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram9_run0 0 0 1 11 (40205678118088) true).map Grid.toRows)
private def box27823_3_gram9_right : Option (Grid 12) := box27823_3_gram9_rightRows.map Grid.ofRows
private theorem box27823_3_gram9_right_eq : splitChild? row27823Orientation.signs box27823_3_gram9_run0 0 0 1 11 (40205678118088) true = box27823_3_gram9_right := by decide +kernel

private def box27823_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram9_left.bind (run row27823Orientation.signs 27 0xa084a0b2ba62a06284b140b1a2816081b261b051502161b021b0b4908490b21061a8a19491b3908382b180b1b251b051b031502121b0))).map Grid.toRows)
private def box27823_3_gram10_run0 : Option (Grid 12) := box27823_3_gram10_run0Rows.map Grid.ofRows
private theorem box27823_3_gram10_run0_eq : (box27823_3_gram9_left.bind (run row27823Orientation.signs 27 0xa084a0b2ba62a06284b140b1a2816081b261b051502161b021b0b4908490b21061a8a19491b3908382b180b1b251b051b031502121b0)) = box27823_3_gram10_run0 := by decide +kernel

private theorem box27823_3_gram10_run : box27823_3_gram9_left.bind (run row27823Orientation.signs 27 0xa084a0b2ba62a06284b140b1a2816081b261b051502161b021b0b4908490b21061a8a19491b3908382b180b1b251b051b031502121b0) = box27823_3_gram10_run0 :=
  box27823_3_gram10_run0_eq

def box27823_3_gram10 : Tree 12 := .close 27 0xa084a0b2ba62a06284b140b1a2816081b261b051502161b021b0b4908490b21061a8a19491b3908382b180b1b251b051b031502121b0
private theorem box27823_3_gram10_checked : box27823_3_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram10_run (by decide +kernel)

private def box27823_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram9_right.bind (run row27823Orientation.signs 12 0xa094a06260b1a981a28121b091b861a8a184849384b143b1))).map Grid.toRows)
private def box27823_3_gram11_run0 : Option (Grid 12) := box27823_3_gram11_run0Rows.map Grid.ofRows
private theorem box27823_3_gram11_run0_eq : (box27823_3_gram9_right.bind (run row27823Orientation.signs 12 0xa094a06260b1a981a28121b091b861a8a184849384b143b1)) = box27823_3_gram11_run0 := by decide +kernel

private theorem box27823_3_gram11_run : box27823_3_gram9_right.bind (run row27823Orientation.signs 12 0xa094a06260b1a981a28121b091b861a8a184849384b143b1) = box27823_3_gram11_run0 :=
  box27823_3_gram11_run0_eq

def box27823_3_gram11 : Tree 12 := .close 12 0xa094a06260b1a981a28121b091b861a8a184849384b143b1
private theorem box27823_3_gram11_checked : box27823_3_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram11_run (by decide +kernel)

def box27823_3_gram9 : Tree 12 := .split 10 0xb251b031b08380318193a19491b3849391b898b3 1 11 (40205678118088) box27823_3_gram10 box27823_3_gram11
private theorem box27823_3_gram9_checked : box27823_3_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_3_gram9_run box27823_3_gram9_left_eq box27823_3_gram9_right_eq box27823_3_gram10_checked box27823_3_gram11_checked

def box27823_3_gram5 : Tree 12 := .split 4 0x50214210321021b5 3 11 (-122050466127363) box27823_3_gram6 box27823_3_gram9
private theorem box27823_3_gram5_checked : box27823_3_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram5_run box27823_3_gram5_left_eq box27823_3_gram5_right_eq box27823_3_gram6_checked box27823_3_gram9_checked

private def box27823_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram4_right.bind (run row27823Orientation.signs 5 0xb041403184b143b1b031))).map Grid.toRows)
private def box27823_3_gram12_run0 : Option (Grid 12) := box27823_3_gram12_run0Rows.map Grid.ofRows
private theorem box27823_3_gram12_run0_eq : (box27823_3_gram4_right.bind (run row27823Orientation.signs 5 0xb041403184b143b1b031)) = box27823_3_gram12_run0 := by decide +kernel

private theorem box27823_3_gram12_run : box27823_3_gram4_right.bind (run row27823Orientation.signs 5 0xb041403184b143b1b031) = box27823_3_gram12_run0 :=
  box27823_3_gram12_run0_eq

private def box27823_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram12_run0 0 0 3 11 (-122050466127363) false).map Grid.toRows)
private def box27823_3_gram12_left : Option (Grid 12) := box27823_3_gram12_leftRows.map Grid.ofRows
private theorem box27823_3_gram12_left_eq : splitChild? row27823Orientation.signs box27823_3_gram12_run0 0 0 3 11 (-122050466127363) false = box27823_3_gram12_left := by decide +kernel

private def box27823_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram12_run0 0 0 3 11 (-122050466127363) true).map Grid.toRows)
private def box27823_3_gram12_right : Option (Grid 12) := box27823_3_gram12_rightRows.map Grid.ofRows
private theorem box27823_3_gram12_right_eq : splitChild? row27823Orientation.signs box27823_3_gram12_run0 0 0 3 11 (-122050466127363) true = box27823_3_gram12_right := by decide +kernel

private def box27823_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram12_left.bind (run row27823Orientation.signs 17 0x312032a7a394a253a5b1a981a341ba84a184b493849343b973b898b391b3b75343b1))).map Grid.toRows)
private def box27823_3_gram13_run0 : Option (Grid 12) := box27823_3_gram13_run0Rows.map Grid.ofRows
private theorem box27823_3_gram13_run0_eq : (box27823_3_gram12_left.bind (run row27823Orientation.signs 17 0x312032a7a394a253a5b1a981a341ba84a184b493849343b973b898b391b3b75343b1)) = box27823_3_gram13_run0 := by decide +kernel

private theorem box27823_3_gram13_run : box27823_3_gram12_left.bind (run row27823Orientation.signs 17 0x312032a7a394a253a5b1a981a341ba84a184b493849343b973b898b391b3b75343b1) = box27823_3_gram13_run0 :=
  box27823_3_gram13_run0_eq

def box27823_3_gram13 : Tree 12 := .close 17 0x312032a7a394a253a5b1a981a341ba84a184b493849343b973b898b391b3b75343b1
private theorem box27823_3_gram13_checked : box27823_3_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram13_run (by decide +kernel)

private def box27823_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram12_right.bind (run row27823Orientation.signs 22 0x60a8a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493))).map Grid.toRows)
private def box27823_3_gram14_run0 : Option (Grid 12) := box27823_3_gram14_run0Rows.map Grid.ofRows
private theorem box27823_3_gram14_run0_eq : (box27823_3_gram12_right.bind (run row27823Orientation.signs 22 0x60a8a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493)) = box27823_3_gram14_run0 := by decide +kernel

private theorem box27823_3_gram14_run : box27823_3_gram12_right.bind (run row27823Orientation.signs 22 0x60a8a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493) = box27823_3_gram14_run0 :=
  box27823_3_gram14_run0_eq

private def box27823_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram14_run0 0 0 1 11 (74901538318208) false).map Grid.toRows)
private def box27823_3_gram14_left : Option (Grid 12) := box27823_3_gram14_leftRows.map Grid.ofRows
private theorem box27823_3_gram14_left_eq : splitChild? row27823Orientation.signs box27823_3_gram14_run0 0 0 1 11 (74901538318208) false = box27823_3_gram14_left := by decide +kernel

private def box27823_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram14_run0 0 0 1 11 (74901538318208) true).map Grid.toRows)
private def box27823_3_gram14_right : Option (Grid 12) := box27823_3_gram14_rightRows.map Grid.ofRows
private theorem box27823_3_gram14_right_eq : splitChild? row27823Orientation.signs box27823_3_gram14_run0 0 0 1 11 (74901538318208) true = box27823_3_gram14_right := by decide +kernel

private def box27823_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram14_left.bind (run row27823Orientation.signs 26 0xa0949083a06260b180a1b03180a4a253a372a062a5b18091b041403191b861a860a8a18481b38493a253a062a5b184b143b1ba81))).map Grid.toRows)
private def box27823_3_gram15_run0 : Option (Grid 12) := box27823_3_gram15_run0Rows.map Grid.ofRows
private theorem box27823_3_gram15_run0_eq : (box27823_3_gram14_left.bind (run row27823Orientation.signs 26 0xa0949083a06260b180a1b03180a4a253a372a062a5b18091b041403191b861a860a8a18481b38493a253a062a5b184b143b1ba81)) = box27823_3_gram15_run0 := by decide +kernel

private theorem box27823_3_gram15_run : box27823_3_gram14_left.bind (run row27823Orientation.signs 26 0xa0949083a06260b180a1b03180a4a253a372a062a5b18091b041403191b861a860a8a18481b38493a253a062a5b184b143b1ba81) = box27823_3_gram15_run0 :=
  box27823_3_gram15_run0_eq

def box27823_3_gram15 : Tree 12 := .close 26 0xa0949083a06260b180a1b03180a4a253a372a062a5b18091b041403191b861a860a8a18481b38493a253a062a5b184b143b1ba81
private theorem box27823_3_gram15_checked : box27823_3_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram15_run (by decide +kernel)

private def box27823_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram14_right.bind (run row27823Orientation.signs 15 0x913090a4a062a2814031215060b4a184b493849384b143b150b1b041b031))).map Grid.toRows)
private def box27823_3_gram16_run0 : Option (Grid 12) := box27823_3_gram16_run0Rows.map Grid.ofRows
private theorem box27823_3_gram16_run0_eq : (box27823_3_gram14_right.bind (run row27823Orientation.signs 15 0x913090a4a062a2814031215060b4a184b493849384b143b150b1b041b031)) = box27823_3_gram16_run0 := by decide +kernel

private theorem box27823_3_gram16_run : box27823_3_gram14_right.bind (run row27823Orientation.signs 15 0x913090a4a062a2814031215060b4a184b493849384b143b150b1b041b031) = box27823_3_gram16_run0 :=
  box27823_3_gram16_run0_eq

def box27823_3_gram16 : Tree 12 := .close 15 0x913090a4a062a2814031215060b4a184b493849384b143b150b1b041b031
private theorem box27823_3_gram16_checked : box27823_3_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram16_run (by decide +kernel)

def box27823_3_gram14 : Tree 12 := .split 22 0x60a8a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493 1 11 (74901538318208) box27823_3_gram15 box27823_3_gram16
private theorem box27823_3_gram14_checked : box27823_3_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27823_3_gram14_run box27823_3_gram14_left_eq box27823_3_gram14_right_eq box27823_3_gram15_checked box27823_3_gram16_checked

def box27823_3_gram12 : Tree 12 := .split 5 0xb041403184b143b1b031 3 11 (-122050466127363) box27823_3_gram13 box27823_3_gram14
private theorem box27823_3_gram12_checked : box27823_3_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_3_gram12_run box27823_3_gram12_left_eq box27823_3_gram12_right_eq box27823_3_gram13_checked box27823_3_gram14_checked

def box27823_3_gram4 : Tree 12 := .split 0 0x0 1 11 (57553608218148) box27823_3_gram5 box27823_3_gram12
private theorem box27823_3_gram4_checked : box27823_3_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_3_gram4_run box27823_3_gram4_left_eq box27823_3_gram4_right_eq box27823_3_gram5_checked box27823_3_gram12_checked

def box27823_3_gram2 : Tree 12 := .split 0 0x0 3 11 (-143094906321507) box27823_3_gram3 box27823_3_gram4
private theorem box27823_3_gram2_checked : box27823_3_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram2_run box27823_3_gram2_left_eq box27823_3_gram2_right_eq box27823_3_gram3_checked box27823_3_gram4_checked

private def box27823_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram1_right.bind (run row27823Orientation.signs 32 0xa094a983a062a2312130a310321021a7a394a094a184a06284b1a3b1a981a2812150b184a184849350b160b498b3b493b19398b184b19140b310a1866184b041b031403164a871b5b184b4938493914398b184b143b1))).map Grid.toRows)
private def box27823_3_gram17_run0 : Option (Grid 12) := box27823_3_gram17_run0Rows.map Grid.ofRows
private theorem box27823_3_gram17_run0_eq : (box27823_3_gram1_right.bind (run row27823Orientation.signs 32 0xa094a983a062a2312130a310321021a7a394a094a184a06284b1a3b1a981a2812150b184a184849350b160b498b3b493b19398b184b19140b310a1866184b041b031403164a871b5b184b4938493914398b184b143b1)) = box27823_3_gram17_run0 := by decide +kernel

private def box27823_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram17_run0.bind (run row27823Orientation.signs 11 0xa094a983a062a2312130a310321021a7a394a094a184))).map Grid.toRows)
private def box27823_3_gram17_run32 : Option (Grid 12) := box27823_3_gram17_run32Rows.map Grid.ofRows
private theorem box27823_3_gram17_run32_eq : (box27823_3_gram17_run0.bind (run row27823Orientation.signs 11 0xa094a983a062a2312130a310321021a7a394a094a184)) = box27823_3_gram17_run32 := by decide +kernel

private theorem box27823_3_gram17_run : box27823_3_gram1_right.bind (run row27823Orientation.signs 43 0xa094a983a062a2312130a310321021a7a394a094a184a06284b1a3b1a981a2812150b184a184849350b160b498b3b493b19398b184b19140b310a1866184b041b031403164a871b5b184b4938493914398b184b143b1) = box27823_3_gram17_run32 :=
  run_from_eq row27823Orientation.signs 32 11 0xa094a983a062a2312130a310321021a7a394a094a184a06284b1a3b1a981a2812150b184a184849350b160b498b3b493b19398b184b19140b310a1866184b041b031403164a871b5b184b4938493914398b184b143b1 box27823_3_gram17_run0_eq (box27823_3_gram17_run32_eq)

def box27823_3_gram17 : Tree 12 := .close 43 0xa094a983a062a2312130a310321021a7a394a094a184a06284b1a3b1a981a2812150b184a184849350b160b498b3b493b19398b184b19140b310a1866184b041b031403164a871b5b184b4938493914398b184b143b1
private theorem box27823_3_gram17_checked : box27823_3_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram17_run (by decide +kernel)

def box27823_3_gram1 : Tree 12 := .split 4 0xa38743b973b8b753 1 11 (92249468418268) box27823_3_gram2 box27823_3_gram17
theorem box27823_3_gram1_checked : box27823_3_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram1_run box27823_3_gram1_left_eq box27823_3_gram1_right_eq box27823_3_gram2_checked box27823_3_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
