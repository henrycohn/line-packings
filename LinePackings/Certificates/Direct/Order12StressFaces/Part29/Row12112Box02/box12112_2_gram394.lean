module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_2_gram394_run : box12112_2_gram250_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram250_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram250_right

private def box12112_2_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram250_right 0 0 2 8 (-109511385614276) false).map Grid.toRows)
private def box12112_2_gram394_left : Option (Grid 12) := box12112_2_gram394_leftRows.map Grid.ofRows
private theorem box12112_2_gram394_left_eq : splitChild? row12112Orientation.signs box12112_2_gram250_right 0 0 2 8 (-109511385614276) false = box12112_2_gram394_left := by decide +kernel

private def box12112_2_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram250_right 0 0 2 8 (-109511385614276) true).map Grid.toRows)
private def box12112_2_gram394_right : Option (Grid 12) := box12112_2_gram394_rightRows.map Grid.ofRows
private theorem box12112_2_gram394_right_eq : splitChild? row12112Orientation.signs box12112_2_gram250_right 0 0 2 8 (-109511385614276) true = box12112_2_gram394_right := by decide +kernel

private theorem box12112_2_gram395_run : box12112_2_gram394_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram394_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram394_left

private def box12112_2_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram394_left 0 0 2 3 (77334155482886) false).map Grid.toRows)
private def box12112_2_gram395_left : Option (Grid 12) := box12112_2_gram395_leftRows.map Grid.ofRows
private theorem box12112_2_gram395_left_eq : splitChild? row12112Orientation.signs box12112_2_gram394_left 0 0 2 3 (77334155482886) false = box12112_2_gram395_left := by decide +kernel

private def box12112_2_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram394_left 0 0 2 3 (77334155482886) true).map Grid.toRows)
private def box12112_2_gram395_right : Option (Grid 12) := box12112_2_gram395_rightRows.map Grid.ofRows
private theorem box12112_2_gram395_right_eq : splitChild? row12112Orientation.signs box12112_2_gram394_left 0 0 2 3 (77334155482886) true = box12112_2_gram395_right := by decide +kernel

private def box12112_2_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram395_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b387b873b362))).map Grid.toRows)
private def box12112_2_gram396_run0 : Option (Grid 12) := box12112_2_gram396_run0Rows.map Grid.ofRows
private theorem box12112_2_gram396_run0_eq : (box12112_2_gram395_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b387b873b362)) = box12112_2_gram396_run0 := by decide +kernel

private theorem box12112_2_gram396_run : box12112_2_gram395_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b387b873b362) = box12112_2_gram396_run0 :=
  box12112_2_gram396_run0_eq

private def box12112_2_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram396_run0 0 0 3 6 (155821048947326) false).map Grid.toRows)
private def box12112_2_gram396_left : Option (Grid 12) := box12112_2_gram396_leftRows.map Grid.ofRows
private theorem box12112_2_gram396_left_eq : splitChild? row12112Orientation.signs box12112_2_gram396_run0 0 0 3 6 (155821048947326) false = box12112_2_gram396_left := by decide +kernel

private def box12112_2_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram396_run0 0 0 3 6 (155821048947326) true).map Grid.toRows)
private def box12112_2_gram396_right : Option (Grid 12) := box12112_2_gram396_rightRows.map Grid.ofRows
private theorem box12112_2_gram396_right_eq : splitChild? row12112Orientation.signs box12112_2_gram396_run0 0 0 3 6 (155821048947326) true = box12112_2_gram396_right := by decide +kernel

private def box12112_2_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram396_left.bind (run row12112Orientation.signs 32 0x65828231213032b6b387b8738673b362b38776b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263))).map Grid.toRows)
private def box12112_2_gram397_run0 : Option (Grid 12) := box12112_2_gram397_run0Rows.map Grid.ofRows
private theorem box12112_2_gram397_run0_eq : (box12112_2_gram396_left.bind (run row12112Orientation.signs 32 0x65828231213032b6b387b8738673b362b38776b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263)) = box12112_2_gram397_run0 := by decide +kernel

private def box12112_2_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram397_run0.bind (run row12112Orientation.signs 6 0x65828231213032b6b387b873))).map Grid.toRows)
private def box12112_2_gram397_run32 : Option (Grid 12) := box12112_2_gram397_run32Rows.map Grid.ofRows
private theorem box12112_2_gram397_run32_eq : (box12112_2_gram397_run0.bind (run row12112Orientation.signs 6 0x65828231213032b6b387b873)) = box12112_2_gram397_run32 := by decide +kernel

private theorem box12112_2_gram397_run : box12112_2_gram396_left.bind (run row12112Orientation.signs 38 0x65828231213032b6b387b8738673b362b38776b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263) = box12112_2_gram397_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x65828231213032b6b387b8738673b362b38776b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263 box12112_2_gram397_run0_eq (box12112_2_gram397_run32_eq)

private def box12112_2_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram397_run32 0 0 2 8 (-150337709575423) false).map Grid.toRows)
private def box12112_2_gram397_left : Option (Grid 12) := box12112_2_gram397_leftRows.map Grid.ofRows
private theorem box12112_2_gram397_left_eq : splitChild? row12112Orientation.signs box12112_2_gram397_run32 0 0 2 8 (-150337709575423) false = box12112_2_gram397_left := by decide +kernel

private def box12112_2_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram397_run32 0 0 2 8 (-150337709575423) true).map Grid.toRows)
private def box12112_2_gram397_right : Option (Grid 12) := box12112_2_gram397_rightRows.map Grid.ofRows
private theorem box12112_2_gram397_right_eq : splitChild? row12112Orientation.signs box12112_2_gram397_run32 0 0 2 8 (-150337709575423) true = box12112_2_gram397_right := by decide +kernel

private def box12112_2_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram397_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_2_gram398_run0 : Option (Grid 12) := box12112_2_gram398_run0Rows.map Grid.ofRows
private theorem box12112_2_gram398_run0_eq : (box12112_2_gram397_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362)) = box12112_2_gram398_run0 := by decide +kernel

private def box12112_2_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram398_run0.bind (run row12112Orientation.signs 12 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6))).map Grid.toRows)
private def box12112_2_gram398_run32 : Option (Grid 12) := box12112_2_gram398_run32Rows.map Grid.ofRows
private theorem box12112_2_gram398_run32_eq : (box12112_2_gram398_run0.bind (run row12112Orientation.signs 12 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6)) = box12112_2_gram398_run32 := by decide +kernel

private theorem box12112_2_gram398_run : box12112_2_gram397_left.bind (run row12112Orientation.signs 44 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362) = box12112_2_gram398_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362 box12112_2_gram398_run0_eq (box12112_2_gram398_run32_eq)

private def box12112_2_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram398_run32 0 0 3 6 (131560554921533) false).map Grid.toRows)
private def box12112_2_gram398_left : Option (Grid 12) := box12112_2_gram398_leftRows.map Grid.ofRows
private theorem box12112_2_gram398_left_eq : splitChild? row12112Orientation.signs box12112_2_gram398_run32 0 0 3 6 (131560554921533) false = box12112_2_gram398_left := by decide +kernel

private def box12112_2_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram398_run32 0 0 3 6 (131560554921533) true).map Grid.toRows)
private def box12112_2_gram398_right : Option (Grid 12) := box12112_2_gram398_rightRows.map Grid.ofRows
private theorem box12112_2_gram398_right_eq : splitChild? row12112Orientation.signs box12112_2_gram398_run32 0 0 3 6 (131560554921533) true = box12112_2_gram398_right := by decide +kernel

private def box12112_2_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram398_left.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b583b873b563b36265328231a3212130b38732b6a285a194b873b2639172b3628152a132813251322130a3b853b8a2b8a3b7b38732b6a8b5a285728572b3b583b873b5637563b263b36265328231a721213053b8b38732b6a8b5a285728576b372b3b873b5637563b263b3628132823121305120b38732b6a8b5728576b3b873b5637563b2635063b362653281326032))).map Grid.toRows)
private def box12112_2_gram399_run0 : Option (Grid 12) := box12112_2_gram399_run0Rows.map Grid.ofRows
private theorem box12112_2_gram399_run0_eq : (box12112_2_gram398_left.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b583b873b563b36265328231a3212130b38732b6a285a194b873b2639172b3628152a132813251322130a3b853b8a2b8a3b7b38732b6a8b5a285728572b3b583b873b5637563b263b36265328231a721213053b8b38732b6a8b5a285728576b372b3b873b5637563b263b3628132823121305120b38732b6a8b5728576b3b873b5637563b2635063b362653281326032)) = box12112_2_gram399_run0 := by decide +kernel

private def box12112_2_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram399_run0.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b583b873b563b36265328231a3212130b38732b6a285a194b873b2639172b3628152a132813251322130a3b853b8a2b8a3b7b38732b6a8b5a285728572b3b583b873b5637563b263b36265328231a721))).map Grid.toRows)
private def box12112_2_gram399_run32 : Option (Grid 12) := box12112_2_gram399_run32Rows.map Grid.ofRows
private theorem box12112_2_gram399_run32_eq : (box12112_2_gram399_run0.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b583b873b563b36265328231a3212130b38732b6a285a194b873b2639172b3628152a132813251322130a3b853b8a2b8a3b7b38732b6a8b5a285728572b3b583b873b5637563b263b36265328231a721)) = box12112_2_gram399_run32 := by decide +kernel

private def box12112_2_gram399_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram399_run32.bind (run row12112Orientation.signs 11 0x32b6b285b5a3b583b873b563b36265328231a3212130))).map Grid.toRows)
private def box12112_2_gram399_run64 : Option (Grid 12) := box12112_2_gram399_run64Rows.map Grid.ofRows
private theorem box12112_2_gram399_run64_eq : (box12112_2_gram399_run32.bind (run row12112Orientation.signs 11 0x32b6b285b5a3b583b873b563b36265328231a3212130)) = box12112_2_gram399_run64 := by decide +kernel

private theorem box12112_2_gram399_run : box12112_2_gram398_left.bind (run row12112Orientation.signs 75 0x32b6b285b5a3b583b873b563b36265328231a3212130b38732b6a285a194b873b2639172b3628152a132813251322130a3b853b8a2b8a3b7b38732b6a8b5a285728572b3b583b873b5637563b263b36265328231a721213053b8b38732b6a8b5a285728576b372b3b873b5637563b263b3628132823121305120b38732b6a8b5728576b3b873b5637563b2635063b362653281326032) = box12112_2_gram399_run64 :=
  run_from_eq row12112Orientation.signs 32 43 0x32b6b285b5a3b583b873b563b36265328231a3212130b38732b6a285a194b873b2639172b3628152a132813251322130a3b853b8a2b8a3b7b38732b6a8b5a285728572b3b583b873b5637563b263b36265328231a721213053b8b38732b6a8b5a285728576b372b3b873b5637563b263b3628132823121305120b38732b6a8b5728576b3b873b5637563b2635063b362653281326032 box12112_2_gram399_run0_eq (run_from_eq row12112Orientation.signs 32 11 0x32b6b285b5a3b583b873b563b36265328231a3212130b38732b6a285a194b873b2639172b3628152a132813251322130a3b853b8a2b8a3b7b38732b6a8b5a285728572b3b583b873b5637563b263b36265328231a721 box12112_2_gram399_run32_eq (box12112_2_gram399_run64_eq))

def box12112_2_gram399 : Tree 12 := .close 75 0x32b6b285b5a3b583b873b563b36265328231a3212130b38732b6a285a194b873b2639172b3628152a132813251322130a3b853b8a2b8a3b7b38732b6a8b5a285728572b3b583b873b5637563b263b36265328231a721213053b8b38732b6a8b5a285728576b372b3b873b5637563b263b3628132823121305120b38732b6a8b5728576b3b873b5637563b2635063b362653281326032
private theorem box12112_2_gram399_checked : box12112_2_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram398_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram399_run (by decide +kernel)

private def box12112_2_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram398_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_2_gram400_run0 : Option (Grid 12) := box12112_2_gram400_run0Rows.map Grid.ofRows
private theorem box12112_2_gram400_run0_eq : (box12112_2_gram398_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_2_gram400_run0 := by decide +kernel

private theorem box12112_2_gram400_run : box12112_2_gram398_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_2_gram400_run0 :=
  box12112_2_gram400_run0_eq

def box12112_2_gram400 : Tree 12 := .close 2 0x803232b6
private theorem box12112_2_gram400_checked : box12112_2_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram398_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram400_run (by decide +kernel)

def box12112_2_gram398 : Tree 12 := .split 44 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362 3 6 (131560554921533) box12112_2_gram399 box12112_2_gram400
private theorem box12112_2_gram398_checked : box12112_2_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram397_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram398_run box12112_2_gram398_left_eq box12112_2_gram398_right_eq box12112_2_gram399_checked box12112_2_gram400_checked

private def box12112_2_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram397_right.bind (run row12112Orientation.signs 32 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b263b362b263))).map Grid.toRows)
private def box12112_2_gram401_run0 : Option (Grid 12) := box12112_2_gram401_run0Rows.map Grid.ofRows
private theorem box12112_2_gram401_run0_eq : (box12112_2_gram397_right.bind (run row12112Orientation.signs 32 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b263b362b263)) = box12112_2_gram401_run0 := by decide +kernel

private def box12112_2_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram401_run0.bind (run row12112Orientation.signs 10 0x32b6b387b873b362b38732b6b873b263b362b387))).map Grid.toRows)
private def box12112_2_gram401_run32 : Option (Grid 12) := box12112_2_gram401_run32Rows.map Grid.ofRows
private theorem box12112_2_gram401_run32_eq : (box12112_2_gram401_run0.bind (run row12112Orientation.signs 10 0x32b6b387b873b362b38732b6b873b263b362b387)) = box12112_2_gram401_run32 := by decide +kernel

private theorem box12112_2_gram401_run : box12112_2_gram397_right.bind (run row12112Orientation.signs 42 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b263b362b263) = box12112_2_gram401_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b263b362b263 box12112_2_gram401_run0_eq (box12112_2_gram401_run32_eq)

private def box12112_2_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram401_run32 0 0 3 6 (131560554921533) false).map Grid.toRows)
private def box12112_2_gram401_left : Option (Grid 12) := box12112_2_gram401_leftRows.map Grid.ofRows
private theorem box12112_2_gram401_left_eq : splitChild? row12112Orientation.signs box12112_2_gram401_run32 0 0 3 6 (131560554921533) false = box12112_2_gram401_left := by decide +kernel

private def box12112_2_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram401_run32 0 0 3 6 (131560554921533) true).map Grid.toRows)
private def box12112_2_gram401_right : Option (Grid 12) := box12112_2_gram401_rightRows.map Grid.ofRows
private theorem box12112_2_gram401_right_eq : splitChild? row12112Orientation.signs box12112_2_gram401_run32 0 0 3 6 (131560554921533) true = box12112_2_gram401_right := by decide +kernel

private def box12112_2_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram401_left.bind (run row12112Orientation.signs 13 0x32b6b273b362b38732b67285b8737563b2636532b38776b3b873))).map Grid.toRows)
private def box12112_2_gram402_run0 : Option (Grid 12) := box12112_2_gram402_run0Rows.map Grid.ofRows
private theorem box12112_2_gram402_run0_eq : (box12112_2_gram401_left.bind (run row12112Orientation.signs 13 0x32b6b273b362b38732b67285b8737563b2636532b38776b3b873)) = box12112_2_gram402_run0 := by decide +kernel

private theorem box12112_2_gram402_run : box12112_2_gram401_left.bind (run row12112Orientation.signs 13 0x32b6b273b362b38732b67285b8737563b2636532b38776b3b873) = box12112_2_gram402_run0 :=
  box12112_2_gram402_run0_eq

def box12112_2_gram402 : Tree 12 := .close 13 0x32b6b273b362b38732b67285b8737563b2636532b38776b3b873
private theorem box12112_2_gram402_checked : box12112_2_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram401_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram402_run (by decide +kernel)

private def box12112_2_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram401_right.bind (run row12112Orientation.signs 9 0xb273b263b36232b672857563b263b3626532))).map Grid.toRows)
private def box12112_2_gram403_run0 : Option (Grid 12) := box12112_2_gram403_run0Rows.map Grid.ofRows
private theorem box12112_2_gram403_run0_eq : (box12112_2_gram401_right.bind (run row12112Orientation.signs 9 0xb273b263b36232b672857563b263b3626532)) = box12112_2_gram403_run0 := by decide +kernel

private theorem box12112_2_gram403_run : box12112_2_gram401_right.bind (run row12112Orientation.signs 9 0xb273b263b36232b672857563b263b3626532) = box12112_2_gram403_run0 :=
  box12112_2_gram403_run0_eq

def box12112_2_gram403 : Tree 12 := .close 9 0xb273b263b36232b672857563b263b3626532
private theorem box12112_2_gram403_checked : box12112_2_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram401_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram403_run (by decide +kernel)

def box12112_2_gram401 : Tree 12 := .split 42 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b387b873b263b362b263 3 6 (131560554921533) box12112_2_gram402 box12112_2_gram403
private theorem box12112_2_gram401_checked : box12112_2_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram397_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram401_run box12112_2_gram401_left_eq box12112_2_gram401_right_eq box12112_2_gram402_checked box12112_2_gram403_checked

def box12112_2_gram397 : Tree 12 := .split 38 0x65828231213032b6b387b8738673b362b38776b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263 2 8 (-150337709575423) box12112_2_gram398 box12112_2_gram401
private theorem box12112_2_gram397_checked : box12112_2_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram396_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram397_run box12112_2_gram397_left_eq box12112_2_gram397_right_eq box12112_2_gram398_checked box12112_2_gram401_checked

private def box12112_2_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram396_right.bind (run row12112Orientation.signs 11 0x326565836582865286328231213032b6b38665838673))).map Grid.toRows)
private def box12112_2_gram404_run0 : Option (Grid 12) := box12112_2_gram404_run0Rows.map Grid.ofRows
private theorem box12112_2_gram404_run0_eq : (box12112_2_gram396_right.bind (run row12112Orientation.signs 11 0x326565836582865286328231213032b6b38665838673)) = box12112_2_gram404_run0 := by decide +kernel

private theorem box12112_2_gram404_run : box12112_2_gram396_right.bind (run row12112Orientation.signs 11 0x326565836582865286328231213032b6b38665838673) = box12112_2_gram404_run0 :=
  box12112_2_gram404_run0_eq

def box12112_2_gram404 : Tree 12 := .close 11 0x326565836582865286328231213032b6b38665838673
private theorem box12112_2_gram404_checked : box12112_2_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram396_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram404_run (by decide +kernel)

def box12112_2_gram396 : Tree 12 := .split 7 0xb387b873b387b873b387b873b362 3 6 (155821048947326) box12112_2_gram397 box12112_2_gram404
private theorem box12112_2_gram396_checked : box12112_2_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram395_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram396_run box12112_2_gram396_left_eq box12112_2_gram396_right_eq box12112_2_gram397_checked box12112_2_gram404_checked

private def box12112_2_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram395_right.bind (run row12112Orientation.signs 32 0xb387b873b387b873b362b06260323210b3877283b873b362823121303210b387b8732130b387b8738132b387b873b3623210b387b87321303210b387b8736582b36221303210b2968673927182317621213061203210728361322130321072302130))).map Grid.toRows)
private def box12112_2_gram405_run0 : Option (Grid 12) := box12112_2_gram405_run0Rows.map Grid.ofRows
private theorem box12112_2_gram405_run0_eq : (box12112_2_gram395_right.bind (run row12112Orientation.signs 32 0xb387b873b387b873b362b06260323210b3877283b873b362823121303210b387b8732130b387b8738132b387b873b3623210b387b87321303210b387b8736582b36221303210b2968673927182317621213061203210728361322130321072302130)) = box12112_2_gram405_run0 := by decide +kernel

private def box12112_2_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram405_run0.bind (run row12112Orientation.signs 17 0xb387b873b387b873b362b06260323210b3877283b873b362823121303210b387b873))).map Grid.toRows)
private def box12112_2_gram405_run32 : Option (Grid 12) := box12112_2_gram405_run32Rows.map Grid.ofRows
private theorem box12112_2_gram405_run32_eq : (box12112_2_gram405_run0.bind (run row12112Orientation.signs 17 0xb387b873b387b873b362b06260323210b3877283b873b362823121303210b387b873)) = box12112_2_gram405_run32 := by decide +kernel

private theorem box12112_2_gram405_run : box12112_2_gram395_right.bind (run row12112Orientation.signs 49 0xb387b873b387b873b362b06260323210b3877283b873b362823121303210b387b8732130b387b8738132b387b873b3623210b387b87321303210b387b8736582b36221303210b2968673927182317621213061203210728361322130321072302130) = box12112_2_gram405_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb387b873b387b873b362b06260323210b3877283b873b362823121303210b387b8732130b387b8738132b387b873b3623210b387b87321303210b387b8736582b36221303210b2968673927182317621213061203210728361322130321072302130 box12112_2_gram405_run0_eq (box12112_2_gram405_run32_eq)

private def box12112_2_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram405_run32 0 0 3 6 (155821048947326) false).map Grid.toRows)
private def box12112_2_gram405_left : Option (Grid 12) := box12112_2_gram405_leftRows.map Grid.ofRows
private theorem box12112_2_gram405_left_eq : splitChild? row12112Orientation.signs box12112_2_gram405_run32 0 0 3 6 (155821048947326) false = box12112_2_gram405_left := by decide +kernel

private def box12112_2_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram405_run32 0 0 3 6 (155821048947326) true).map Grid.toRows)
private def box12112_2_gram405_right : Option (Grid 12) := box12112_2_gram405_rightRows.map Grid.ofRows
private theorem box12112_2_gram405_right_eq : splitChild? row12112Orientation.signs box12112_2_gram405_run32 0 0 3 6 (155821048947326) true = box12112_2_gram405_right := by decide +kernel

private def box12112_2_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram405_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b387b873b3624031a721b3877285b873b2634391a2517521b3629362513292715186a1948673b173b2639162516265326132))).map Grid.toRows)
private def box12112_2_gram406_run0 : Option (Grid 12) := box12112_2_gram406_run0Rows.map Grid.ofRows
private theorem box12112_2_gram406_run0_eq : (box12112_2_gram405_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b387b873b3624031a721b3877285b873b2634391a2517521b3629362513292715186a1948673b173b2639162516265326132)) = box12112_2_gram406_run0 := by decide +kernel

private theorem box12112_2_gram406_run : box12112_2_gram405_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b387b873b3624031a721b3877285b873b2634391a2517521b3629362513292715186a1948673b173b2639162516265326132) = box12112_2_gram406_run0 :=
  box12112_2_gram406_run0_eq

private def box12112_2_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram406_run0 0 0 3 6 (131560554921533) false).map Grid.toRows)
private def box12112_2_gram406_left : Option (Grid 12) := box12112_2_gram406_leftRows.map Grid.ofRows
private theorem box12112_2_gram406_left_eq : splitChild? row12112Orientation.signs box12112_2_gram406_run0 0 0 3 6 (131560554921533) false = box12112_2_gram406_left := by decide +kernel

private def box12112_2_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram406_run0 0 0 3 6 (131560554921533) true).map Grid.toRows)
private def box12112_2_gram406_right : Option (Grid 12) := box12112_2_gram406_rightRows.map Grid.ofRows
private theorem box12112_2_gram406_right_eq : splitChild? row12112Orientation.signs box12112_2_gram406_run0 0 0 3 6 (131560554921533) true = box12112_2_gram406_right := by decide +kernel

private def box12112_2_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram406_left.bind (run row12112Orientation.signs 32 0xb1a2b172a152a2b1a25151bab1a472b3b563b263b372b172b362a152a2b1b480728572b3b873b263b063b372b172b362b132a132a34140317521a3b7b38772b3b873b2637263b372b36243917683b263b36293629162653261326032))).map Grid.toRows)
private def box12112_2_gram407_run0 : Option (Grid 12) := box12112_2_gram407_run0Rows.map Grid.ofRows
private theorem box12112_2_gram407_run0_eq : (box12112_2_gram406_left.bind (run row12112Orientation.signs 32 0xb1a2b172a152a2b1a25151bab1a472b3b563b263b372b172b362a152a2b1b480728572b3b873b263b063b372b172b362b132a132a34140317521a3b7b38772b3b873b2637263b372b36243917683b263b36293629162653261326032)) = box12112_2_gram407_run0 := by decide +kernel

private def box12112_2_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram407_run0.bind (run row12112Orientation.signs 14 0xb1a2b172a152a2b1a25151bab1a472b3b563b263b372b172b362a152))).map Grid.toRows)
private def box12112_2_gram407_run32 : Option (Grid 12) := box12112_2_gram407_run32Rows.map Grid.ofRows
private theorem box12112_2_gram407_run32_eq : (box12112_2_gram407_run0.bind (run row12112Orientation.signs 14 0xb1a2b172a152a2b1a25151bab1a472b3b563b263b372b172b362a152)) = box12112_2_gram407_run32 := by decide +kernel

private theorem box12112_2_gram407_run : box12112_2_gram406_left.bind (run row12112Orientation.signs 46 0xb1a2b172a152a2b1a25151bab1a472b3b563b263b372b172b362a152a2b1b480728572b3b873b263b063b372b172b362b132a132a34140317521a3b7b38772b3b873b2637263b372b36243917683b263b36293629162653261326032) = box12112_2_gram407_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a2b172a152a2b1a25151bab1a472b3b563b263b372b172b362a152a2b1b480728572b3b873b263b063b372b172b362b132a132a34140317521a3b7b38772b3b873b2637263b372b36243917683b263b36293629162653261326032 box12112_2_gram407_run0_eq (box12112_2_gram407_run32_eq)

def box12112_2_gram407 : Tree 12 := .close 46 0xb1a2b172a152a2b1a25151bab1a472b3b563b263b372b172b362a152a2b1b480728572b3b873b263b063b372b172b362b132a132a34140317521a3b7b38772b3b873b2637263b372b36243917683b263b36293629162653261326032
private theorem box12112_2_gram407_checked : box12112_2_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram406_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram407_run (by decide +kernel)

private def box12112_2_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram406_right.bind (run row12112Orientation.signs 27 0xb142b43242b14351425154ba51bab1a4b583b873b563b372b172b362a1326521b480a3b8a3b772b3b873b263b063b362b06261326032))).map Grid.toRows)
private def box12112_2_gram408_run0 : Option (Grid 12) := box12112_2_gram408_run0Rows.map Grid.ofRows
private theorem box12112_2_gram408_run0_eq : (box12112_2_gram406_right.bind (run row12112Orientation.signs 27 0xb142b43242b14351425154ba51bab1a4b583b873b563b372b172b362a1326521b480a3b8a3b772b3b873b263b063b362b06261326032)) = box12112_2_gram408_run0 := by decide +kernel

private theorem box12112_2_gram408_run : box12112_2_gram406_right.bind (run row12112Orientation.signs 27 0xb142b43242b14351425154ba51bab1a4b583b873b563b372b172b362a1326521b480a3b8a3b772b3b873b263b063b362b06261326032) = box12112_2_gram408_run0 :=
  box12112_2_gram408_run0_eq

def box12112_2_gram408 : Tree 12 := .close 27 0xb142b43242b14351425154ba51bab1a4b583b873b563b372b172b362a1326521b480a3b8a3b772b3b873b263b063b362b06261326032
private theorem box12112_2_gram408_checked : box12112_2_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram408_run (by decide +kernel)

def box12112_2_gram406 : Tree 12 := .split 32 0xb387b873b263b362b387b873b263b387b873b3624031a721b3877285b873b2634391a2517521b3629362513292715186a1948673b173b2639162516265326132 3 6 (131560554921533) box12112_2_gram407 box12112_2_gram408
private theorem box12112_2_gram406_checked : box12112_2_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram405_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram406_run box12112_2_gram406_left_eq box12112_2_gram406_right_eq box12112_2_gram407_checked box12112_2_gram408_checked

private def box12112_2_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram405_right.bind (run row12112Orientation.signs 18 0x80638653605353625062865263526532603232b653866385658360838673653276216130))).map Grid.toRows)
private def box12112_2_gram409_run0 : Option (Grid 12) := box12112_2_gram409_run0Rows.map Grid.ofRows
private theorem box12112_2_gram409_run0_eq : (box12112_2_gram405_right.bind (run row12112Orientation.signs 18 0x80638653605353625062865263526532603232b653866385658360838673653276216130)) = box12112_2_gram409_run0 := by decide +kernel

private theorem box12112_2_gram409_run : box12112_2_gram405_right.bind (run row12112Orientation.signs 18 0x80638653605353625062865263526532603232b653866385658360838673653276216130) = box12112_2_gram409_run0 :=
  box12112_2_gram409_run0_eq

def box12112_2_gram409 : Tree 12 := .close 18 0x80638653605353625062865263526532603232b653866385658360838673653276216130
private theorem box12112_2_gram409_checked : box12112_2_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram405_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram409_run (by decide +kernel)

def box12112_2_gram405 : Tree 12 := .split 49 0xb387b873b387b873b362b06260323210b3877283b873b362823121303210b387b8732130b387b8738132b387b873b3623210b387b87321303210b387b8736582b36221303210b2968673927182317621213061203210728361322130321072302130 3 6 (155821048947326) box12112_2_gram406 box12112_2_gram409
private theorem box12112_2_gram405_checked : box12112_2_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram395_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram405_run box12112_2_gram405_left_eq box12112_2_gram405_right_eq box12112_2_gram406_checked box12112_2_gram409_checked

def box12112_2_gram395 : Tree 12 := .split 0 0x0 2 3 (77334155482886) box12112_2_gram396 box12112_2_gram405
private theorem box12112_2_gram395_checked : box12112_2_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram394_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram395_run box12112_2_gram395_left_eq box12112_2_gram395_right_eq box12112_2_gram396_checked box12112_2_gram405_checked

private theorem box12112_2_gram410_run : box12112_2_gram394_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram394_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram394_right

private def box12112_2_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram394_right 0 0 2 3 (81611448964875) false).map Grid.toRows)
private def box12112_2_gram410_left : Option (Grid 12) := box12112_2_gram410_leftRows.map Grid.ofRows
private theorem box12112_2_gram410_left_eq : splitChild? row12112Orientation.signs box12112_2_gram394_right 0 0 2 3 (81611448964875) false = box12112_2_gram410_left := by decide +kernel

private def box12112_2_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram394_right 0 0 2 3 (81611448964875) true).map Grid.toRows)
private def box12112_2_gram410_right : Option (Grid 12) := box12112_2_gram410_rightRows.map Grid.ofRows
private theorem box12112_2_gram410_right_eq : splitChild? row12112Orientation.signs box12112_2_gram394_right 0 0 2 3 (81611448964875) true = box12112_2_gram410_right := by decide +kernel

private theorem box12112_2_gram411_run : box12112_2_gram410_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram410_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram410_left

private def box12112_2_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram410_left 0 0 3 6 (155821048947326) false).map Grid.toRows)
private def box12112_2_gram411_left : Option (Grid 12) := box12112_2_gram411_leftRows.map Grid.ofRows
private theorem box12112_2_gram411_left_eq : splitChild? row12112Orientation.signs box12112_2_gram410_left 0 0 3 6 (155821048947326) false = box12112_2_gram411_left := by decide +kernel

private def box12112_2_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram410_left 0 0 3 6 (155821048947326) true).map Grid.toRows)
private def box12112_2_gram411_right : Option (Grid 12) := box12112_2_gram411_rightRows.map Grid.ofRows
private theorem box12112_2_gram411_right_eq : splitChild? row12112Orientation.signs box12112_2_gram410_left 0 0 3 6 (155821048947326) true = box12112_2_gram411_right := by decide +kernel

private def box12112_2_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram411_left.bind (run row12112Orientation.signs 32 0xb38732b682b3b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b387b873b263b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_2_gram412_run0 : Option (Grid 12) := box12112_2_gram412_run0Rows.map Grid.ofRows
private theorem box12112_2_gram412_run0_eq : (box12112_2_gram411_left.bind (run row12112Orientation.signs 32 0xb38732b682b3b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b387b873b263b362b387b873b263b362b387b873b263b362)) = box12112_2_gram412_run0 := by decide +kernel

private def box12112_2_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram412_run0.bind (run row12112Orientation.signs 23 0xb38732b682b3b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387))).map Grid.toRows)
private def box12112_2_gram412_run32 : Option (Grid 12) := box12112_2_gram412_run32Rows.map Grid.ofRows
private theorem box12112_2_gram412_run32_eq : (box12112_2_gram412_run0.bind (run row12112Orientation.signs 23 0xb38732b682b3b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387)) = box12112_2_gram412_run32 := by decide +kernel

private theorem box12112_2_gram412_run : box12112_2_gram411_left.bind (run row12112Orientation.signs 55 0xb38732b682b3b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b387b873b263b362b387b873b263b362b387b873b263b362) = box12112_2_gram412_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb38732b682b3b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b387b873b263b362b387b873b263b362b387b873b263b362 box12112_2_gram412_run0_eq (box12112_2_gram412_run32_eq)

private def box12112_2_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram412_run32 0 0 2 8 (-76972093047928) false).map Grid.toRows)
private def box12112_2_gram412_left : Option (Grid 12) := box12112_2_gram412_leftRows.map Grid.ofRows
private theorem box12112_2_gram412_left_eq : splitChild? row12112Orientation.signs box12112_2_gram412_run32 0 0 2 8 (-76972093047928) false = box12112_2_gram412_left := by decide +kernel

private def box12112_2_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram412_run32 0 0 2 8 (-76972093047928) true).map Grid.toRows)
private def box12112_2_gram412_right : Option (Grid 12) := box12112_2_gram412_rightRows.map Grid.ofRows
private theorem box12112_2_gram412_right_eq : splitChild? row12112Orientation.signs box12112_2_gram412_run32 0 0 2 8 (-76972093047928) true = box12112_2_gram412_right := by decide +kernel

private def box12112_2_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram412_left.bind (run row12112Orientation.signs 19 0x3182813282312130321032b62183813281302130b38732b6b873b36281628062613260322130))).map Grid.toRows)
private def box12112_2_gram413_run0 : Option (Grid 12) := box12112_2_gram413_run0Rows.map Grid.ofRows
private theorem box12112_2_gram413_run0_eq : (box12112_2_gram412_left.bind (run row12112Orientation.signs 19 0x3182813282312130321032b62183813281302130b38732b6b873b36281628062613260322130)) = box12112_2_gram413_run0 := by decide +kernel

private theorem box12112_2_gram413_run : box12112_2_gram412_left.bind (run row12112Orientation.signs 19 0x3182813282312130321032b62183813281302130b38732b6b873b36281628062613260322130) = box12112_2_gram413_run0 :=
  box12112_2_gram413_run0_eq

def box12112_2_gram413 : Tree 12 := .close 19 0x3182813282312130321032b62183813281302130b38732b6b873b36281628062613260322130
private theorem box12112_2_gram413_checked : box12112_2_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram412_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram413_run (by decide +kernel)

private def box12112_2_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram412_right.bind (run row12112Orientation.signs 4 0x8162813261322130))).map Grid.toRows)
private def box12112_2_gram414_run0 : Option (Grid 12) := box12112_2_gram414_run0Rows.map Grid.ofRows
private theorem box12112_2_gram414_run0_eq : (box12112_2_gram412_right.bind (run row12112Orientation.signs 4 0x8162813261322130)) = box12112_2_gram414_run0 := by decide +kernel

private theorem box12112_2_gram414_run : box12112_2_gram412_right.bind (run row12112Orientation.signs 4 0x8162813261322130) = box12112_2_gram414_run0 :=
  box12112_2_gram414_run0_eq

def box12112_2_gram414 : Tree 12 := .close 4 0x8162813261322130
private theorem box12112_2_gram414_checked : box12112_2_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram414_run (by decide +kernel)

def box12112_2_gram412 : Tree 12 := .split 55 0xb38732b682b3b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b387b873b263b362b387b873b263b362b387b873b263b362 2 8 (-76972093047928) box12112_2_gram413 box12112_2_gram414
private theorem box12112_2_gram412_checked : box12112_2_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram411_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram412_run box12112_2_gram412_left_eq box12112_2_gram412_right_eq box12112_2_gram413_checked box12112_2_gram414_checked

private def box12112_2_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram411_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673))).map Grid.toRows)
private def box12112_2_gram415_run0 : Option (Grid 12) := box12112_2_gram415_run0Rows.map Grid.ofRows
private theorem box12112_2_gram415_run0_eq : (box12112_2_gram411_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673)) = box12112_2_gram415_run0 := by decide +kernel

private theorem box12112_2_gram415_run : box12112_2_gram411_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b660838673) = box12112_2_gram415_run0 :=
  box12112_2_gram415_run0_eq

def box12112_2_gram415 : Tree 12 := .close 8 0x2183816261326130213032b660838673
private theorem box12112_2_gram415_checked : box12112_2_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram411_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram415_run (by decide +kernel)

def box12112_2_gram411 : Tree 12 := .split 0 0x0 3 6 (155821048947326) box12112_2_gram412 box12112_2_gram415
private theorem box12112_2_gram411_checked : box12112_2_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram410_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram411_run box12112_2_gram411_left_eq box12112_2_gram411_right_eq box12112_2_gram412_checked box12112_2_gram415_checked

private def box12112_2_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram410_right.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182b3629362916281628062613251326032439192717280213086206320b12061203210b3875186b2767083b873b063618260829172b36293628062867376217280213032105198b387b2767083b873958270329271823172317621728371836582916281628062927182318673916281626132603292718231762121303210b3877283b8738673b3628231762121303210b3877283b87381626132823121303210b387b8738673b362816276326132213061203210728386732130321072302130))).map Grid.toRows)
private def box12112_2_gram416_run0 : Option (Grid 12) := box12112_2_gram416_run0Rows.map Grid.ofRows
private theorem box12112_2_gram416_run0_eq : (box12112_2_gram410_right.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182b3629362916281628062613251326032439192717280213086206320b12061203210b3875186b2767083b873b063618260829172b36293628062867376217280213032105198b387b2767083b873958270329271823172317621728371836582916281628062927182318673916281626132603292718231762121303210b3877283b8738673b3628231762121303210b3877283b87381626132823121303210b387b8738673b362816276326132213061203210728386732130321072302130)) = box12112_2_gram416_run0 := by decide +kernel

private def box12112_2_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram416_run0.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182b3629362916281628062613251326032439192717280213086206320b12061203210b3875186b2767083b873b063618260829172b36293628062867376217280213032105198b387b2767083b873958270329271823172317621728371836582916281628062927182318673916281626132603292718231762121303210b387))).map Grid.toRows)
private def box12112_2_gram416_run32 : Option (Grid 12) := box12112_2_gram416_run32Rows.map Grid.ofRows
private theorem box12112_2_gram416_run32_eq : (box12112_2_gram416_run0.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182b3629362916281628062613251326032439192717280213086206320b12061203210b3875186b2767083b873b063618260829172b36293628062867376217280213032105198b387b2767083b873958270329271823172317621728371836582916281628062927182318673916281626132603292718231762121303210b387)) = box12112_2_gram416_run32 := by decide +kernel

private def box12112_2_gram416_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram416_run32.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182b3629362916281628062613251326032439192717280213086206320b12061203210b3875186b2767083b873b063618260829172b36293628062867376217280))).map Grid.toRows)
private def box12112_2_gram416_run64 : Option (Grid 12) := box12112_2_gram416_run64Rows.map Grid.ofRows
private theorem box12112_2_gram416_run64_eq : (box12112_2_gram416_run32.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182b3629362916281628062613251326032439192717280213086206320b12061203210b3875186b2767083b873b063618260829172b36293628062867376217280)) = box12112_2_gram416_run64 := by decide +kernel

private def box12112_2_gram416_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram416_run64.bind (run row12112Orientation.signs 15 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182))).map Grid.toRows)
private def box12112_2_gram416_run96 : Option (Grid 12) := box12112_2_gram416_run96Rows.map Grid.ofRows
private theorem box12112_2_gram416_run96_eq : (box12112_2_gram416_run64.bind (run row12112Orientation.signs 15 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182)) = box12112_2_gram416_run96 := by decide +kernel

private theorem box12112_2_gram416_run : box12112_2_gram410_right.bind (run row12112Orientation.signs 111 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182b3629362916281628062613251326032439192717280213086206320b12061203210b3875186b2767083b873b063618260829172b36293628062867376217280213032105198b387b2767083b873958270329271823172317621728371836582916281628062927182318673916281626132603292718231762121303210b3877283b8738673b3628231762121303210b3877283b87381626132823121303210b387b8738673b362816276326132213061203210728386732130321072302130) = box12112_2_gram416_run96 :=
  run_from_eq row12112Orientation.signs 32 79 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182b3629362916281628062613251326032439192717280213086206320b12061203210b3875186b2767083b873b063618260829172b36293628062867376217280213032105198b387b2767083b873958270329271823172317621728371836582916281628062927182318673916281626132603292718231762121303210b3877283b8738673b3628231762121303210b3877283b87381626132823121303210b387b8738673b362816276326132213061203210728386732130321072302130 box12112_2_gram416_run0_eq (run_from_eq row12112Orientation.signs 32 47 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182b3629362916281628062613251326032439192717280213086206320b12061203210b3875186b2767083b873b063618260829172b36293628062867376217280213032105198b387b2767083b873958270329271823172317621728371836582916281628062927182318673916281626132603292718231762121303210b387 box12112_2_gram416_run32_eq (run_from_eq row12112Orientation.signs 32 15 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182b3629362916281628062613251326032439192717280213086206320b12061203210b3875186b2767083b873b063618260829172b36293628062867376217280 box12112_2_gram416_run64_eq (box12112_2_gram416_run96_eq)))

private def box12112_2_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram416_run96 0 0 3 6 (131117488708705) false).map Grid.toRows)
private def box12112_2_gram416_left : Option (Grid 12) := box12112_2_gram416_leftRows.map Grid.ofRows
private theorem box12112_2_gram416_left_eq : splitChild? row12112Orientation.signs box12112_2_gram416_run96 0 0 3 6 (131117488708705) false = box12112_2_gram416_left := by decide +kernel

private def box12112_2_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram416_run96 0 0 3 6 (131117488708705) true).map Grid.toRows)
private def box12112_2_gram416_right : Option (Grid 12) := box12112_2_gram416_rightRows.map Grid.ofRows
private theorem box12112_2_gram416_right_eq : splitChild? row12112Orientation.signs box12112_2_gram416_run96 0 0 3 6 (131117488708705) true = box12112_2_gram416_right := by decide +kernel

private def box12112_2_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram416_left.bind (run row12112Orientation.signs 17 0xb1a4b172b432a132a34143214210a3b7a2b74296b263b372b362a2514031a7216480))).map Grid.toRows)
private def box12112_2_gram417_run0 : Option (Grid 12) := box12112_2_gram417_run0Rows.map Grid.ofRows
private theorem box12112_2_gram417_run0_eq : (box12112_2_gram416_left.bind (run row12112Orientation.signs 17 0xb1a4b172b432a132a34143214210a3b7a2b74296b263b372b362a2514031a7216480)) = box12112_2_gram417_run0 := by decide +kernel

private theorem box12112_2_gram417_run : box12112_2_gram416_left.bind (run row12112Orientation.signs 17 0xb1a4b172b432a132a34143214210a3b7a2b74296b263b372b362a2514031a7216480) = box12112_2_gram417_run0 :=
  box12112_2_gram417_run0_eq

def box12112_2_gram417 : Tree 12 := .close 17 0xb1a4b172b432a132a34143214210a3b7a2b74296b263b372b362a2514031a7216480
private theorem box12112_2_gram417_checked : box12112_2_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram416_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram417_run (by decide +kernel)

private def box12112_2_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram416_right.bind (run row12112Orientation.signs 3 0x32b6b273b362))).map Grid.toRows)
private def box12112_2_gram418_run0 : Option (Grid 12) := box12112_2_gram418_run0Rows.map Grid.ofRows
private theorem box12112_2_gram418_run0_eq : (box12112_2_gram416_right.bind (run row12112Orientation.signs 3 0x32b6b273b362)) = box12112_2_gram418_run0 := by decide +kernel

private theorem box12112_2_gram418_run : box12112_2_gram416_right.bind (run row12112Orientation.signs 3 0x32b6b273b362) = box12112_2_gram418_run0 :=
  box12112_2_gram418_run0_eq

def box12112_2_gram418 : Tree 12 := .close 3 0x32b6b273b362
private theorem box12112_2_gram418_checked : box12112_2_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram416_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram418_run (by decide +kernel)

def box12112_2_gram416 : Tree 12 := .split 111 0xb286b8735182b372b36284914391a251823172314031a1947183b2635182b3629362916281628062613251326032439192717280213086206320b12061203210b3875186b2767083b873b063618260829172b36293628062867376217280213032105198b387b2767083b873958270329271823172317621728371836582916281628062927182318673916281626132603292718231762121303210b3877283b8738673b3628231762121303210b3877283b87381626132823121303210b387b8738673b362816276326132213061203210728386732130321072302130 3 6 (131117488708705) box12112_2_gram417 box12112_2_gram418
private theorem box12112_2_gram416_checked : box12112_2_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram410_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram416_run box12112_2_gram416_left_eq box12112_2_gram416_right_eq box12112_2_gram417_checked box12112_2_gram418_checked

def box12112_2_gram410 : Tree 12 := .split 0 0x0 2 3 (81611448964875) box12112_2_gram411 box12112_2_gram416
private theorem box12112_2_gram410_checked : box12112_2_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram394_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram410_run box12112_2_gram410_left_eq box12112_2_gram410_right_eq box12112_2_gram411_checked box12112_2_gram416_checked

def box12112_2_gram394 : Tree 12 := .split 0 0x0 2 8 (-109511385614276) box12112_2_gram395 box12112_2_gram410
theorem box12112_2_gram394_checked : box12112_2_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram250_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram394_run box12112_2_gram394_left_eq box12112_2_gram394_right_eq box12112_2_gram395_checked box12112_2_gram410_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
