module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram471_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_25_gram472_run0 : Option (Grid 12) := box30328_25_gram472_run0Rows.map Grid.ofRows
private theorem box30328_25_gram472_run0_eq : (box30328_25_gram471_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075)) = box30328_25_gram472_run0 := by decide +kernel

private theorem box30328_25_gram472_run : box30328_25_gram471_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075) = box30328_25_gram472_run0 :=
  box30328_25_gram472_run0_eq

private def box30328_25_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram472_run0 0 0 0 5 (197249577080042) false).map Grid.toRows)
private def box30328_25_gram472_left : Option (Grid 12) := box30328_25_gram472_leftRows.map Grid.ofRows
private theorem box30328_25_gram472_left_eq : splitChild? row30328Orientation.signs box30328_25_gram472_run0 0 0 0 5 (197249577080042) false = box30328_25_gram472_left := by decide +kernel

private def box30328_25_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram472_run0 0 0 0 5 (197249577080042) true).map Grid.toRows)
private def box30328_25_gram472_right : Option (Grid 12) := box30328_25_gram472_rightRows.map Grid.ofRows
private theorem box30328_25_gram472_right_eq : splitChild? row30328Orientation.signs box30328_25_gram472_run0 0 0 0 5 (197249577080042) true = box30328_25_gram472_right := by decide +kernel

private def box30328_25_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram472_left.bind (run row30328Orientation.signs 4 0x6372327072502150))).map Grid.toRows)
private def box30328_25_gram473_run0 : Option (Grid 12) := box30328_25_gram473_run0Rows.map Grid.ofRows
private theorem box30328_25_gram473_run0_eq : (box30328_25_gram472_left.bind (run row30328Orientation.signs 4 0x6372327072502150)) = box30328_25_gram473_run0 := by decide +kernel

private theorem box30328_25_gram473_run : box30328_25_gram472_left.bind (run row30328Orientation.signs 4 0x6372327072502150) = box30328_25_gram473_run0 :=
  box30328_25_gram473_run0_eq

private def box30328_25_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram473_run0 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram473_left : Option (Grid 12) := box30328_25_gram473_leftRows.map Grid.ofRows
private theorem box30328_25_gram473_left_eq : splitChild? row30328Orientation.signs box30328_25_gram473_run0 0 0 0 7 (83839848594065) false = box30328_25_gram473_left := by decide +kernel

private def box30328_25_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram473_run0 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram473_right : Option (Grid 12) := box30328_25_gram473_rightRows.map Grid.ofRows
private theorem box30328_25_gram473_right_eq : splitChild? row30328Orientation.signs box30328_25_gram473_run0 0 0 0 7 (83839848594065) true = box30328_25_gram473_right := by decide +kernel

private def box30328_25_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram473_left.bind (run row30328Orientation.signs 17 0xb052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b2a0a0b5b052))).map Grid.toRows)
private def box30328_25_gram474_run0 : Option (Grid 12) := box30328_25_gram474_run0Rows.map Grid.ofRows
private theorem box30328_25_gram474_run0_eq : (box30328_25_gram473_left.bind (run row30328Orientation.signs 17 0xb052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b2a0a0b5b052)) = box30328_25_gram474_run0 := by decide +kernel

private theorem box30328_25_gram474_run : box30328_25_gram473_left.bind (run row30328Orientation.signs 17 0xb052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b2a0a0b5b052) = box30328_25_gram474_run0 :=
  box30328_25_gram474_run0_eq

private def box30328_25_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram474_run0 0 0 5 7 (-157321016203784) false).map Grid.toRows)
private def box30328_25_gram474_left : Option (Grid 12) := box30328_25_gram474_leftRows.map Grid.ofRows
private theorem box30328_25_gram474_left_eq : splitChild? row30328Orientation.signs box30328_25_gram474_run0 0 0 5 7 (-157321016203784) false = box30328_25_gram474_left := by decide +kernel

private def box30328_25_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram474_run0 0 0 5 7 (-157321016203784) true).map Grid.toRows)
private def box30328_25_gram474_right : Option (Grid 12) := box30328_25_gram474_rightRows.map Grid.ofRows
private theorem box30328_25_gram474_right_eq : splitChild? row30328Orientation.signs box30328_25_gram474_run0 0 0 5 7 (-157321016203784) true = box30328_25_gram474_right := by decide +kernel

private def box30328_25_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram474_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram475_run0 : Option (Grid 12) := box30328_25_gram475_run0Rows.map Grid.ofRows
private theorem box30328_25_gram475_run0_eq : (box30328_25_gram474_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram475_run0 := by decide +kernel

private theorem box30328_25_gram475_run : box30328_25_gram474_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram475_run0 :=
  box30328_25_gram475_run0_eq

def box30328_25_gram475 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram475_checked : box30328_25_gram475.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram474_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram475_run (by decide +kernel)

private def box30328_25_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram474_right.bind (run row30328Orientation.signs 32 0x6083867380636072805282a072a063708760763063b8a8b782b6a2b5b3a586738073a8538753a0726072a051a1b072a06370b310531063b8b1a58673a0726072b052b071a051a1b071b0b2a072a03170b31063b8a2b5b1a586733172a072b052b071a051a1b071b0b2a072a063703270b310a2b5a0b5b1a5b0a531726072b0527251a051a1b0b2a0327071207210a2b572b5a0b5b3a5b1a571a5b0a5ba7587535370))).map Grid.toRows)
private def box30328_25_gram476_run0 : Option (Grid 12) := box30328_25_gram476_run0Rows.map Grid.ofRows
private theorem box30328_25_gram476_run0_eq : (box30328_25_gram474_right.bind (run row30328Orientation.signs 32 0x6083867380636072805282a072a063708760763063b8a8b782b6a2b5b3a586738073a8538753a0726072a051a1b072a06370b310531063b8b1a58673a0726072b052b071a051a1b071b0b2a072a03170b31063b8a2b5b1a586733172a072b052b071a051a1b071b0b2a072a063703270b310a2b5a0b5b1a5b0a531726072b0527251a051a1b0b2a0327071207210a2b572b5a0b5b3a5b1a571a5b0a5ba7587535370)) = box30328_25_gram476_run0 := by decide +kernel

private def box30328_25_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram476_run0.bind (run row30328Orientation.signs 32 0x6083867380636072805282a072a063708760763063b8a8b782b6a2b5b3a586738073a8538753a0726072a051a1b072a06370b310531063b8b1a58673a0726072b052b071a051a1b071b0b2a072a03170b31063b8a2b5b1a586733172a072b052b071))).map Grid.toRows)
private def box30328_25_gram476_run32 : Option (Grid 12) := box30328_25_gram476_run32Rows.map Grid.ofRows
private theorem box30328_25_gram476_run32_eq : (box30328_25_gram476_run0.bind (run row30328Orientation.signs 32 0x6083867380636072805282a072a063708760763063b8a8b782b6a2b5b3a586738073a8538753a0726072a051a1b072a06370b310531063b8b1a58673a0726072b052b071a051a1b071b0b2a072a03170b31063b8a2b5b1a586733172a072b052b071)) = box30328_25_gram476_run32 := by decide +kernel

private def box30328_25_gram476_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram476_run32.bind (run row30328Orientation.signs 17 0x6083867380636072805282a072a063708760763063b8a8b782b6a2b5b3a586738073))).map Grid.toRows)
private def box30328_25_gram476_run64 : Option (Grid 12) := box30328_25_gram476_run64Rows.map Grid.ofRows
private theorem box30328_25_gram476_run64_eq : (box30328_25_gram476_run32.bind (run row30328Orientation.signs 17 0x6083867380636072805282a072a063708760763063b8a8b782b6a2b5b3a586738073)) = box30328_25_gram476_run64 := by decide +kernel

private theorem box30328_25_gram476_run : box30328_25_gram474_right.bind (run row30328Orientation.signs 81 0x6083867380636072805282a072a063708760763063b8a8b782b6a2b5b3a586738073a8538753a0726072a051a1b072a06370b310531063b8b1a58673a0726072b052b071a051a1b071b0b2a072a03170b31063b8a2b5b1a586733172a072b052b071a051a1b071b0b2a072a063703270b310a2b5a0b5b1a5b0a531726072b0527251a051a1b0b2a0327071207210a2b572b5a0b5b3a5b1a571a5b0a5ba7587535370) = box30328_25_gram476_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x6083867380636072805282a072a063708760763063b8a8b782b6a2b5b3a586738073a8538753a0726072a051a1b072a06370b310531063b8b1a58673a0726072b052b071a051a1b071b0b2a072a03170b31063b8a2b5b1a586733172a072b052b071a051a1b071b0b2a072a063703270b310a2b5a0b5b1a5b0a531726072b0527251a051a1b0b2a0327071207210a2b572b5a0b5b3a5b1a571a5b0a5ba7587535370 box30328_25_gram476_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x6083867380636072805282a072a063708760763063b8a8b782b6a2b5b3a586738073a8538753a0726072a051a1b072a06370b310531063b8b1a58673a0726072b052b071a051a1b071b0b2a072a03170b31063b8a2b5b1a586733172a072b052b071 box30328_25_gram476_run32_eq (box30328_25_gram476_run64_eq))

def box30328_25_gram476 : Tree 12 := .close 81 0x6083867380636072805282a072a063708760763063b8a8b782b6a2b5b3a586738073a8538753a0726072a051a1b072a06370b310531063b8b1a58673a0726072b052b071a051a1b071b0b2a072a03170b31063b8a2b5b1a586733172a072b052b071a051a1b071b0b2a072a063703270b310a2b5a0b5b1a5b0a531726072b0527251a051a1b0b2a0327071207210a2b572b5a0b5b3a5b1a571a5b0a5ba7587535370
private theorem box30328_25_gram476_checked : box30328_25_gram476.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram474_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram476_run (by decide +kernel)

def box30328_25_gram474 : Tree 12 := .split 17 0xb052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b2a0a0b5b052 5 7 (-157321016203784) box30328_25_gram475 box30328_25_gram476
private theorem box30328_25_gram474_checked : box30328_25_gram474.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram473_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram474_run box30328_25_gram474_left_eq box30328_25_gram474_right_eq box30328_25_gram475_checked box30328_25_gram476_checked

private def box30328_25_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram473_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram477_run0 : Option (Grid 12) := box30328_25_gram477_run0Rows.map Grid.ofRows
private theorem box30328_25_gram477_run0_eq : (box30328_25_gram473_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram477_run0 := by decide +kernel

private theorem box30328_25_gram477_run : box30328_25_gram473_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram477_run0 :=
  box30328_25_gram477_run0_eq

def box30328_25_gram477 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram477_checked : box30328_25_gram477.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram473_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram477_run (by decide +kernel)

def box30328_25_gram473 : Tree 12 := .split 4 0x6372327072502150 0 7 (83839848594065) box30328_25_gram474 box30328_25_gram477
private theorem box30328_25_gram473_checked : box30328_25_gram473.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram472_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram473_run box30328_25_gram473_left_eq box30328_25_gram473_right_eq box30328_25_gram474_checked box30328_25_gram477_checked

private def box30328_25_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram472_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram478_run0 : Option (Grid 12) := box30328_25_gram478_run0Rows.map Grid.ofRows
private theorem box30328_25_gram478_run0_eq : (box30328_25_gram472_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram478_run0 := by decide +kernel

private theorem box30328_25_gram478_run : box30328_25_gram472_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram478_run0 :=
  box30328_25_gram478_run0_eq

def box30328_25_gram478 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram478_checked : box30328_25_gram478.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram472_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram478_run (by decide +kernel)

def box30328_25_gram472 : Tree 12 := .split 6 0x72b5b2a0a0b5b0a5ba75b075 0 5 (197249577080042) box30328_25_gram473 box30328_25_gram478
theorem box30328_25_gram472_checked : box30328_25_gram472.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram471_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram472_run box30328_25_gram472_left_eq box30328_25_gram472_right_eq box30328_25_gram473_checked box30328_25_gram478_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
