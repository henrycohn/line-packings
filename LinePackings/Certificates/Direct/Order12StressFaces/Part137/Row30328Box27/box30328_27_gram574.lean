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
private def box30328_27_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram573_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_27_gram574_run0 : Option (Grid 12) := box30328_27_gram574_run0Rows.map Grid.ofRows
private theorem box30328_27_gram574_run0_eq : (box30328_27_gram573_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_27_gram574_run0 := by decide +kernel

private theorem box30328_27_gram574_run : box30328_27_gram573_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_27_gram574_run0 :=
  box30328_27_gram574_run0_eq

private def box30328_27_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram574_run0 0 0 0 7 (73412560012546) false).map Grid.toRows)
private def box30328_27_gram574_left : Option (Grid 12) := box30328_27_gram574_leftRows.map Grid.ofRows
private theorem box30328_27_gram574_left_eq : splitChild? row30328Orientation.signs box30328_27_gram574_run0 0 0 0 7 (73412560012546) false = box30328_27_gram574_left := by decide +kernel

private def box30328_27_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram574_run0 0 0 0 7 (73412560012546) true).map Grid.toRows)
private def box30328_27_gram574_right : Option (Grid 12) := box30328_27_gram574_rightRows.map Grid.ofRows
private theorem box30328_27_gram574_right_eq : splitChild? row30328Orientation.signs box30328_27_gram574_run0 0 0 0 7 (73412560012546) true = box30328_27_gram574_right := by decide +kernel

private def box30328_27_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram574_left.bind (run row30328Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box30328_27_gram575_run0 : Option (Grid 12) := box30328_27_gram575_run0Rows.map Grid.ofRows
private theorem box30328_27_gram575_run0_eq : (box30328_27_gram574_left.bind (run row30328Orientation.signs 3 0x607560526570)) = box30328_27_gram575_run0 := by decide +kernel

private theorem box30328_27_gram575_run : box30328_27_gram574_left.bind (run row30328Orientation.signs 3 0x607560526570) = box30328_27_gram575_run0 :=
  box30328_27_gram575_run0_eq

def box30328_27_gram575 : Tree 12 := .close 3 0x607560526570
private theorem box30328_27_gram575_checked : box30328_27_gram575.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram574_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram575_run (by decide +kernel)

private def box30328_27_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram574_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_27_gram576_run0 : Option (Grid 12) := box30328_27_gram576_run0Rows.map Grid.ofRows
private theorem box30328_27_gram576_run0_eq : (box30328_27_gram574_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_27_gram576_run0 := by decide +kernel

private theorem box30328_27_gram576_run : box30328_27_gram574_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_27_gram576_run0 :=
  box30328_27_gram576_run0_eq

private def box30328_27_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram576_run0 0 0 5 7 (-90521301504966) false).map Grid.toRows)
private def box30328_27_gram576_left : Option (Grid 12) := box30328_27_gram576_leftRows.map Grid.ofRows
private theorem box30328_27_gram576_left_eq : splitChild? row30328Orientation.signs box30328_27_gram576_run0 0 0 5 7 (-90521301504966) false = box30328_27_gram576_left := by decide +kernel

private def box30328_27_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram576_run0 0 0 5 7 (-90521301504966) true).map Grid.toRows)
private def box30328_27_gram576_right : Option (Grid 12) := box30328_27_gram576_rightRows.map Grid.ofRows
private theorem box30328_27_gram576_right_eq : splitChild? row30328Orientation.signs box30328_27_gram576_run0 0 0 5 7 (-90521301504966) true = box30328_27_gram576_right := by decide +kernel

private def box30328_27_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram576_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a6876565b7a6b5ba75))).map Grid.toRows)
private def box30328_27_gram577_run0 : Option (Grid 12) := box30328_27_gram577_run0Rows.map Grid.ofRows
private theorem box30328_27_gram577_run0_eq : (box30328_27_gram576_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a6876565b7a6b5ba75)) = box30328_27_gram577_run0 := by decide +kernel

private theorem box30328_27_gram577_run : box30328_27_gram576_left.bind (run row30328Orientation.signs 8 0xa07272b5b2a672a6876565b7a6b5ba75) = box30328_27_gram577_run0 :=
  box30328_27_gram577_run0_eq

private def box30328_27_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram577_run0 0 0 0 5 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram577_left : Option (Grid 12) := box30328_27_gram577_leftRows.map Grid.ofRows
private theorem box30328_27_gram577_left_eq : splitChild? row30328Orientation.signs box30328_27_gram577_run0 0 0 0 5 (141186272924059) false = box30328_27_gram577_left := by decide +kernel

private def box30328_27_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram577_run0 0 0 0 5 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram577_right : Option (Grid 12) := box30328_27_gram577_rightRows.map Grid.ofRows
private theorem box30328_27_gram577_right_eq : splitChild? row30328Orientation.signs box30328_27_gram577_run0 0 0 0 5 (141186272924059) true = box30328_27_gram577_right := by decide +kernel

private def box30328_27_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram577_left.bind (run row30328Orientation.signs 12 0xb0a7a0b5b0a5ba50a0b7b0a7b0a5a051a120a0b7b0522150))).map Grid.toRows)
private def box30328_27_gram578_run0 : Option (Grid 12) := box30328_27_gram578_run0Rows.map Grid.ofRows
private theorem box30328_27_gram578_run0_eq : (box30328_27_gram577_left.bind (run row30328Orientation.signs 12 0xb0a7a0b5b0a5ba50a0b7b0a7b0a5a051a120a0b7b0522150)) = box30328_27_gram578_run0 := by decide +kernel

private theorem box30328_27_gram578_run : box30328_27_gram577_left.bind (run row30328Orientation.signs 12 0xb0a7a0b5b0a5ba50a0b7b0a7b0a5a051a120a0b7b0522150) = box30328_27_gram578_run0 :=
  box30328_27_gram578_run0_eq

def box30328_27_gram578 : Tree 12 := .close 12 0xb0a7a0b5b0a5ba50a0b7b0a7b0a5a051a120a0b7b0522150
private theorem box30328_27_gram578_checked : box30328_27_gram578.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram577_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram578_run (by decide +kernel)

private def box30328_27_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram577_right.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_27_gram579_run0 : Option (Grid 12) := box30328_27_gram579_run0Rows.map Grid.ofRows
private theorem box30328_27_gram579_run0_eq : (box30328_27_gram577_right.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_27_gram579_run0 := by decide +kernel

private theorem box30328_27_gram579_run : box30328_27_gram577_right.bind (run row30328Orientation.signs 2 0x60522150) = box30328_27_gram579_run0 :=
  box30328_27_gram579_run0_eq

private def box30328_27_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram579_run0 0 0 0 7 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram579_left : Option (Grid 12) := box30328_27_gram579_leftRows.map Grid.ofRows
private theorem box30328_27_gram579_left_eq : splitChild? row30328Orientation.signs box30328_27_gram579_run0 0 0 0 7 (96003797649717) false = box30328_27_gram579_left := by decide +kernel

private def box30328_27_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram579_run0 0 0 0 7 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram579_right : Option (Grid 12) := box30328_27_gram579_rightRows.map Grid.ofRows
private theorem box30328_27_gram579_right_eq : splitChild? row30328Orientation.signs box30328_27_gram579_run0 0 0 0 7 (96003797649717) true = box30328_27_gram579_right := by decide +kernel

private def box30328_27_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram579_left.bind (run row30328Orientation.signs 11 0x5170715075207120721072b571a5b265a16561526570))).map Grid.toRows)
private def box30328_27_gram580_run0 : Option (Grid 12) := box30328_27_gram580_run0Rows.map Grid.ofRows
private theorem box30328_27_gram580_run0_eq : (box30328_27_gram579_left.bind (run row30328Orientation.signs 11 0x5170715075207120721072b571a5b265a16561526570)) = box30328_27_gram580_run0 := by decide +kernel

private theorem box30328_27_gram580_run : box30328_27_gram579_left.bind (run row30328Orientation.signs 11 0x5170715075207120721072b571a5b265a16561526570) = box30328_27_gram580_run0 :=
  box30328_27_gram580_run0_eq

def box30328_27_gram580 : Tree 12 := .close 11 0x5170715075207120721072b571a5b265a16561526570
private theorem box30328_27_gram580_checked : box30328_27_gram580.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram579_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram580_run (by decide +kernel)

private def box30328_27_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram579_right.bind (run row30328Orientation.signs 7 0xb2a6a6b0a0b7b052b0a7a0738073))).map Grid.toRows)
private def box30328_27_gram581_run0 : Option (Grid 12) := box30328_27_gram581_run0Rows.map Grid.ofRows
private theorem box30328_27_gram581_run0_eq : (box30328_27_gram579_right.bind (run row30328Orientation.signs 7 0xb2a6a6b0a0b7b052b0a7a0738073)) = box30328_27_gram581_run0 := by decide +kernel

private theorem box30328_27_gram581_run : box30328_27_gram579_right.bind (run row30328Orientation.signs 7 0xb2a6a6b0a0b7b052b0a7a0738073) = box30328_27_gram581_run0 :=
  box30328_27_gram581_run0_eq

private def box30328_27_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram581_run0 0 0 5 7 (-109254211752407) false).map Grid.toRows)
private def box30328_27_gram581_left : Option (Grid 12) := box30328_27_gram581_leftRows.map Grid.ofRows
private theorem box30328_27_gram581_left_eq : splitChild? row30328Orientation.signs box30328_27_gram581_run0 0 0 5 7 (-109254211752407) false = box30328_27_gram581_left := by decide +kernel

private def box30328_27_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram581_run0 0 0 5 7 (-109254211752407) true).map Grid.toRows)
private def box30328_27_gram581_right : Option (Grid 12) := box30328_27_gram581_rightRows.map Grid.ofRows
private theorem box30328_27_gram581_right_eq : splitChild? row30328Orientation.signs box30328_27_gram581_run0 0 0 5 7 (-109254211752407) true = box30328_27_gram581_right := by decide +kernel

private def box30328_27_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram581_left.bind (run row30328Orientation.signs 32 0x76535382857253628732653272a032a063b8a3b753a76587b38782b672858675827587656572a372a05172a032a0a37087305320a120a0b782b6a2b572b5867580736372b0528052a05182a03270a120a8b765b7a0b7b3a782b6b2a6a8b5a2b572b5ba7586758765b052))).map Grid.toRows)
private def box30328_27_gram582_run0 : Option (Grid 12) := box30328_27_gram582_run0Rows.map Grid.ofRows
private theorem box30328_27_gram582_run0_eq : (box30328_27_gram581_left.bind (run row30328Orientation.signs 32 0x76535382857253628732653272a032a063b8a3b753a76587b38782b672858675827587656572a372a05172a032a0a37087305320a120a0b782b6a2b572b5867580736372b0528052a05182a03270a120a8b765b7a0b7b3a782b6b2a6a8b5a2b572b5ba7586758765b052)) = box30328_27_gram582_run0 := by decide +kernel

private def box30328_27_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram582_run0.bind (run row30328Orientation.signs 21 0x76535382857253628732653272a032a063b8a3b753a76587b38782b672858675827587656572a372a051))).map Grid.toRows)
private def box30328_27_gram582_run32 : Option (Grid 12) := box30328_27_gram582_run32Rows.map Grid.ofRows
private theorem box30328_27_gram582_run32_eq : (box30328_27_gram582_run0.bind (run row30328Orientation.signs 21 0x76535382857253628732653272a032a063b8a3b753a76587b38782b672858675827587656572a372a051)) = box30328_27_gram582_run32 := by decide +kernel

private theorem box30328_27_gram582_run : box30328_27_gram581_left.bind (run row30328Orientation.signs 53 0x76535382857253628732653272a032a063b8a3b753a76587b38782b672858675827587656572a372a05172a032a0a37087305320a120a0b782b6a2b572b5867580736372b0528052a05182a03270a120a8b765b7a0b7b3a782b6b2a6a8b5a2b572b5ba7586758765b052) = box30328_27_gram582_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x76535382857253628732653272a032a063b8a3b753a76587b38782b672858675827587656572a372a05172a032a0a37087305320a120a0b782b6a2b572b5867580736372b0528052a05182a03270a120a8b765b7a0b7b3a782b6b2a6a8b5a2b572b5ba7586758765b052 box30328_27_gram582_run0_eq (box30328_27_gram582_run32_eq)

def box30328_27_gram582 : Tree 12 := .close 53 0x76535382857253628732653272a032a063b8a3b753a76587b38782b672858675827587656572a372a05172a032a0a37087305320a120a0b782b6a2b572b5867580736372b0528052a05182a03270a120a8b765b7a0b7b3a782b6b2a6a8b5a2b572b5ba7586758765b052
private theorem box30328_27_gram582_checked : box30328_27_gram582.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram581_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram582_run (by decide +kernel)

private def box30328_27_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram581_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570))).map Grid.toRows)
private def box30328_27_gram583_run0 : Option (Grid 12) := box30328_27_gram583_run0Rows.map Grid.ofRows
private theorem box30328_27_gram583_run0_eq : (box30328_27_gram581_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570)) = box30328_27_gram583_run0 := by decide +kernel

private theorem box30328_27_gram583_run : box30328_27_gram581_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570) = box30328_27_gram583_run0 :=
  box30328_27_gram583_run0_eq

def box30328_27_gram583 : Tree 12 := .close 3 0xb5a6ba756570
private theorem box30328_27_gram583_checked : box30328_27_gram583.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram581_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram583_run (by decide +kernel)

def box30328_27_gram581 : Tree 12 := .split 7 0xb2a6a6b0a0b7b052b0a7a0738073 5 7 (-109254211752407) box30328_27_gram582 box30328_27_gram583
private theorem box30328_27_gram581_checked : box30328_27_gram581.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram579_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram581_run box30328_27_gram581_left_eq box30328_27_gram581_right_eq box30328_27_gram582_checked box30328_27_gram583_checked

def box30328_27_gram579 : Tree 12 := .split 2 0x60522150 0 7 (96003797649717) box30328_27_gram580 box30328_27_gram581
private theorem box30328_27_gram579_checked : box30328_27_gram579.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram577_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram579_run box30328_27_gram579_left_eq box30328_27_gram579_right_eq box30328_27_gram580_checked box30328_27_gram581_checked

def box30328_27_gram577 : Tree 12 := .split 8 0xa07272b5b2a672a6876565b7a6b5ba75 0 5 (141186272924059) box30328_27_gram578 box30328_27_gram579
private theorem box30328_27_gram577_checked : box30328_27_gram577.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram576_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram577_run box30328_27_gram577_left_eq box30328_27_gram577_right_eq box30328_27_gram578_checked box30328_27_gram579_checked

private def box30328_27_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram576_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_27_gram584_run0 : Option (Grid 12) := box30328_27_gram584_run0Rows.map Grid.ofRows
private theorem box30328_27_gram584_run0_eq : (box30328_27_gram576_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_27_gram584_run0 := by decide +kernel

private theorem box30328_27_gram584_run : box30328_27_gram576_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_27_gram584_run0 :=
  box30328_27_gram584_run0_eq

def box30328_27_gram584 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_27_gram584_checked : box30328_27_gram584.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram576_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram584_run (by decide +kernel)

def box30328_27_gram576 : Tree 12 := .split 1 0xa073 5 7 (-90521301504966) box30328_27_gram577 box30328_27_gram584
private theorem box30328_27_gram576_checked : box30328_27_gram576.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram574_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram576_run box30328_27_gram576_left_eq box30328_27_gram576_right_eq box30328_27_gram577_checked box30328_27_gram584_checked

def box30328_27_gram574 : Tree 12 := .split 1 0x6052 0 7 (73412560012546) box30328_27_gram575 box30328_27_gram576
theorem box30328_27_gram574_checked : box30328_27_gram574.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram573_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram574_run box30328_27_gram574_left_eq box30328_27_gram574_right_eq box30328_27_gram575_checked box30328_27_gram576_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
