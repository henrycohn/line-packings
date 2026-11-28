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
private theorem box30328_27_gram683_run : box30328_27_gram627_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram627_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram627_right

private def box30328_27_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram627_right 0 0 0 7 (161495593522037) false).map Grid.toRows)
private def box30328_27_gram683_left : Option (Grid 12) := box30328_27_gram683_leftRows.map Grid.ofRows
private theorem box30328_27_gram683_left_eq : splitChild? row30328Orientation.signs box30328_27_gram627_right 0 0 0 7 (161495593522037) false = box30328_27_gram683_left := by decide +kernel

private def box30328_27_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram627_right 0 0 0 7 (161495593522037) true).map Grid.toRows)
private def box30328_27_gram683_right : Option (Grid 12) := box30328_27_gram683_rightRows.map Grid.ofRows
private theorem box30328_27_gram683_right_eq : splitChild? row30328Orientation.signs box30328_27_gram627_right 0 0 0 7 (161495593522037) true = box30328_27_gram683_right := by decide +kernel

private theorem box30328_27_gram684_run : box30328_27_gram683_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram683_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram683_left

private def box30328_27_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram683_left 0 0 5 7 (-167922237663685) false).map Grid.toRows)
private def box30328_27_gram684_left : Option (Grid 12) := box30328_27_gram684_leftRows.map Grid.ofRows
private theorem box30328_27_gram684_left_eq : splitChild? row30328Orientation.signs box30328_27_gram683_left 0 0 5 7 (-167922237663685) false = box30328_27_gram684_left := by decide +kernel

private def box30328_27_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram683_left 0 0 5 7 (-167922237663685) true).map Grid.toRows)
private def box30328_27_gram684_right : Option (Grid 12) := box30328_27_gram684_rightRows.map Grid.ofRows
private theorem box30328_27_gram684_right_eq : splitChild? row30328Orientation.signs box30328_27_gram683_left 0 0 5 7 (-167922237663685) true = box30328_27_gram684_right := by decide +kernel

private def box30328_27_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram684_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram685_run0 : Option (Grid 12) := box30328_27_gram685_run0Rows.map Grid.ofRows
private theorem box30328_27_gram685_run0_eq : (box30328_27_gram684_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram685_run0 := by decide +kernel

private theorem box30328_27_gram685_run : box30328_27_gram684_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram685_run0 :=
  box30328_27_gram685_run0_eq

def box30328_27_gram685 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram685_checked : box30328_27_gram685.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram684_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram685_run (by decide +kernel)

private def box30328_27_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram684_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_27_gram686_run0 : Option (Grid 12) := box30328_27_gram686_run0Rows.map Grid.ofRows
private theorem box30328_27_gram686_run0_eq : (box30328_27_gram684_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_27_gram686_run0 := by decide +kernel

private theorem box30328_27_gram686_run : box30328_27_gram684_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_27_gram686_run0 :=
  box30328_27_gram686_run0_eq

private def box30328_27_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram686_run0 0 0 0 5 (186368748198401) false).map Grid.toRows)
private def box30328_27_gram686_left : Option (Grid 12) := box30328_27_gram686_leftRows.map Grid.ofRows
private theorem box30328_27_gram686_left_eq : splitChild? row30328Orientation.signs box30328_27_gram686_run0 0 0 0 5 (186368748198401) false = box30328_27_gram686_left := by decide +kernel

private def box30328_27_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram686_run0 0 0 0 5 (186368748198401) true).map Grid.toRows)
private def box30328_27_gram686_right : Option (Grid 12) := box30328_27_gram686_rightRows.map Grid.ofRows
private theorem box30328_27_gram686_right_eq : splitChild? row30328Orientation.signs box30328_27_gram686_run0 0 0 0 5 (186368748198401) true = box30328_27_gram686_right := by decide +kernel

private theorem box30328_27_gram687_run : box30328_27_gram686_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram686_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram686_left

private def box30328_27_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram686_left 0 0 0 7 (140045314404462) false).map Grid.toRows)
private def box30328_27_gram687_left : Option (Grid 12) := box30328_27_gram687_leftRows.map Grid.ofRows
private theorem box30328_27_gram687_left_eq : splitChild? row30328Orientation.signs box30328_27_gram686_left 0 0 0 7 (140045314404462) false = box30328_27_gram687_left := by decide +kernel

private def box30328_27_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram686_left 0 0 0 7 (140045314404462) true).map Grid.toRows)
private def box30328_27_gram687_right : Option (Grid 12) := box30328_27_gram687_rightRows.map Grid.ofRows
private theorem box30328_27_gram687_right_eq : splitChild? row30328Orientation.signs box30328_27_gram686_left 0 0 0 7 (140045314404462) true = box30328_27_gram687_right := by decide +kernel

private def box30328_27_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram687_left.bind (run row30328Orientation.signs 8 0xa372657272a0a0b5b0a58073b0a73270))).map Grid.toRows)
private def box30328_27_gram688_run0 : Option (Grid 12) := box30328_27_gram688_run0Rows.map Grid.ofRows
private theorem box30328_27_gram688_run0_eq : (box30328_27_gram687_left.bind (run row30328Orientation.signs 8 0xa372657272a0a0b5b0a58073b0a73270)) = box30328_27_gram688_run0 := by decide +kernel

private theorem box30328_27_gram688_run : box30328_27_gram687_left.bind (run row30328Orientation.signs 8 0xa372657272a0a0b5b0a58073b0a73270) = box30328_27_gram688_run0 :=
  box30328_27_gram688_run0_eq

private def box30328_27_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram688_run0 0 0 5 7 (-147954679831766) false).map Grid.toRows)
private def box30328_27_gram688_left : Option (Grid 12) := box30328_27_gram688_leftRows.map Grid.ofRows
private theorem box30328_27_gram688_left_eq : splitChild? row30328Orientation.signs box30328_27_gram688_run0 0 0 5 7 (-147954679831766) false = box30328_27_gram688_left := by decide +kernel

private def box30328_27_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram688_run0 0 0 5 7 (-147954679831766) true).map Grid.toRows)
private def box30328_27_gram688_right : Option (Grid 12) := box30328_27_gram688_rightRows.map Grid.ofRows
private theorem box30328_27_gram688_right_eq : splitChild? row30328Orientation.signs box30328_27_gram688_run0 0 0 5 7 (-147954679831766) true = box30328_27_gram688_right := by decide +kernel

private def box30328_27_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram688_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram689_run0 : Option (Grid 12) := box30328_27_gram689_run0Rows.map Grid.ofRows
private theorem box30328_27_gram689_run0_eq : (box30328_27_gram688_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram689_run0 := by decide +kernel

private theorem box30328_27_gram689_run : box30328_27_gram688_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram689_run0 :=
  box30328_27_gram689_run0_eq

def box30328_27_gram689 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram689_checked : box30328_27_gram689.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram688_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram689_run (by decide +kernel)

private def box30328_27_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram688_right.bind (run row30328Orientation.signs 32 0x8076768586757083807360738052605287b082508730652063b882b6607363728052605286a0b3a082a063b8a8b782b6a2b5a0b5b0a58073b3a26572a372a8b087b086a0b2a072a032a0a8b7b0a7a2b5a0b5b0a58073a672a372b0526052a8b087b0b2a072a032a065a7b3a7b0a7a0b5b0a5ba75b075a37232a0))).map Grid.toRows)
private def box30328_27_gram690_run0 : Option (Grid 12) := box30328_27_gram690_run0Rows.map Grid.ofRows
private theorem box30328_27_gram690_run0_eq : (box30328_27_gram688_right.bind (run row30328Orientation.signs 32 0x8076768586757083807360738052605287b082508730652063b882b6607363728052605286a0b3a082a063b8a8b782b6a2b5a0b5b0a58073b3a26572a372a8b087b086a0b2a072a032a0a8b7b0a7a2b5a0b5b0a58073a672a372b0526052a8b087b0b2a072a032a065a7b3a7b0a7a0b5b0a5ba75b075a37232a0)) = box30328_27_gram690_run0 := by decide +kernel

private def box30328_27_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram690_run0.bind (run row30328Orientation.signs 29 0x8076768586757083807360738052605287b082508730652063b882b6607363728052605286a0b3a082a063b8a8b782b6a2b5a0b5b0a58073b3a2))).map Grid.toRows)
private def box30328_27_gram690_run32 : Option (Grid 12) := box30328_27_gram690_run32Rows.map Grid.ofRows
private theorem box30328_27_gram690_run32_eq : (box30328_27_gram690_run0.bind (run row30328Orientation.signs 29 0x8076768586757083807360738052605287b082508730652063b882b6607363728052605286a0b3a082a063b8a8b782b6a2b5a0b5b0a58073b3a2)) = box30328_27_gram690_run32 := by decide +kernel

private theorem box30328_27_gram690_run : box30328_27_gram688_right.bind (run row30328Orientation.signs 61 0x8076768586757083807360738052605287b082508730652063b882b6607363728052605286a0b3a082a063b8a8b782b6a2b5a0b5b0a58073b3a26572a372a8b087b086a0b2a072a032a0a8b7b0a7a2b5a0b5b0a58073a672a372b0526052a8b087b0b2a072a032a065a7b3a7b0a7a0b5b0a5ba75b075a37232a0) = box30328_27_gram690_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x8076768586757083807360738052605287b082508730652063b882b6607363728052605286a0b3a082a063b8a8b782b6a2b5a0b5b0a58073b3a26572a372a8b087b086a0b2a072a032a0a8b7b0a7a2b5a0b5b0a58073a672a372b0526052a8b087b0b2a072a032a065a7b3a7b0a7a0b5b0a5ba75b075a37232a0 box30328_27_gram690_run0_eq (box30328_27_gram690_run32_eq)

def box30328_27_gram690 : Tree 12 := .close 61 0x8076768586757083807360738052605287b082508730652063b882b6607363728052605286a0b3a082a063b8a8b782b6a2b5a0b5b0a58073b3a26572a372a8b087b086a0b2a072a032a0a8b7b0a7a2b5a0b5b0a58073a672a372b0526052a8b087b0b2a072a032a065a7b3a7b0a7a0b5b0a5ba75b075a37232a0
private theorem box30328_27_gram690_checked : box30328_27_gram690.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram688_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram690_run (by decide +kernel)

def box30328_27_gram688 : Tree 12 := .split 8 0xa372657272a0a0b5b0a58073b0a73270 5 7 (-147954679831766) box30328_27_gram689 box30328_27_gram690
private theorem box30328_27_gram688_checked : box30328_27_gram688.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram687_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram688_run box30328_27_gram688_left_eq box30328_27_gram688_right_eq box30328_27_gram689_checked box30328_27_gram690_checked

private def box30328_27_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram687_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram691_run0 : Option (Grid 12) := box30328_27_gram691_run0Rows.map Grid.ofRows
private theorem box30328_27_gram691_run0_eq : (box30328_27_gram687_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram691_run0 := by decide +kernel

private theorem box30328_27_gram691_run : box30328_27_gram687_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram691_run0 :=
  box30328_27_gram691_run0_eq

def box30328_27_gram691 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram691_checked : box30328_27_gram691.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram687_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram691_run (by decide +kernel)

def box30328_27_gram687 : Tree 12 := .split 0 0x0 0 7 (140045314404462) box30328_27_gram688 box30328_27_gram691
private theorem box30328_27_gram687_checked : box30328_27_gram687.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram686_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram687_run box30328_27_gram687_left_eq box30328_27_gram687_right_eq box30328_27_gram688_checked box30328_27_gram691_checked

private def box30328_27_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram686_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram692_run0 : Option (Grid 12) := box30328_27_gram692_run0Rows.map Grid.ofRows
private theorem box30328_27_gram692_run0_eq : (box30328_27_gram686_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram692_run0 := by decide +kernel

private theorem box30328_27_gram692_run : box30328_27_gram686_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram692_run0 :=
  box30328_27_gram692_run0_eq

def box30328_27_gram692 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram692_checked : box30328_27_gram692.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram686_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram692_run (by decide +kernel)

def box30328_27_gram686 : Tree 12 := .split 1 0xba75 0 5 (186368748198401) box30328_27_gram687 box30328_27_gram692
private theorem box30328_27_gram686_checked : box30328_27_gram686.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram684_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram686_run box30328_27_gram686_left_eq box30328_27_gram686_right_eq box30328_27_gram687_checked box30328_27_gram692_checked

def box30328_27_gram684 : Tree 12 := .split 0 0x0 5 7 (-167922237663685) box30328_27_gram685 box30328_27_gram686
private theorem box30328_27_gram684_checked : box30328_27_gram684.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram683_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram684_run box30328_27_gram684_left_eq box30328_27_gram684_right_eq box30328_27_gram685_checked box30328_27_gram686_checked

private def box30328_27_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram683_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram693_run0 : Option (Grid 12) := box30328_27_gram693_run0Rows.map Grid.ofRows
private theorem box30328_27_gram693_run0_eq : (box30328_27_gram683_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram693_run0 := by decide +kernel

private theorem box30328_27_gram693_run : box30328_27_gram683_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram693_run0 :=
  box30328_27_gram693_run0_eq

def box30328_27_gram693 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram693_checked : box30328_27_gram693.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram683_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram693_run (by decide +kernel)

def box30328_27_gram683 : Tree 12 := .split 0 0x0 0 7 (161495593522037) box30328_27_gram684 box30328_27_gram693
theorem box30328_27_gram683_checked : box30328_27_gram683.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram627_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram683_run box30328_27_gram683_left_eq box30328_27_gram683_right_eq box30328_27_gram684_checked box30328_27_gram693_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
