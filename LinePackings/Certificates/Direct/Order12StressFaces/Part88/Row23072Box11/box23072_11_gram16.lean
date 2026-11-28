module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

/-! # Gram checks for row 23072 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram15_left.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_11_gram16_run0 : Option (Grid 12) := box23072_11_gram16_run0Rows.map Grid.ofRows
private theorem box23072_11_gram16_run0_eq : (box23072_11_gram15_left.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_11_gram16_run0 := by decide +kernel

private theorem box23072_11_gram16_run : box23072_11_gram15_left.bind (run row23072Orientation.signs 1 0x61b5) = box23072_11_gram16_run0 :=
  box23072_11_gram16_run0_eq

private def box23072_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram16_run0 0 0 0 5 (186737609111148) false).map Grid.toRows)
private def box23072_11_gram16_left : Option (Grid 12) := box23072_11_gram16_leftRows.map Grid.ofRows
private theorem box23072_11_gram16_left_eq : splitChild? row23072Orientation.signs box23072_11_gram16_run0 0 0 0 5 (186737609111148) false = box23072_11_gram16_left := by decide +kernel

private def box23072_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram16_run0 0 0 0 5 (186737609111148) true).map Grid.toRows)
private def box23072_11_gram16_right : Option (Grid 12) := box23072_11_gram16_rightRows.map Grid.ofRows
private theorem box23072_11_gram16_right_eq : splitChild? row23072Orientation.signs box23072_11_gram16_run0 0 0 0 5 (186737609111148) true = box23072_11_gram16_right := by decide +kernel

private def box23072_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram16_left.bind (run row23072Orientation.signs 5 0xa0646490605265b0b051))).map Grid.toRows)
private def box23072_11_gram17_run0 : Option (Grid 12) := box23072_11_gram17_run0Rows.map Grid.ofRows
private theorem box23072_11_gram17_run0_eq : (box23072_11_gram16_left.bind (run row23072Orientation.signs 5 0xa0646490605265b0b051)) = box23072_11_gram17_run0 := by decide +kernel

private theorem box23072_11_gram17_run : box23072_11_gram16_left.bind (run row23072Orientation.signs 5 0xa0646490605265b0b051) = box23072_11_gram17_run0 :=
  box23072_11_gram17_run0_eq

private def box23072_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram17_run0 0 0 1 11 (81468816110439) false).map Grid.toRows)
private def box23072_11_gram17_left : Option (Grid 12) := box23072_11_gram17_leftRows.map Grid.ofRows
private theorem box23072_11_gram17_left_eq : splitChild? row23072Orientation.signs box23072_11_gram17_run0 0 0 1 11 (81468816110439) false = box23072_11_gram17_left := by decide +kernel

private def box23072_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram17_run0 0 0 1 11 (81468816110439) true).map Grid.toRows)
private def box23072_11_gram17_right : Option (Grid 12) := box23072_11_gram17_rightRows.map Grid.ofRows
private theorem box23072_11_gram17_right_eq : splitChild? row23072Orientation.signs box23072_11_gram17_run0 0 0 1 11 (81468816110439) true = box23072_11_gram17_right := by decide +kernel

private def box23072_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram17_left.bind (run row23072Orientation.signs 28 0xb481b490b94084ba81ba40b1b4a1b490b960a1b8a1646052a8b1a86140516490651061b5a164605286b154b1a1b465b061b0b490b960b051))).map Grid.toRows)
private def box23072_11_gram18_run0 : Option (Grid 12) := box23072_11_gram18_run0Rows.map Grid.ofRows
private theorem box23072_11_gram18_run0_eq : (box23072_11_gram17_left.bind (run row23072Orientation.signs 28 0xb481b490b94084ba81ba40b1b4a1b490b960a1b8a1646052a8b1a86140516490651061b5a164605286b154b1a1b465b061b0b490b960b051)) = box23072_11_gram18_run0 := by decide +kernel

private theorem box23072_11_gram18_run : box23072_11_gram17_left.bind (run row23072Orientation.signs 28 0xb481b490b94084ba81ba40b1b4a1b490b960a1b8a1646052a8b1a86140516490651061b5a164605286b154b1a1b465b061b0b490b960b051) = box23072_11_gram18_run0 :=
  box23072_11_gram18_run0_eq

def box23072_11_gram18 : Tree 12 := .close 28 0xb481b490b94084ba81ba40b1b4a1b490b960a1b8a1646052a8b1a86140516490651061b5a164605286b154b1a1b465b061b0b490b960b051
private theorem box23072_11_gram18_checked : box23072_11_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram18_run (by decide +kernel)

private def box23072_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram17_right.bind (run row23072Orientation.signs 32 0xb094b064906464b1b481406184ba81ba61a4a164a8b1b4a1b4906490b96081baa1b8a1646052a86140616490651061b5a164605286b165b061b0a16061b5b051))).map Grid.toRows)
private def box23072_11_gram19_run0 : Option (Grid 12) := box23072_11_gram19_run0Rows.map Grid.ofRows
private theorem box23072_11_gram19_run0_eq : (box23072_11_gram17_right.bind (run row23072Orientation.signs 32 0xb094b064906464b1b481406184ba81ba61a4a164a8b1b4a1b4906490b96081baa1b8a1646052a86140616490651061b5a164605286b165b061b0a16061b5b051)) = box23072_11_gram19_run0 := by decide +kernel

private theorem box23072_11_gram19_run : box23072_11_gram17_right.bind (run row23072Orientation.signs 32 0xb094b064906464b1b481406184ba81ba61a4a164a8b1b4a1b4906490b96081baa1b8a1646052a86140616490651061b5a164605286b165b061b0a16061b5b051) = box23072_11_gram19_run0 :=
  box23072_11_gram19_run0_eq

def box23072_11_gram19 : Tree 12 := .close 32 0xb094b064906464b1b481406184ba81ba61a4a164a8b1b4a1b4906490b96081baa1b8a1646052a86140616490651061b5a164605286b165b061b0a16061b5b051
private theorem box23072_11_gram19_checked : box23072_11_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram19_run (by decide +kernel)

def box23072_11_gram17 : Tree 12 := .split 5 0xa0646490605265b0b051 1 11 (81468816110439) box23072_11_gram18 box23072_11_gram19
private theorem box23072_11_gram17_checked : box23072_11_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram17_run box23072_11_gram17_left_eq box23072_11_gram17_right_eq box23072_11_gram18_checked box23072_11_gram19_checked

private theorem box23072_11_gram20_run : box23072_11_gram16_right.bind (run row23072Orientation.signs 0 0x0) = box23072_11_gram16_right :=
  run_from_zero row23072Orientation.signs 0 box23072_11_gram16_right

private def box23072_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram16_right 0 0 1 11 (81468816110439) false).map Grid.toRows)
private def box23072_11_gram20_left : Option (Grid 12) := box23072_11_gram20_leftRows.map Grid.ofRows
private theorem box23072_11_gram20_left_eq : splitChild? row23072Orientation.signs box23072_11_gram16_right 0 0 1 11 (81468816110439) false = box23072_11_gram20_left := by decide +kernel

private def box23072_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram16_right 0 0 1 11 (81468816110439) true).map Grid.toRows)
private def box23072_11_gram20_right : Option (Grid 12) := box23072_11_gram20_rightRows.map Grid.ofRows
private theorem box23072_11_gram20_right_eq : splitChild? row23072Orientation.signs box23072_11_gram16_right 0 0 1 11 (81468816110439) true = box23072_11_gram20_right := by decide +kernel

private def box23072_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram20_left.bind (run row23072Orientation.signs 17 0xb06440b1b48184ba81bab4a1a1b8a8b1a861a164a19486b191b061b0b490b960b051))).map Grid.toRows)
private def box23072_11_gram21_run0 : Option (Grid 12) := box23072_11_gram21_run0Rows.map Grid.ofRows
private theorem box23072_11_gram21_run0_eq : (box23072_11_gram20_left.bind (run row23072Orientation.signs 17 0xb06440b1b48184ba81bab4a1a1b8a8b1a861a164a19486b191b061b0b490b960b051)) = box23072_11_gram21_run0 := by decide +kernel

private theorem box23072_11_gram21_run : box23072_11_gram20_left.bind (run row23072Orientation.signs 17 0xb06440b1b48184ba81bab4a1a1b8a8b1a861a164a19486b191b061b0b490b960b051) = box23072_11_gram21_run0 :=
  box23072_11_gram21_run0_eq

def box23072_11_gram21 : Tree 12 := .close 17 0xb06440b1b48184ba81bab4a1a1b8a8b1a861a164a19486b191b061b0b490b960b051
private theorem box23072_11_gram21_checked : box23072_11_gram21.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram21_run (by decide +kernel)

private def box23072_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram20_right.bind (run row23072Orientation.signs 6 0xa19454b191b0b960b460b051))).map Grid.toRows)
private def box23072_11_gram22_run0 : Option (Grid 12) := box23072_11_gram22_run0Rows.map Grid.ofRows
private theorem box23072_11_gram22_run0_eq : (box23072_11_gram20_right.bind (run row23072Orientation.signs 6 0xa19454b191b0b960b460b051)) = box23072_11_gram22_run0 := by decide +kernel

private theorem box23072_11_gram22_run : box23072_11_gram20_right.bind (run row23072Orientation.signs 6 0xa19454b191b0b960b460b051) = box23072_11_gram22_run0 :=
  box23072_11_gram22_run0_eq

private def box23072_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram22_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23072_11_gram22_left : Option (Grid 12) := box23072_11_gram22_leftRows.map Grid.ofRows
private theorem box23072_11_gram22_left_eq : splitChild? row23072Orientation.signs box23072_11_gram22_run0 0 0 0 5 (197479361566427) false = box23072_11_gram22_left := by decide +kernel

private def box23072_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram22_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23072_11_gram22_right : Option (Grid 12) := box23072_11_gram22_rightRows.map Grid.ofRows
private theorem box23072_11_gram22_right_eq : splitChild? row23072Orientation.signs box23072_11_gram22_run0 0 0 0 5 (197479361566427) true = box23072_11_gram22_right := by decide +kernel

private def box23072_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram22_left.bind (run row23072Orientation.signs 23 0xb06464b140b1b481649084ba40b1b4a1846184baa1b8a164a8b1a861b4906490b960a164605286b165b061b0b051))).map Grid.toRows)
private def box23072_11_gram23_run0 : Option (Grid 12) := box23072_11_gram23_run0Rows.map Grid.ofRows
private theorem box23072_11_gram23_run0_eq : (box23072_11_gram22_left.bind (run row23072Orientation.signs 23 0xb06464b140b1b481649084ba40b1b4a1846184baa1b8a164a8b1a861b4906490b960a164605286b165b061b0b051)) = box23072_11_gram23_run0 := by decide +kernel

private theorem box23072_11_gram23_run : box23072_11_gram22_left.bind (run row23072Orientation.signs 23 0xb06464b140b1b481649084ba40b1b4a1846184baa1b8a164a8b1a861b4906490b960a164605286b165b061b0b051) = box23072_11_gram23_run0 :=
  box23072_11_gram23_run0_eq

def box23072_11_gram23 : Tree 12 := .close 23 0xb06464b140b1b481649084ba40b1b4a1846184baa1b8a164a8b1a861b4906490b960a164605286b165b061b0b051
private theorem box23072_11_gram23_checked : box23072_11_gram23.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram23_run (by decide +kernel)

private def box23072_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram22_right.bind (run row23072Orientation.signs 32 0xb064b054548384b154b140b1b4818531b490649084ba81baa1b8a1b440b1b4a181baa1b8a8b1a86184614351a164849386b154b1435143b061b0b490b96098b3b351b0515310))).map Grid.toRows)
private def box23072_11_gram24_run0 : Option (Grid 12) := box23072_11_gram24_run0Rows.map Grid.ofRows
private theorem box23072_11_gram24_run0_eq : (box23072_11_gram22_right.bind (run row23072Orientation.signs 32 0xb064b054548384b154b140b1b4818531b490649084ba81baa1b8a1b440b1b4a181baa1b8a8b1a86184614351a164849386b154b1435143b061b0b490b96098b3b351b0515310)) = box23072_11_gram24_run0 := by decide +kernel

private def box23072_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram24_run0.bind (run row23072Orientation.signs 3 0xb064b0545483))).map Grid.toRows)
private def box23072_11_gram24_run32 : Option (Grid 12) := box23072_11_gram24_run32Rows.map Grid.ofRows
private theorem box23072_11_gram24_run32_eq : (box23072_11_gram24_run0.bind (run row23072Orientation.signs 3 0xb064b0545483)) = box23072_11_gram24_run32 := by decide +kernel

private theorem box23072_11_gram24_run : box23072_11_gram22_right.bind (run row23072Orientation.signs 35 0xb064b054548384b154b140b1b4818531b490649084ba81baa1b8a1b440b1b4a181baa1b8a8b1a86184614351a164849386b154b1435143b061b0b490b96098b3b351b0515310) = box23072_11_gram24_run32 :=
  run_from_eq row23072Orientation.signs 32 3 0xb064b054548384b154b140b1b4818531b490649084ba81baa1b8a1b440b1b4a181baa1b8a8b1a86184614351a164849386b154b1435143b061b0b490b96098b3b351b0515310 box23072_11_gram24_run0_eq (box23072_11_gram24_run32_eq)

def box23072_11_gram24 : Tree 12 := .close 35 0xb064b054548384b154b140b1b4818531b490649084ba81baa1b8a1b440b1b4a181baa1b8a8b1a86184614351a164849386b154b1435143b061b0b490b96098b3b351b0515310
private theorem box23072_11_gram24_checked : box23072_11_gram24.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram24_run (by decide +kernel)

def box23072_11_gram22 : Tree 12 := .split 6 0xa19454b191b0b960b460b051 0 5 (197479361566427) box23072_11_gram23 box23072_11_gram24
private theorem box23072_11_gram22_checked : box23072_11_gram22.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram22_run box23072_11_gram22_left_eq box23072_11_gram22_right_eq box23072_11_gram23_checked box23072_11_gram24_checked

def box23072_11_gram20 : Tree 12 := .split 0 0x0 1 11 (81468816110439) box23072_11_gram21 box23072_11_gram22
private theorem box23072_11_gram20_checked : box23072_11_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram20_run box23072_11_gram20_left_eq box23072_11_gram20_right_eq box23072_11_gram21_checked box23072_11_gram22_checked

def box23072_11_gram16 : Tree 12 := .split 1 0x61b5 0 5 (186737609111148) box23072_11_gram17 box23072_11_gram20
theorem box23072_11_gram16_checked : box23072_11_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram16_run box23072_11_gram16_left_eq box23072_11_gram16_right_eq box23072_11_gram17_checked box23072_11_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
