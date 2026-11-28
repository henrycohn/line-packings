module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

/-! # Gram checks for row 23072 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram15_left.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_12_gram16_run0 : Option (Grid 12) := box23072_12_gram16_run0Rows.map Grid.ofRows
private theorem box23072_12_gram16_run0_eq : (box23072_12_gram15_left.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_12_gram16_run0 := by decide +kernel

private theorem box23072_12_gram16_run : box23072_12_gram15_left.bind (run row23072Orientation.signs 1 0x61b5) = box23072_12_gram16_run0 :=
  box23072_12_gram16_run0_eq

private def box23072_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram16_run0 0 0 0 5 (187108982191953) false).map Grid.toRows)
private def box23072_12_gram16_left : Option (Grid 12) := box23072_12_gram16_leftRows.map Grid.ofRows
private theorem box23072_12_gram16_left_eq : splitChild? row23072Orientation.signs box23072_12_gram16_run0 0 0 0 5 (187108982191953) false = box23072_12_gram16_left := by decide +kernel

private def box23072_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram16_run0 0 0 0 5 (187108982191953) true).map Grid.toRows)
private def box23072_12_gram16_right : Option (Grid 12) := box23072_12_gram16_rightRows.map Grid.ofRows
private theorem box23072_12_gram16_right_eq : splitChild? row23072Orientation.signs box23072_12_gram16_run0 0 0 0 5 (187108982191953) true = box23072_12_gram16_right := by decide +kernel

private def box23072_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram16_left.bind (run row23072Orientation.signs 3 0x605265b0b051))).map Grid.toRows)
private def box23072_12_gram17_run0 : Option (Grid 12) := box23072_12_gram17_run0Rows.map Grid.ofRows
private theorem box23072_12_gram17_run0_eq : (box23072_12_gram16_left.bind (run row23072Orientation.signs 3 0x605265b0b051)) = box23072_12_gram17_run0 := by decide +kernel

private theorem box23072_12_gram17_run : box23072_12_gram16_left.bind (run row23072Orientation.signs 3 0x605265b0b051) = box23072_12_gram17_run0 :=
  box23072_12_gram17_run0_eq

private def box23072_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram17_run0 0 0 1 11 (81929460027094) false).map Grid.toRows)
private def box23072_12_gram17_left : Option (Grid 12) := box23072_12_gram17_leftRows.map Grid.ofRows
private theorem box23072_12_gram17_left_eq : splitChild? row23072Orientation.signs box23072_12_gram17_run0 0 0 1 11 (81929460027094) false = box23072_12_gram17_left := by decide +kernel

private def box23072_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram17_run0 0 0 1 11 (81929460027094) true).map Grid.toRows)
private def box23072_12_gram17_right : Option (Grid 12) := box23072_12_gram17_rightRows.map Grid.ofRows
private theorem box23072_12_gram17_right_eq : splitChild? row23072Orientation.signs box23072_12_gram17_run0 0 0 1 11 (81929460027094) true = box23072_12_gram17_right := by decide +kernel

private def box23072_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram17_left.bind (run row23072Orientation.signs 32 0xb094b06440b1b481b49084bab4a184614051b490b96084baa1b8a164605254b1a861651061b5a164605286b16490651061b5a1b4605265b061b0b490b960b051))).map Grid.toRows)
private def box23072_12_gram18_run0 : Option (Grid 12) := box23072_12_gram18_run0Rows.map Grid.ofRows
private theorem box23072_12_gram18_run0_eq : (box23072_12_gram17_left.bind (run row23072Orientation.signs 32 0xb094b06440b1b481b49084bab4a184614051b490b96084baa1b8a164605254b1a861651061b5a164605286b16490651061b5a1b4605265b061b0b490b960b051)) = box23072_12_gram18_run0 := by decide +kernel

private theorem box23072_12_gram18_run : box23072_12_gram17_left.bind (run row23072Orientation.signs 32 0xb094b06440b1b481b49084bab4a184614051b490b96084baa1b8a164605254b1a861651061b5a164605286b16490651061b5a1b4605265b061b0b490b960b051) = box23072_12_gram18_run0 :=
  box23072_12_gram18_run0_eq

def box23072_12_gram18 : Tree 12 := .close 32 0xb094b06440b1b481b49084bab4a184614051b490b96084baa1b8a164605254b1a861651061b5a164605286b16490651061b5a1b4605265b061b0b490b960b051
private theorem box23072_12_gram18_checked : box23072_12_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram18_run (by decide +kernel)

private def box23072_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram17_right.bind (run row23072Orientation.signs 32 0x864386b164b1438184618641631084ba81baa1b84396438561b4a1648164a8b1a6b186b164b154b1b481b4906490b940631084baa1b461b4618440b1b481b49084ba40b1b4a18461b490649084baa1b8a164a86140616490b96061b5a164605286b1406161b06490651061b5605265b0b05161b0))).map Grid.toRows)
private def box23072_12_gram19_run0 : Option (Grid 12) := box23072_12_gram19_run0Rows.map Grid.ofRows
private theorem box23072_12_gram19_run0_eq : (box23072_12_gram17_right.bind (run row23072Orientation.signs 32 0x864386b164b1438184618641631084ba81baa1b84396438561b4a1648164a8b1a6b186b164b154b1b481b4906490b940631084baa1b461b4618440b1b481b49084ba40b1b4a18461b490649084baa1b8a164a86140616490b96061b5a164605286b1406161b06490651061b5605265b0b05161b0)) = box23072_12_gram19_run0 := by decide +kernel

private def box23072_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram19_run0.bind (run row23072Orientation.signs 26 0x864386b164b1438184618641631084ba81baa1b84396438561b4a1648164a8b1a6b186b164b154b1b481b4906490b940631084ba))).map Grid.toRows)
private def box23072_12_gram19_run32 : Option (Grid 12) := box23072_12_gram19_run32Rows.map Grid.ofRows
private theorem box23072_12_gram19_run32_eq : (box23072_12_gram19_run0.bind (run row23072Orientation.signs 26 0x864386b164b1438184618641631084ba81baa1b84396438561b4a1648164a8b1a6b186b164b154b1b481b4906490b940631084ba)) = box23072_12_gram19_run32 := by decide +kernel

private theorem box23072_12_gram19_run : box23072_12_gram17_right.bind (run row23072Orientation.signs 58 0x864386b164b1438184618641631084ba81baa1b84396438561b4a1648164a8b1a6b186b164b154b1b481b4906490b940631084baa1b461b4618440b1b481b49084ba40b1b4a18461b490649084baa1b8a164a86140616490b96061b5a164605286b1406161b06490651061b5605265b0b05161b0) = box23072_12_gram19_run32 :=
  run_from_eq row23072Orientation.signs 32 26 0x864386b164b1438184618641631084ba81baa1b84396438561b4a1648164a8b1a6b186b164b154b1b481b4906490b940631084baa1b461b4618440b1b481b49084ba40b1b4a18461b490649084baa1b8a164a86140616490b96061b5a164605286b1406161b06490651061b5605265b0b05161b0 box23072_12_gram19_run0_eq (box23072_12_gram19_run32_eq)

def box23072_12_gram19 : Tree 12 := .close 58 0x864386b164b1438184618641631084ba81baa1b84396438561b4a1648164a8b1a6b186b164b154b1b481b4906490b940631084baa1b461b4618440b1b481b49084ba40b1b4a18461b490649084baa1b8a164a86140616490b96061b5a164605286b1406161b06490651061b5605265b0b05161b0
private theorem box23072_12_gram19_checked : box23072_12_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram19_run (by decide +kernel)

def box23072_12_gram17 : Tree 12 := .split 3 0x605265b0b051 1 11 (81929460027094) box23072_12_gram18 box23072_12_gram19
private theorem box23072_12_gram17_checked : box23072_12_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram17_run box23072_12_gram17_left_eq box23072_12_gram17_right_eq box23072_12_gram18_checked box23072_12_gram19_checked

private theorem box23072_12_gram20_run : box23072_12_gram16_right.bind (run row23072Orientation.signs 0 0x0) = box23072_12_gram16_right :=
  run_from_zero row23072Orientation.signs 0 box23072_12_gram16_right

private def box23072_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram16_right 0 0 1 11 (81929460027094) false).map Grid.toRows)
private def box23072_12_gram20_left : Option (Grid 12) := box23072_12_gram20_leftRows.map Grid.ofRows
private theorem box23072_12_gram20_left_eq : splitChild? row23072Orientation.signs box23072_12_gram16_right 0 0 1 11 (81929460027094) false = box23072_12_gram20_left := by decide +kernel

private def box23072_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram16_right 0 0 1 11 (81929460027094) true).map Grid.toRows)
private def box23072_12_gram20_right : Option (Grid 12) := box23072_12_gram20_rightRows.map Grid.ofRows
private theorem box23072_12_gram20_right_eq : splitChild? row23072Orientation.signs box23072_12_gram16_right 0 0 1 11 (81929460027094) true = box23072_12_gram20_right := by decide +kernel

private def box23072_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram20_left.bind (run row23072Orientation.signs 4 0xa19491b0b960b051))).map Grid.toRows)
private def box23072_12_gram21_run0 : Option (Grid 12) := box23072_12_gram21_run0Rows.map Grid.ofRows
private theorem box23072_12_gram21_run0_eq : (box23072_12_gram20_left.bind (run row23072Orientation.signs 4 0xa19491b0b960b051)) = box23072_12_gram21_run0 := by decide +kernel

private theorem box23072_12_gram21_run : box23072_12_gram20_left.bind (run row23072Orientation.signs 4 0xa19491b0b960b051) = box23072_12_gram21_run0 :=
  box23072_12_gram21_run0_eq

private def box23072_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram21_run0 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box23072_12_gram21_left : Option (Grid 12) := box23072_12_gram21_leftRows.map Grid.ofRows
private theorem box23072_12_gram21_left_eq : splitChild? row23072Orientation.signs box23072_12_gram21_run0 0 0 0 5 (197849766060296) false = box23072_12_gram21_left := by decide +kernel

private def box23072_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram21_run0 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box23072_12_gram21_right : Option (Grid 12) := box23072_12_gram21_rightRows.map Grid.ofRows
private theorem box23072_12_gram21_right_eq : splitChild? row23072Orientation.signs box23072_12_gram21_run0 0 0 0 5 (197849766060296) true = box23072_12_gram21_right := by decide +kernel

private def box23072_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram21_left.bind (run row23072Orientation.signs 23 0x853181baa1b8a1b4a8b1b4a1b49081baa1b8a164a86140516490b960a164605286b154b165b061b0b490b0515310))).map Grid.toRows)
private def box23072_12_gram22_run0 : Option (Grid 12) := box23072_12_gram22_run0Rows.map Grid.ofRows
private theorem box23072_12_gram22_run0_eq : (box23072_12_gram21_left.bind (run row23072Orientation.signs 23 0x853181baa1b8a1b4a8b1b4a1b49081baa1b8a164a86140516490b960a164605286b154b165b061b0b490b0515310)) = box23072_12_gram22_run0 := by decide +kernel

private theorem box23072_12_gram22_run : box23072_12_gram21_left.bind (run row23072Orientation.signs 23 0x853181baa1b8a1b4a8b1b4a1b49081baa1b8a164a86140516490b960a164605286b154b165b061b0b490b0515310) = box23072_12_gram22_run0 :=
  box23072_12_gram22_run0_eq

def box23072_12_gram22 : Tree 12 := .close 23 0x853181baa1b8a1b4a8b1b4a1b49081baa1b8a164a86140516490b960a164605286b154b165b061b0b490b0515310
private theorem box23072_12_gram22_checked : box23072_12_gram22.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram22_run (by decide +kernel)

private def box23072_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram21_right.bind (run row23072Orientation.signs 17 0x41baa1b8a1b48153b4a18531b49081baa1b8a8b1a861a16486b161b0b960b0515310))).map Grid.toRows)
private def box23072_12_gram23_run0 : Option (Grid 12) := box23072_12_gram23_run0Rows.map Grid.ofRows
private theorem box23072_12_gram23_run0_eq : (box23072_12_gram21_right.bind (run row23072Orientation.signs 17 0x41baa1b8a1b48153b4a18531b49081baa1b8a8b1a861a16486b161b0b960b0515310)) = box23072_12_gram23_run0 := by decide +kernel

private theorem box23072_12_gram23_run : box23072_12_gram21_right.bind (run row23072Orientation.signs 17 0x41baa1b8a1b48153b4a18531b49081baa1b8a8b1a861a16486b161b0b960b0515310) = box23072_12_gram23_run0 :=
  box23072_12_gram23_run0_eq

def box23072_12_gram23 : Tree 12 := .close 17 0x41baa1b8a1b48153b4a18531b49081baa1b8a8b1a861a16486b161b0b960b0515310
private theorem box23072_12_gram23_checked : box23072_12_gram23.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram23_run (by decide +kernel)

def box23072_12_gram21 : Tree 12 := .split 4 0xa19491b0b960b051 0 5 (197849766060296) box23072_12_gram22 box23072_12_gram23
private theorem box23072_12_gram21_checked : box23072_12_gram21.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram21_run box23072_12_gram21_left_eq box23072_12_gram21_right_eq box23072_12_gram22_checked box23072_12_gram23_checked

private def box23072_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram20_right.bind (run row23072Orientation.signs 5 0x54b1b490b960b460b051))).map Grid.toRows)
private def box23072_12_gram24_run0 : Option (Grid 12) := box23072_12_gram24_run0Rows.map Grid.ofRows
private theorem box23072_12_gram24_run0_eq : (box23072_12_gram20_right.bind (run row23072Orientation.signs 5 0x54b1b490b960b460b051)) = box23072_12_gram24_run0 := by decide +kernel

private theorem box23072_12_gram24_run : box23072_12_gram20_right.bind (run row23072Orientation.signs 5 0x54b1b490b960b460b051) = box23072_12_gram24_run0 :=
  box23072_12_gram24_run0_eq

private def box23072_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram24_run0 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box23072_12_gram24_left : Option (Grid 12) := box23072_12_gram24_leftRows.map Grid.ofRows
private theorem box23072_12_gram24_left_eq : splitChild? row23072Orientation.signs box23072_12_gram24_run0 0 0 0 5 (197849766060296) false = box23072_12_gram24_left := by decide +kernel

private def box23072_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram24_run0 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box23072_12_gram24_right : Option (Grid 12) := box23072_12_gram24_rightRows.map Grid.ofRows
private theorem box23072_12_gram24_right_eq : splitChild? row23072Orientation.signs box23072_12_gram24_run0 0 0 0 5 (197849766060296) true = box23072_12_gram24_right := by decide +kernel

private def box23072_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram24_left.bind (run row23072Orientation.signs 32 0x913090b49184b06498b384b140b1b4819841b94084ba81baa1b8a1b4b4a18461b490649084ba81baa1b8a164a8b1a86140516490a16486b154b161b0b490b960b460a194605265b091b0b351b0515310))).map Grid.toRows)
private def box23072_12_gram25_run0 : Option (Grid 12) := box23072_12_gram25_run0Rows.map Grid.ofRows
private theorem box23072_12_gram25_run0_eq : (box23072_12_gram24_left.bind (run row23072Orientation.signs 32 0x913090b49184b06498b384b140b1b4819841b94084ba81baa1b8a1b4b4a18461b490649084ba81baa1b8a164a8b1a86140516490a16486b154b161b0b490b960b460a194605265b091b0b351b0515310)) = box23072_12_gram25_run0 := by decide +kernel

private def box23072_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram25_run0.bind (run row23072Orientation.signs 8 0x913090b49184b06498b384b140b1b481))).map Grid.toRows)
private def box23072_12_gram25_run32 : Option (Grid 12) := box23072_12_gram25_run32Rows.map Grid.ofRows
private theorem box23072_12_gram25_run32_eq : (box23072_12_gram25_run0.bind (run row23072Orientation.signs 8 0x913090b49184b06498b384b140b1b481)) = box23072_12_gram25_run32 := by decide +kernel

private theorem box23072_12_gram25_run : box23072_12_gram24_left.bind (run row23072Orientation.signs 40 0x913090b49184b06498b384b140b1b4819841b94084ba81baa1b8a1b4b4a18461b490649084ba81baa1b8a164a8b1a86140516490a16486b154b161b0b490b960b460a194605265b091b0b351b0515310) = box23072_12_gram25_run32 :=
  run_from_eq row23072Orientation.signs 32 8 0x913090b49184b06498b384b140b1b4819841b94084ba81baa1b8a1b4b4a18461b490649084ba81baa1b8a164a8b1a86140516490a16486b154b161b0b490b960b460a194605265b091b0b351b0515310 box23072_12_gram25_run0_eq (box23072_12_gram25_run32_eq)

def box23072_12_gram25 : Tree 12 := .close 40 0x913090b49184b06498b384b140b1b4819841b94084ba81baa1b8a1b4b4a18461b490649084ba81baa1b8a164a8b1a86140516490a16486b154b161b0b490b960b460a194605265b091b0b351b0515310
private theorem box23072_12_gram25_checked : box23072_12_gram25.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram25_run (by decide +kernel)

private def box23072_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram24_right.bind (run row23072Orientation.signs 32 0x913090b49184b06498b3b98340b1b48198419031b490649084ba81baa1b8a1b481b4918498b384b140b1b4a1b490b940984084baa1b48453a8b154b140b1b4a1a1b8a164a132a2b1a3b0b49064903210a3b8a0b140b1a861a1648461a1948493215386b1435143b091b061b0b490b960321098b3b351b251b05121505310))).map Grid.toRows)
private def box23072_12_gram26_run0 : Option (Grid 12) := box23072_12_gram26_run0Rows.map Grid.ofRows
private theorem box23072_12_gram26_run0_eq : (box23072_12_gram24_right.bind (run row23072Orientation.signs 32 0x913090b49184b06498b3b98340b1b48198419031b490649084ba81baa1b8a1b481b4918498b384b140b1b4a1b490b940984084baa1b48453a8b154b140b1b4a1a1b8a164a132a2b1a3b0b49064903210a3b8a0b140b1a861a1648461a1948493215386b1435143b091b061b0b490b960321098b3b351b251b05121505310)) = box23072_12_gram26_run0 := by decide +kernel

private def box23072_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram26_run0.bind (run row23072Orientation.signs 31 0x913090b49184b06498b3b98340b1b48198419031b490649084ba81baa1b8a1b481b4918498b384b140b1b4a1b490b940984084baa1b48453a8b154b140b1))).map Grid.toRows)
private def box23072_12_gram26_run32 : Option (Grid 12) := box23072_12_gram26_run32Rows.map Grid.ofRows
private theorem box23072_12_gram26_run32_eq : (box23072_12_gram26_run0.bind (run row23072Orientation.signs 31 0x913090b49184b06498b3b98340b1b48198419031b490649084ba81baa1b8a1b481b4918498b384b140b1b4a1b490b940984084baa1b48453a8b154b140b1)) = box23072_12_gram26_run32 := by decide +kernel

private theorem box23072_12_gram26_run : box23072_12_gram24_right.bind (run row23072Orientation.signs 63 0x913090b49184b06498b3b98340b1b48198419031b490649084ba81baa1b8a1b481b4918498b384b140b1b4a1b490b940984084baa1b48453a8b154b140b1b4a1a1b8a164a132a2b1a3b0b49064903210a3b8a0b140b1a861a1648461a1948493215386b1435143b091b061b0b490b960321098b3b351b251b05121505310) = box23072_12_gram26_run32 :=
  run_from_eq row23072Orientation.signs 32 31 0x913090b49184b06498b3b98340b1b48198419031b490649084ba81baa1b8a1b481b4918498b384b140b1b4a1b490b940984084baa1b48453a8b154b140b1b4a1a1b8a164a132a2b1a3b0b49064903210a3b8a0b140b1a861a1648461a1948493215386b1435143b091b061b0b490b960321098b3b351b251b05121505310 box23072_12_gram26_run0_eq (box23072_12_gram26_run32_eq)

def box23072_12_gram26 : Tree 12 := .close 63 0x913090b49184b06498b3b98340b1b48198419031b490649084ba81baa1b8a1b481b4918498b384b140b1b4a1b490b940984084baa1b48453a8b154b140b1b4a1a1b8a164a132a2b1a3b0b49064903210a3b8a0b140b1a861a1648461a1948493215386b1435143b091b061b0b490b960321098b3b351b251b05121505310
private theorem box23072_12_gram26_checked : box23072_12_gram26.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram26_run (by decide +kernel)

def box23072_12_gram24 : Tree 12 := .split 5 0x54b1b490b960b460b051 0 5 (197849766060296) box23072_12_gram25 box23072_12_gram26
private theorem box23072_12_gram24_checked : box23072_12_gram24.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram24_run box23072_12_gram24_left_eq box23072_12_gram24_right_eq box23072_12_gram25_checked box23072_12_gram26_checked

def box23072_12_gram20 : Tree 12 := .split 0 0x0 1 11 (81929460027094) box23072_12_gram21 box23072_12_gram24
private theorem box23072_12_gram20_checked : box23072_12_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram20_run box23072_12_gram20_left_eq box23072_12_gram20_right_eq box23072_12_gram21_checked box23072_12_gram24_checked

def box23072_12_gram16 : Tree 12 := .split 1 0x61b5 0 5 (187108982191953) box23072_12_gram17 box23072_12_gram20
theorem box23072_12_gram16_checked : box23072_12_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram16_run box23072_12_gram16_left_eq box23072_12_gram16_right_eq box23072_12_gram17_checked box23072_12_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
