module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11387_7_start : Option (Grid 12) := box11387_7_startRows.map Grid.ofRows
private theorem box11387_7_start_eq : (some (angleStart row11387Pattern row11387Cuts (206373934487043, 206743370393976))) = box11387_7_start := by decide +kernel

private def box11387_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_start.bind (run row11387Orientation.signs 15 0x213032766172763270326130213032769384a184a7627632603243813270))).map Grid.toRows)
private def box11387_7_gram0_run0 : Option (Grid 12) := box11387_7_gram0_run0Rows.map Grid.ofRows
private theorem box11387_7_gram0_run0_eq : (box11387_7_start.bind (run row11387Orientation.signs 15 0x213032766172763270326130213032769384a184a7627632603243813270)) = box11387_7_gram0_run0 := by decide +kernel

private theorem box11387_7_gram0_run : box11387_7_start.bind (run row11387Orientation.signs 15 0x213032766172763270326130213032769384a184a7627632603243813270) = box11387_7_gram0_run0 :=
  box11387_7_gram0_run0_eq

private def box11387_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram0_run0 0 0 0 5 (110652461631310) false).map Grid.toRows)
private def box11387_7_gram0_left : Option (Grid 12) := box11387_7_gram0_leftRows.map Grid.ofRows
private theorem box11387_7_gram0_left_eq : splitChild? row11387Orientation.signs box11387_7_gram0_run0 0 0 0 5 (110652461631310) false = box11387_7_gram0_left := by decide +kernel

private def box11387_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram0_run0 0 0 0 5 (110652461631310) true).map Grid.toRows)
private def box11387_7_gram0_right : Option (Grid 12) := box11387_7_gram0_rightRows.map Grid.ofRows
private theorem box11387_7_gram0_right_eq : splitChild? row11387Orientation.signs box11387_7_gram0_run0 0 0 0 5 (110652461631310) true = box11387_7_gram0_right := by decide +kernel

private def box11387_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram0_left.bind (run row11387Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11387_7_gram1_run0 : Option (Grid 12) := box11387_7_gram1_run0Rows.map Grid.ofRows
private theorem box11387_7_gram1_run0_eq : (box11387_7_gram0_left.bind (run row11387Orientation.signs 1 0x96b8)) = box11387_7_gram1_run0 := by decide +kernel

private theorem box11387_7_gram1_run : box11387_7_gram0_left.bind (run row11387Orientation.signs 1 0x96b8) = box11387_7_gram1_run0 :=
  box11387_7_gram1_run0_eq

private def box11387_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram1_run0 0 0 3 5 (-112213927836869) false).map Grid.toRows)
private def box11387_7_gram1_left : Option (Grid 12) := box11387_7_gram1_leftRows.map Grid.ofRows
private theorem box11387_7_gram1_left_eq : splitChild? row11387Orientation.signs box11387_7_gram1_run0 0 0 3 5 (-112213927836869) false = box11387_7_gram1_left := by decide +kernel

private def box11387_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram1_run0 0 0 3 5 (-112213927836869) true).map Grid.toRows)
private def box11387_7_gram1_right : Option (Grid 12) := box11387_7_gram1_rightRows.map Grid.ofRows
private theorem box11387_7_gram1_right_eq : splitChild? row11387Orientation.signs box11387_7_gram1_run0 0 0 3 5 (-112213927836869) true = box11387_7_gram1_right := by decide +kernel

private def box11387_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram1_left.bind (run row11387Orientation.signs 32 0xb276a384a452a1525132214021303241403140212140213043204210324140312130432032414031432040312130432032414031617021304320324140314320645276326532703240314253))).map Grid.toRows)
private def box11387_7_gram2_run0 : Option (Grid 12) := box11387_7_gram2_run0Rows.map Grid.ofRows
private theorem box11387_7_gram2_run0_eq : (box11387_7_gram1_left.bind (run row11387Orientation.signs 32 0xb276a384a452a1525132214021303241403140212140213043204210324140312130432032414031432040312130432032414031617021304320324140314320645276326532703240314253)) = box11387_7_gram2_run0 := by decide +kernel

private def box11387_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram2_run0.bind (run row11387Orientation.signs 6 0xb276a384a452a15251322140))).map Grid.toRows)
private def box11387_7_gram2_run32 : Option (Grid 12) := box11387_7_gram2_run32Rows.map Grid.ofRows
private theorem box11387_7_gram2_run32_eq : (box11387_7_gram2_run0.bind (run row11387Orientation.signs 6 0xb276a384a452a15251322140)) = box11387_7_gram2_run32 := by decide +kernel

private theorem box11387_7_gram2_run : box11387_7_gram1_left.bind (run row11387Orientation.signs 38 0xb276a384a452a1525132214021303241403140212140213043204210324140312130432032414031432040312130432032414031617021304320324140314320645276326532703240314253) = box11387_7_gram2_run32 :=
  run_from_eq row11387Orientation.signs 32 6 0xb276a384a452a1525132214021303241403140212140213043204210324140312130432032414031432040312130432032414031617021304320324140314320645276326532703240314253 box11387_7_gram2_run0_eq (box11387_7_gram2_run32_eq)

private def box11387_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram2_run32 0 0 0 5 (65899531552045) false).map Grid.toRows)
private def box11387_7_gram2_left : Option (Grid 12) := box11387_7_gram2_leftRows.map Grid.ofRows
private theorem box11387_7_gram2_left_eq : splitChild? row11387Orientation.signs box11387_7_gram2_run32 0 0 0 5 (65899531552045) false = box11387_7_gram2_left := by decide +kernel

private def box11387_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram2_run32 0 0 0 5 (65899531552045) true).map Grid.toRows)
private def box11387_7_gram2_right : Option (Grid 12) := box11387_7_gram2_rightRows.map Grid.ofRows
private theorem box11387_7_gram2_right_eq : splitChild? row11387Orientation.signs box11387_7_gram2_run32 0 0 0 5 (65899531552045) true = box11387_7_gram2_right := by decide +kernel

private def box11387_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram2_left.bind (run row11387Orientation.signs 15 0x213061327032432032104031213043203210213032108753814321505310))).map Grid.toRows)
private def box11387_7_gram3_run0 : Option (Grid 12) := box11387_7_gram3_run0Rows.map Grid.ofRows
private theorem box11387_7_gram3_run0_eq : (box11387_7_gram2_left.bind (run row11387Orientation.signs 15 0x213061327032432032104031213043203210213032108753814321505310)) = box11387_7_gram3_run0 := by decide +kernel

private theorem box11387_7_gram3_run : box11387_7_gram2_left.bind (run row11387Orientation.signs 15 0x213061327032432032104031213043203210213032108753814321505310) = box11387_7_gram3_run0 :=
  box11387_7_gram3_run0_eq

private def box11387_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram3_run0 0 0 3 5 (-141204857909976) false).map Grid.toRows)
private def box11387_7_gram3_left : Option (Grid 12) := box11387_7_gram3_leftRows.map Grid.ofRows
private theorem box11387_7_gram3_left_eq : splitChild? row11387Orientation.signs box11387_7_gram3_run0 0 0 3 5 (-141204857909976) false = box11387_7_gram3_left := by decide +kernel

private def box11387_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram3_run0 0 0 3 5 (-141204857909976) true).map Grid.toRows)
private def box11387_7_gram3_right : Option (Grid 12) := box11387_7_gram3_rightRows.map Grid.ofRows
private theorem box11387_7_gram3_right_eq : splitChild? row11387Orientation.signs box11387_7_gram3_run0 0 0 3 5 (-141204857909976) true = box11387_7_gram3_right := by decide +kernel

private def box11387_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram3_left.bind (run row11387Orientation.signs 4 0x4210425340314350))).map Grid.toRows)
private def box11387_7_gram4_run0 : Option (Grid 12) := box11387_7_gram4_run0Rows.map Grid.ofRows
private theorem box11387_7_gram4_run0_eq : (box11387_7_gram3_left.bind (run row11387Orientation.signs 4 0x4210425340314350)) = box11387_7_gram4_run0 := by decide +kernel

private theorem box11387_7_gram4_run : box11387_7_gram3_left.bind (run row11387Orientation.signs 4 0x4210425340314350) = box11387_7_gram4_run0 :=
  box11387_7_gram4_run0_eq

def box11387_7_gram4 : Tree 12 := .close 4 0x4210425340314350
private theorem box11387_7_gram4_checked : box11387_7_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11387_7_gram4_run (by decide +kernel)

private def box11387_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram3_right.bind (run row11387Orientation.signs 32 0xa18661a464a381a3a483a1838143a152a432643261325132a3814361a32121304210321064a861a8a286827321638143a372a452a152643261325132827143614031a72181702130321061a8a28672858273216381437132703282714361817064a861a8728564327081827181704210a78382738753814370814031))).map Grid.toRows)
private def box11387_7_gram5_run0 : Option (Grid 12) := box11387_7_gram5_run0Rows.map Grid.ofRows
private theorem box11387_7_gram5_run0_eq : (box11387_7_gram3_right.bind (run row11387Orientation.signs 32 0xa18661a464a381a3a483a1838143a152a432643261325132a3814361a32121304210321064a861a8a286827321638143a372a452a152643261325132827143614031a72181702130321061a8a28672858273216381437132703282714361817064a861a8728564327081827181704210a78382738753814370814031)) = box11387_7_gram5_run0 := by decide +kernel

private def box11387_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram5_run0.bind (run row11387Orientation.signs 30 0xa18661a464a381a3a483a1838143a152a432643261325132a3814361a32121304210321064a861a8a286827321638143a372a452a152643261325132))).map Grid.toRows)
private def box11387_7_gram5_run32 : Option (Grid 12) := box11387_7_gram5_run32Rows.map Grid.ofRows
private theorem box11387_7_gram5_run32_eq : (box11387_7_gram5_run0.bind (run row11387Orientation.signs 30 0xa18661a464a381a3a483a1838143a152a432643261325132a3814361a32121304210321064a861a8a286827321638143a372a452a152643261325132)) = box11387_7_gram5_run32 := by decide +kernel

private theorem box11387_7_gram5_run : box11387_7_gram3_right.bind (run row11387Orientation.signs 62 0xa18661a464a381a3a483a1838143a152a432643261325132a3814361a32121304210321064a861a8a286827321638143a372a452a152643261325132827143614031a72181702130321061a8a28672858273216381437132703282714361817064a861a8728564327081827181704210a78382738753814370814031) = box11387_7_gram5_run32 :=
  run_from_eq row11387Orientation.signs 32 30 0xa18661a464a381a3a483a1838143a152a432643261325132a3814361a32121304210321064a861a8a286827321638143a372a452a152643261325132827143614031a72181702130321061a8a28672858273216381437132703282714361817064a861a8728564327081827181704210a78382738753814370814031 box11387_7_gram5_run0_eq (box11387_7_gram5_run32_eq)

def box11387_7_gram5 : Tree 12 := .close 62 0xa18661a464a381a3a483a1838143a152a432643261325132a3814361a32121304210321064a861a8a286827321638143a372a452a152643261325132827143614031a72181702130321061a8a28672858273216381437132703282714361817064a861a8728564327081827181704210a78382738753814370814031
private theorem box11387_7_gram5_checked : box11387_7_gram5.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box11387_7_gram5_run (by decide +kernel)

def box11387_7_gram3 : Tree 12 := .split 15 0x213061327032432032104031213043203210213032108753814321505310 3 5 (-141204857909976) box11387_7_gram4 box11387_7_gram5
private theorem box11387_7_gram3_checked : box11387_7_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11387_7_gram3_run box11387_7_gram3_left_eq box11387_7_gram3_right_eq box11387_7_gram4_checked box11387_7_gram5_checked

private def box11387_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram2_right.bind (run row11387Orientation.signs 27 0x64b996a8b49898a68475748387539643b4327432643293414250534032404310b4a9b376405350a2ba62a051a0314031435042505130))).map Grid.toRows)
private def box11387_7_gram6_run0 : Option (Grid 12) := box11387_7_gram6_run0Rows.map Grid.ofRows
private theorem box11387_7_gram6_run0_eq : (box11387_7_gram2_right.bind (run row11387Orientation.signs 27 0x64b996a8b49898a68475748387539643b4327432643293414250534032404310b4a9b376405350a2ba62a051a0314031435042505130)) = box11387_7_gram6_run0 := by decide +kernel

private theorem box11387_7_gram6_run : box11387_7_gram2_right.bind (run row11387Orientation.signs 27 0x64b996a8b49898a68475748387539643b4327432643293414250534032404310b4a9b376405350a2ba62a051a0314031435042505130) = box11387_7_gram6_run0 :=
  box11387_7_gram6_run0_eq

def box11387_7_gram6 : Tree 12 := .close 27 0x64b996a8b49898a68475748387539643b4327432643293414250534032404310b4a9b376405350a2ba62a051a0314031435042505130
private theorem box11387_7_gram6_checked : box11387_7_gram6.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box11387_7_gram6_run (by decide +kernel)

def box11387_7_gram2 : Tree 12 := .split 38 0xb276a384a452a1525132214021303241403140212140213043204210324140312130432032414031432040312130432032414031617021304320324140314320645276326532703240314253 0 5 (65899531552045) box11387_7_gram3 box11387_7_gram6
private theorem box11387_7_gram2_checked : box11387_7_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11387_7_gram2_run box11387_7_gram2_left_eq box11387_7_gram2_right_eq box11387_7_gram3_checked box11387_7_gram6_checked

private def box11387_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram1_right.bind (run row11387Orientation.signs 1 0x6573))).map Grid.toRows)
private def box11387_7_gram7_run0 : Option (Grid 12) := box11387_7_gram7_run0Rows.map Grid.ofRows
private theorem box11387_7_gram7_run0_eq : (box11387_7_gram1_right.bind (run row11387Orientation.signs 1 0x6573)) = box11387_7_gram7_run0 := by decide +kernel

private theorem box11387_7_gram7_run : box11387_7_gram1_right.bind (run row11387Orientation.signs 1 0x6573) = box11387_7_gram7_run0 :=
  box11387_7_gram7_run0_eq

private def box11387_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram7_run0 0 0 0 5 (65899531552045) false).map Grid.toRows)
private def box11387_7_gram7_left : Option (Grid 12) := box11387_7_gram7_leftRows.map Grid.ofRows
private theorem box11387_7_gram7_left_eq : splitChild? row11387Orientation.signs box11387_7_gram7_run0 0 0 0 5 (65899531552045) false = box11387_7_gram7_left := by decide +kernel

private def box11387_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram7_run0 0 0 0 5 (65899531552045) true).map Grid.toRows)
private def box11387_7_gram7_right : Option (Grid 12) := box11387_7_gram7_rightRows.map Grid.ofRows
private theorem box11387_7_gram7_right_eq : splitChild? row11387Orientation.signs box11387_7_gram7_run0 0 0 0 5 (65899531552045) true = box11387_7_gram7_right := by decide +kernel

private def box11387_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram7_left.bind (run row11387Orientation.signs 32 0x632161a881a6a1526132a231513021305120321061a8816381435062a352a152653261326032a23143212150513021304210321042535062a352a15265324031432121305320512042103210603240314321617021303210605221505130))).map Grid.toRows)
private def box11387_7_gram8_run0 : Option (Grid 12) := box11387_7_gram8_run0Rows.map Grid.ofRows
private theorem box11387_7_gram8_run0_eq : (box11387_7_gram7_left.bind (run row11387Orientation.signs 32 0x632161a881a6a1526132a231513021305120321061a8816381435062a352a152653261326032a23143212150513021304210321042535062a352a15265324031432121305320512042103210603240314321617021303210605221505130)) = box11387_7_gram8_run0 := by decide +kernel

private def box11387_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram8_run0.bind (run row11387Orientation.signs 15 0x632161a881a6a1526132a231513021305120321061a8816381435062a352))).map Grid.toRows)
private def box11387_7_gram8_run32 : Option (Grid 12) := box11387_7_gram8_run32Rows.map Grid.ofRows
private theorem box11387_7_gram8_run32_eq : (box11387_7_gram8_run0.bind (run row11387Orientation.signs 15 0x632161a881a6a1526132a231513021305120321061a8816381435062a352)) = box11387_7_gram8_run32 := by decide +kernel

private theorem box11387_7_gram8_run : box11387_7_gram7_left.bind (run row11387Orientation.signs 47 0x632161a881a6a1526132a231513021305120321061a8816381435062a352a152653261326032a23143212150513021304210321042535062a352a15265324031432121305320512042103210603240314321617021303210605221505130) = box11387_7_gram8_run32 :=
  run_from_eq row11387Orientation.signs 32 15 0x632161a881a6a1526132a231513021305120321061a8816381435062a352a152653261326032a23143212150513021304210321042535062a352a15265324031432121305320512042103210603240314321617021303210605221505130 box11387_7_gram8_run0_eq (box11387_7_gram8_run32_eq)

def box11387_7_gram8 : Tree 12 := .close 47 0x632161a881a6a1526132a231513021305120321061a8816381435062a352a152653261326032a23143212150513021304210321042535062a352a15265324031432121305320512042103210603240314321617021303210605221505130
private theorem box11387_7_gram8_checked : box11387_7_gram8.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box11387_7_gram8_run (by decide +kernel)

private def box11387_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram7_right.bind (run row11387Orientation.signs 2 0xa052a085))).map Grid.toRows)
private def box11387_7_gram9_run0 : Option (Grid 12) := box11387_7_gram9_run0Rows.map Grid.ofRows
private theorem box11387_7_gram9_run0_eq : (box11387_7_gram7_right.bind (run row11387Orientation.signs 2 0xa052a085)) = box11387_7_gram9_run0 := by decide +kernel

private theorem box11387_7_gram9_run : box11387_7_gram7_right.bind (run row11387Orientation.signs 2 0xa052a085) = box11387_7_gram9_run0 :=
  box11387_7_gram9_run0_eq

private def box11387_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram9_run0 0 0 3 5 (-77157040761326) false).map Grid.toRows)
private def box11387_7_gram9_left : Option (Grid 12) := box11387_7_gram9_leftRows.map Grid.ofRows
private theorem box11387_7_gram9_left_eq : splitChild? row11387Orientation.signs box11387_7_gram9_run0 0 0 3 5 (-77157040761326) false = box11387_7_gram9_left := by decide +kernel

private def box11387_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram9_run0 0 0 3 5 (-77157040761326) true).map Grid.toRows)
private def box11387_7_gram9_right : Option (Grid 12) := box11387_7_gram9_rightRows.map Grid.ofRows
private theorem box11387_7_gram9_right_eq : splitChild? row11387Orientation.signs box11387_7_gram9_run0 0 0 3 5 (-77157040761326) true = box11387_7_gram9_right := by decide +kernel

private def box11387_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram9_left.bind (run row11387Orientation.signs 10 0xa031a172a783a380a031a172a783a38082768753))).map Grid.toRows)
private def box11387_7_gram10_run0 : Option (Grid 12) := box11387_7_gram10_run0Rows.map Grid.ofRows
private theorem box11387_7_gram10_run0_eq : (box11387_7_gram9_left.bind (run row11387Orientation.signs 10 0xa031a172a783a380a031a172a783a38082768753)) = box11387_7_gram10_run0 := by decide +kernel

private theorem box11387_7_gram10_run : box11387_7_gram9_left.bind (run row11387Orientation.signs 10 0xa031a172a783a380a031a172a783a38082768753) = box11387_7_gram10_run0 :=
  box11387_7_gram10_run0_eq

private def box11387_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram10_run0 0 0 0 5 (88275996591677) false).map Grid.toRows)
private def box11387_7_gram10_left : Option (Grid 12) := box11387_7_gram10_leftRows.map Grid.ofRows
private theorem box11387_7_gram10_left_eq : splitChild? row11387Orientation.signs box11387_7_gram10_run0 0 0 0 5 (88275996591677) false = box11387_7_gram10_left := by decide +kernel

private def box11387_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram10_run0 0 0 0 5 (88275996591677) true).map Grid.toRows)
private def box11387_7_gram10_right : Option (Grid 12) := box11387_7_gram10_rightRows.map Grid.ofRows
private theorem box11387_7_gram10_right_eq : splitChild? row11387Orientation.signs box11387_7_gram10_run0 0 0 0 5 (88275996591677) true = box11387_7_gram10_right := by decide +kernel

private def box11387_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram10_left.bind (run row11387Orientation.signs 9 0xa031a17221303210a78321303210a3802150))).map Grid.toRows)
private def box11387_7_gram11_run0 : Option (Grid 12) := box11387_7_gram11_run0Rows.map Grid.ofRows
private theorem box11387_7_gram11_run0_eq : (box11387_7_gram10_left.bind (run row11387Orientation.signs 9 0xa031a17221303210a78321303210a3802150)) = box11387_7_gram11_run0 := by decide +kernel

private theorem box11387_7_gram11_run : box11387_7_gram10_left.bind (run row11387Orientation.signs 9 0xa031a17221303210a78321303210a3802150) = box11387_7_gram11_run0 :=
  box11387_7_gram11_run0_eq

private def box11387_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram11_run0 0 0 3 5 (-94685484299098) false).map Grid.toRows)
private def box11387_7_gram11_left : Option (Grid 12) := box11387_7_gram11_leftRows.map Grid.ofRows
private theorem box11387_7_gram11_left_eq : splitChild? row11387Orientation.signs box11387_7_gram11_run0 0 0 3 5 (-94685484299098) false = box11387_7_gram11_left := by decide +kernel

private def box11387_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_7_gram11_run0 0 0 3 5 (-94685484299098) true).map Grid.toRows)
private def box11387_7_gram11_right : Option (Grid 12) := box11387_7_gram11_rightRows.map Grid.ofRows
private theorem box11387_7_gram11_right_eq : splitChild? row11387Orientation.signs box11387_7_gram11_run0 0 0 3 5 (-94685484299098) true = box11387_7_gram11_right := by decide +kernel

private def box11387_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram11_left.bind (run row11387Orientation.signs 28 0xa02121a0a1302130a310321021a7a2867285a7838273a052a031a130a310a28672858273a051a031a3808250a15072858753a031a1505130))).map Grid.toRows)
private def box11387_7_gram12_run0 : Option (Grid 12) := box11387_7_gram12_run0Rows.map Grid.ofRows
private theorem box11387_7_gram12_run0_eq : (box11387_7_gram11_left.bind (run row11387Orientation.signs 28 0xa02121a0a1302130a310321021a7a2867285a7838273a052a031a130a310a28672858273a051a031a3808250a15072858753a031a1505130)) = box11387_7_gram12_run0 := by decide +kernel

private theorem box11387_7_gram12_run : box11387_7_gram11_left.bind (run row11387Orientation.signs 28 0xa02121a0a1302130a310321021a7a2867285a7838273a052a031a130a310a28672858273a051a031a3808250a15072858753a031a1505130) = box11387_7_gram12_run0 :=
  box11387_7_gram12_run0_eq

def box11387_7_gram12 : Tree 12 := .close 28 0xa02121a0a1302130a310321021a7a2867285a7838273a052a031a130a310a28672858273a051a031a3808250a15072858753a031a1505130
private theorem box11387_7_gram12_checked : box11387_7_gram12.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box11387_7_gram12_run (by decide +kernel)

private def box11387_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram11_right.bind (run row11387Orientation.signs 19 0xa72171302130a710a7837053a3527032a03132503210a2868276708587538053a15221505130))).map Grid.toRows)
private def box11387_7_gram13_run0 : Option (Grid 12) := box11387_7_gram13_run0Rows.map Grid.ofRows
private theorem box11387_7_gram13_run0_eq : (box11387_7_gram11_right.bind (run row11387Orientation.signs 19 0xa72171302130a710a7837053a3527032a03132503210a2868276708587538053a15221505130)) = box11387_7_gram13_run0 := by decide +kernel

private theorem box11387_7_gram13_run : box11387_7_gram11_right.bind (run row11387Orientation.signs 19 0xa72171302130a710a7837053a3527032a03132503210a2868276708587538053a15221505130) = box11387_7_gram13_run0 :=
  box11387_7_gram13_run0_eq

def box11387_7_gram13 : Tree 12 := .close 19 0xa72171302130a710a7837053a3527032a03132503210a2868276708587538053a15221505130
private theorem box11387_7_gram13_checked : box11387_7_gram13.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box11387_7_gram13_run (by decide +kernel)

def box11387_7_gram11 : Tree 12 := .split 9 0xa031a17221303210a78321303210a3802150 3 5 (-94685484299098) box11387_7_gram12 box11387_7_gram13
private theorem box11387_7_gram11_checked : box11387_7_gram11.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box11387_7_gram11_run box11387_7_gram11_left_eq box11387_7_gram11_right_eq box11387_7_gram12_checked box11387_7_gram13_checked

private def box11387_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram10_right.bind (run row11387Orientation.signs 9 0x31a0a130a310a031a150a052a031a1505130))).map Grid.toRows)
private def box11387_7_gram14_run0 : Option (Grid 12) := box11387_7_gram14_run0Rows.map Grid.ofRows
private theorem box11387_7_gram14_run0_eq : (box11387_7_gram10_right.bind (run row11387Orientation.signs 9 0x31a0a130a310a031a150a052a031a1505130)) = box11387_7_gram14_run0 := by decide +kernel

private theorem box11387_7_gram14_run : box11387_7_gram10_right.bind (run row11387Orientation.signs 9 0x31a0a130a310a031a150a052a031a1505130) = box11387_7_gram14_run0 :=
  box11387_7_gram14_run0_eq

def box11387_7_gram14 : Tree 12 := .close 9 0x31a0a130a310a031a150a052a031a1505130
private theorem box11387_7_gram14_checked : box11387_7_gram14.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box11387_7_gram14_run (by decide +kernel)

def box11387_7_gram10 : Tree 12 := .split 10 0xa031a172a783a380a031a172a783a38082768753 0 5 (88275996591677) box11387_7_gram11 box11387_7_gram14
private theorem box11387_7_gram10_checked : box11387_7_gram10.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box11387_7_gram10_run box11387_7_gram10_left_eq box11387_7_gram10_right_eq box11387_7_gram11_checked box11387_7_gram14_checked

private def box11387_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram9_right.bind (run row11387Orientation.signs 2 0x80768753))).map Grid.toRows)
private def box11387_7_gram15_run0 : Option (Grid 12) := box11387_7_gram15_run0Rows.map Grid.ofRows
private theorem box11387_7_gram15_run0_eq : (box11387_7_gram9_right.bind (run row11387Orientation.signs 2 0x80768753)) = box11387_7_gram15_run0 := by decide +kernel

private theorem box11387_7_gram15_run : box11387_7_gram9_right.bind (run row11387Orientation.signs 2 0x80768753) = box11387_7_gram15_run0 :=
  box11387_7_gram15_run0_eq

def box11387_7_gram15 : Tree 12 := .close 2 0x80768753
private theorem box11387_7_gram15_checked : box11387_7_gram15.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box11387_7_gram15_run (by decide +kernel)

def box11387_7_gram9 : Tree 12 := .split 2 0xa052a085 3 5 (-77157040761326) box11387_7_gram10 box11387_7_gram15
private theorem box11387_7_gram9_checked : box11387_7_gram9.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box11387_7_gram9_run box11387_7_gram9_left_eq box11387_7_gram9_right_eq box11387_7_gram10_checked box11387_7_gram15_checked

def box11387_7_gram7 : Tree 12 := .split 1 0x6573 0 5 (65899531552045) box11387_7_gram8 box11387_7_gram9
private theorem box11387_7_gram7_checked : box11387_7_gram7.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11387_7_gram7_run box11387_7_gram7_left_eq box11387_7_gram7_right_eq box11387_7_gram8_checked box11387_7_gram9_checked

def box11387_7_gram1 : Tree 12 := .split 1 0x96b8 3 5 (-112213927836869) box11387_7_gram2 box11387_7_gram7
private theorem box11387_7_gram1_checked : box11387_7_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_7_gram1_run box11387_7_gram1_left_eq box11387_7_gram1_right_eq box11387_7_gram2_checked box11387_7_gram7_checked

private def box11387_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_7_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750))).map Grid.toRows)
private def box11387_7_gram16_run0 : Option (Grid 12) := box11387_7_gram16_run0Rows.map Grid.ofRows
private theorem box11387_7_gram16_run0_eq : (box11387_7_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750)) = box11387_7_gram16_run0 := by decide +kernel

private theorem box11387_7_gram16_run : box11387_7_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750) = box11387_7_gram16_run0 :=
  box11387_7_gram16_run0_eq

def box11387_7_gram16 : Tree 12 := .close 11 0x81a6a186618381638143a1726130a785605265808750
private theorem box11387_7_gram16_checked : box11387_7_gram16.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_7_gram16_run (by decide +kernel)

def box11387_7_gram0 : Tree 12 := .split 15 0x213032766172763270326130213032769384a184a7627632603243813270 0 5 (110652461631310) box11387_7_gram1 box11387_7_gram16
private theorem box11387_7_gram0_checked : box11387_7_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_7_start = true :=
  Tree.checkToFrom_split_eq box11387_7_gram0_run box11387_7_gram0_left_eq box11387_7_gram0_right_eq box11387_7_gram1_checked box11387_7_gram16_checked

def box11387_7 : CoherenceTree 12 := .box box11387_7_gram0

theorem box11387_7_checked : box11387_7.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11387_7_gram0)
    box11387_7_start_eq box11387_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
