module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box00.Bounds

/-! # Gram checks for row 12077 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_0_gram14_run : box12077_0_gram0_right.bind (run row12077Orientation.signs 0 0x0) = box12077_0_gram0_right :=
  run_from_zero row12077Orientation.signs 0 box12077_0_gram0_right

private def box12077_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram0_right 0 0 10 11 (-108883598559678) false).map Grid.toRows)
private def box12077_0_gram14_left : Option (Grid 12) := box12077_0_gram14_leftRows.map Grid.ofRows
private theorem box12077_0_gram14_left_eq : splitChild? row12077Orientation.signs box12077_0_gram0_right 0 0 10 11 (-108883598559678) false = box12077_0_gram14_left := by decide +kernel

private def box12077_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram0_right 0 0 10 11 (-108883598559678) true).map Grid.toRows)
private def box12077_0_gram14_right : Option (Grid 12) := box12077_0_gram14_rightRows.map Grid.ofRows
private theorem box12077_0_gram14_right_eq : splitChild? row12077Orientation.signs box12077_0_gram0_right 0 0 10 11 (-108883598559678) true = box12077_0_gram14_right := by decide +kernel

private theorem box12077_0_gram15_run : box12077_0_gram14_left.bind (run row12077Orientation.signs 0 0x0) = box12077_0_gram14_left :=
  run_from_zero row12077Orientation.signs 0 box12077_0_gram14_left

private def box12077_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram14_left 0 0 8 10 (-61246738316794) false).map Grid.toRows)
private def box12077_0_gram15_left : Option (Grid 12) := box12077_0_gram15_leftRows.map Grid.ofRows
private theorem box12077_0_gram15_left_eq : splitChild? row12077Orientation.signs box12077_0_gram14_left 0 0 8 10 (-61246738316794) false = box12077_0_gram15_left := by decide +kernel

private def box12077_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram14_left 0 0 8 10 (-61246738316794) true).map Grid.toRows)
private def box12077_0_gram15_right : Option (Grid 12) := box12077_0_gram15_rightRows.map Grid.ofRows
private theorem box12077_0_gram15_right_eq : splitChild? row12077Orientation.signs box12077_0_gram14_left 0 0 8 10 (-61246738316794) true = box12077_0_gram15_right := by decide +kernel

private def box12077_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram15_left.bind (run row12077Orientation.signs 2 0xa685a285))).map Grid.toRows)
private def box12077_0_gram16_run0 : Option (Grid 12) := box12077_0_gram16_run0Rows.map Grid.ofRows
private theorem box12077_0_gram16_run0_eq : (box12077_0_gram15_left.bind (run row12077Orientation.signs 2 0xa685a285)) = box12077_0_gram16_run0 := by decide +kernel

private theorem box12077_0_gram16_run : box12077_0_gram15_left.bind (run row12077Orientation.signs 2 0xa685a285) = box12077_0_gram16_run0 :=
  box12077_0_gram16_run0_eq

private def box12077_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram16_run0 0 0 10 11 (-156520458802562) false).map Grid.toRows)
private def box12077_0_gram16_left : Option (Grid 12) := box12077_0_gram16_leftRows.map Grid.ofRows
private theorem box12077_0_gram16_left_eq : splitChild? row12077Orientation.signs box12077_0_gram16_run0 0 0 10 11 (-156520458802562) false = box12077_0_gram16_left := by decide +kernel

private def box12077_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram16_run0 0 0 10 11 (-156520458802562) true).map Grid.toRows)
private def box12077_0_gram16_right : Option (Grid 12) := box12077_0_gram16_rightRows.map Grid.ofRows
private theorem box12077_0_gram16_right_eq : splitChild? row12077Orientation.signs box12077_0_gram16_run0 0 0 10 11 (-156520458802562) true = box12077_0_gram16_right := by decide +kernel

private def box12077_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram16_left.bind (run row12077Orientation.signs 9 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7))).map Grid.toRows)
private def box12077_0_gram17_run0 : Option (Grid 12) := box12077_0_gram17_run0Rows.map Grid.ofRows
private theorem box12077_0_gram17_run0_eq : (box12077_0_gram16_left.bind (run row12077Orientation.signs 9 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7)) = box12077_0_gram17_run0 := by decide +kernel

private theorem box12077_0_gram17_run : box12077_0_gram16_left.bind (run row12077Orientation.signs 9 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7) = box12077_0_gram17_run0 :=
  box12077_0_gram17_run0_eq

private def box12077_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram17_run0 0 0 8 10 (-85065168438236) false).map Grid.toRows)
private def box12077_0_gram17_left : Option (Grid 12) := box12077_0_gram17_leftRows.map Grid.ofRows
private theorem box12077_0_gram17_left_eq : splitChild? row12077Orientation.signs box12077_0_gram17_run0 0 0 8 10 (-85065168438236) false = box12077_0_gram17_left := by decide +kernel

private def box12077_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram17_run0 0 0 8 10 (-85065168438236) true).map Grid.toRows)
private def box12077_0_gram17_right : Option (Grid 12) := box12077_0_gram17_rightRows.map Grid.ofRows
private theorem box12077_0_gram17_right_eq : splitChild? row12077Orientation.signs box12077_0_gram17_run0 0 0 8 10 (-85065168438236) true = box12077_0_gram17_right := by decide +kernel

private def box12077_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram17_left.bind (run row12077Orientation.signs 3 0x97b887baa285))).map Grid.toRows)
private def box12077_0_gram18_run0 : Option (Grid 12) := box12077_0_gram18_run0Rows.map Grid.ofRows
private theorem box12077_0_gram18_run0_eq : (box12077_0_gram17_left.bind (run row12077Orientation.signs 3 0x97b887baa285)) = box12077_0_gram18_run0 := by decide +kernel

private theorem box12077_0_gram18_run : box12077_0_gram17_left.bind (run row12077Orientation.signs 3 0x97b887baa285) = box12077_0_gram18_run0 :=
  box12077_0_gram18_run0_eq

private def box12077_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram18_run0 0 0 10 11 (-180338888924004) false).map Grid.toRows)
private def box12077_0_gram18_left : Option (Grid 12) := box12077_0_gram18_leftRows.map Grid.ofRows
private theorem box12077_0_gram18_left_eq : splitChild? row12077Orientation.signs box12077_0_gram18_run0 0 0 10 11 (-180338888924004) false = box12077_0_gram18_left := by decide +kernel

private def box12077_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram18_run0 0 0 10 11 (-180338888924004) true).map Grid.toRows)
private def box12077_0_gram18_right : Option (Grid 12) := box12077_0_gram18_rightRows.map Grid.ofRows
private theorem box12077_0_gram18_right_eq : splitChild? row12077Orientation.signs box12077_0_gram18_run0 0 0 10 11 (-180338888924004) true = box12077_0_gram18_right := by decide +kernel

private def box12077_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram18_left.bind (run row12077Orientation.signs 32 0x2197a1949172213072a9326072306084706440314310403184a643a676b9a6b897ba74baa6b9b4a9a9b8a9b797baa9b797baa9b797baa9b797baa9b797baa9b8a9b7))).map Grid.toRows)
private def box12077_0_gram19_run0 : Option (Grid 12) := box12077_0_gram19_run0Rows.map Grid.ofRows
private theorem box12077_0_gram19_run0_eq : (box12077_0_gram18_left.bind (run row12077Orientation.signs 32 0x2197a1949172213072a9326072306084706440314310403184a643a676b9a6b897ba74baa6b9b4a9a9b8a9b797baa9b797baa9b797baa9b797baa9b797baa9b8a9b7)) = box12077_0_gram19_run0 := by decide +kernel

private def box12077_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram19_run0.bind (run row12077Orientation.signs 1 0x2197))).map Grid.toRows)
private def box12077_0_gram19_run32 : Option (Grid 12) := box12077_0_gram19_run32Rows.map Grid.ofRows
private theorem box12077_0_gram19_run32_eq : (box12077_0_gram19_run0.bind (run row12077Orientation.signs 1 0x2197)) = box12077_0_gram19_run32 := by decide +kernel

private theorem box12077_0_gram19_run : box12077_0_gram18_left.bind (run row12077Orientation.signs 33 0x2197a1949172213072a9326072306084706440314310403184a643a676b9a6b897ba74baa6b9b4a9a9b8a9b797baa9b797baa9b797baa9b797baa9b797baa9b8a9b7) = box12077_0_gram19_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0x2197a1949172213072a9326072306084706440314310403184a643a676b9a6b897ba74baa6b9b4a9a9b8a9b797baa9b797baa9b797baa9b797baa9b797baa9b8a9b7 box12077_0_gram19_run0_eq (box12077_0_gram19_run32_eq)

private def box12077_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram19_run32 0 0 8 10 (-96974383498957) false).map Grid.toRows)
private def box12077_0_gram19_left : Option (Grid 12) := box12077_0_gram19_leftRows.map Grid.ofRows
private theorem box12077_0_gram19_left_eq : splitChild? row12077Orientation.signs box12077_0_gram19_run32 0 0 8 10 (-96974383498957) false = box12077_0_gram19_left := by decide +kernel

private def box12077_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram19_run32 0 0 8 10 (-96974383498957) true).map Grid.toRows)
private def box12077_0_gram19_right : Option (Grid 12) := box12077_0_gram19_rightRows.map Grid.ofRows
private theorem box12077_0_gram19_right_eq : splitChild? row12077Orientation.signs box12077_0_gram19_run32 0 0 8 10 (-96974383498957) true = box12077_0_gram19_right := by decide +kernel

private def box12077_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram19_left.bind (run row12077Orientation.signs 19 0xa1b7b1a7b1a6b194a1947194617491a261a261302130321074bab4a9a9b8a6b8a285a19491a2))).map Grid.toRows)
private def box12077_0_gram20_run0 : Option (Grid 12) := box12077_0_gram20_run0Rows.map Grid.ofRows
private theorem box12077_0_gram20_run0_eq : (box12077_0_gram19_left.bind (run row12077Orientation.signs 19 0xa1b7b1a7b1a6b194a1947194617491a261a261302130321074bab4a9a9b8a6b8a285a19491a2)) = box12077_0_gram20_run0 := by decide +kernel

private theorem box12077_0_gram20_run : box12077_0_gram19_left.bind (run row12077Orientation.signs 19 0xa1b7b1a7b1a6b194a1947194617491a261a261302130321074bab4a9a9b8a6b8a285a19491a2) = box12077_0_gram20_run0 :=
  box12077_0_gram20_run0_eq

def box12077_0_gram20 : Tree 12 := .close 19 0xa1b7b1a7b1a6b194a1947194617491a261a261302130321074bab4a9a9b8a6b8a285a19491a2
private theorem box12077_0_gram20_checked : box12077_0_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box12077_0_gram20_run (by decide +kernel)

private def box12077_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram19_right.bind (run row12077Orientation.signs 26 0x91747483879272a14361974161a9619891a781a791a4a194617491a261a261302130321097ba87ba74bab4a9a9b8a6b8a19491a2))).map Grid.toRows)
private def box12077_0_gram21_run0 : Option (Grid 12) := box12077_0_gram21_run0Rows.map Grid.ofRows
private theorem box12077_0_gram21_run0_eq : (box12077_0_gram19_right.bind (run row12077Orientation.signs 26 0x91747483879272a14361974161a9619891a781a791a4a194617491a261a261302130321097ba87ba74bab4a9a9b8a6b8a19491a2)) = box12077_0_gram21_run0 := by decide +kernel

private theorem box12077_0_gram21_run : box12077_0_gram19_right.bind (run row12077Orientation.signs 26 0x91747483879272a14361974161a9619891a781a791a4a194617491a261a261302130321097ba87ba74bab4a9a9b8a6b8a19491a2) = box12077_0_gram21_run0 :=
  box12077_0_gram21_run0_eq

def box12077_0_gram21 : Tree 12 := .close 26 0x91747483879272a14361974161a9619891a781a791a4a194617491a261a261302130321097ba87ba74bab4a9a9b8a6b8a19491a2
private theorem box12077_0_gram21_checked : box12077_0_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box12077_0_gram21_run (by decide +kernel)

def box12077_0_gram19 : Tree 12 := .split 33 0x2197a1949172213072a9326072306084706440314310403184a643a676b9a6b897ba74baa6b9b4a9a9b8a9b797baa9b797baa9b797baa9b797baa9b797baa9b8a9b7 8 10 (-96974383498957) box12077_0_gram20 box12077_0_gram21
private theorem box12077_0_gram19_checked : box12077_0_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box12077_0_gram19_run box12077_0_gram19_left_eq box12077_0_gram19_right_eq box12077_0_gram20_checked box12077_0_gram21_checked

private def box12077_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram18_right.bind (run row12077Orientation.signs 30 0x406360524031432065b850b8b5a8b586428650624031431065a884a643a642969286a68560846582403184a643a682a6a68565a3a6b853a8a6b9a9b8))).map Grid.toRows)
private def box12077_0_gram22_run0 : Option (Grid 12) := box12077_0_gram22_run0Rows.map Grid.ofRows
private theorem box12077_0_gram22_run0_eq : (box12077_0_gram18_right.bind (run row12077Orientation.signs 30 0x406360524031432065b850b8b5a8b586428650624031431065a884a643a642969286a68560846582403184a643a682a6a68565a3a6b853a8a6b9a9b8)) = box12077_0_gram22_run0 := by decide +kernel

private theorem box12077_0_gram22_run : box12077_0_gram18_right.bind (run row12077Orientation.signs 30 0x406360524031432065b850b8b5a8b586428650624031431065a884a643a642969286a68560846582403184a643a682a6a68565a3a6b853a8a6b9a9b8) = box12077_0_gram22_run0 :=
  box12077_0_gram22_run0_eq

def box12077_0_gram22 : Tree 12 := .close 30 0x406360524031432065b850b8b5a8b586428650624031431065a884a643a642969286a68560846582403184a643a682a6a68565a3a6b853a8a6b9a9b8
private theorem box12077_0_gram22_checked : box12077_0_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box12077_0_gram22_run (by decide +kernel)

def box12077_0_gram18 : Tree 12 := .split 3 0x97b887baa285 10 11 (-180338888924004) box12077_0_gram19 box12077_0_gram22
private theorem box12077_0_gram18_checked : box12077_0_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box12077_0_gram18_run box12077_0_gram18_left_eq box12077_0_gram18_right_eq box12077_0_gram19_checked box12077_0_gram22_checked

private theorem box12077_0_gram23_run : box12077_0_gram17_right.bind (run row12077Orientation.signs 0 0x0) = box12077_0_gram17_right :=
  run_from_zero row12077Orientation.signs 0 box12077_0_gram17_right

private def box12077_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram17_right 0 0 10 11 (-180338888924004) false).map Grid.toRows)
private def box12077_0_gram23_left : Option (Grid 12) := box12077_0_gram23_leftRows.map Grid.ofRows
private theorem box12077_0_gram23_left_eq : splitChild? row12077Orientation.signs box12077_0_gram17_right 0 0 10 11 (-180338888924004) false = box12077_0_gram23_left := by decide +kernel

private def box12077_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram17_right 0 0 10 11 (-180338888924004) true).map Grid.toRows)
private def box12077_0_gram23_right : Option (Grid 12) := box12077_0_gram23_rightRows.map Grid.ofRows
private theorem box12077_0_gram23_right_eq : splitChild? row12077Orientation.signs box12077_0_gram17_right 0 0 10 11 (-180338888924004) true = box12077_0_gram23_right := by decide +kernel

private def box12077_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_0_gram24_run0 : Option (Grid 12) := box12077_0_gram24_run0Rows.map Grid.ofRows
private theorem box12077_0_gram24_run0_eq : (box12077_0_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_0_gram24_run0 := by decide +kernel

private theorem box12077_0_gram24_run : box12077_0_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_0_gram24_run0 :=
  box12077_0_gram24_run0_eq

private def box12077_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram24_run0 0 0 8 10 (-73155953377515) false).map Grid.toRows)
private def box12077_0_gram24_left : Option (Grid 12) := box12077_0_gram24_leftRows.map Grid.ofRows
private theorem box12077_0_gram24_left_eq : splitChild? row12077Orientation.signs box12077_0_gram24_run0 0 0 8 10 (-73155953377515) false = box12077_0_gram24_left := by decide +kernel

private def box12077_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram24_run0 0 0 8 10 (-73155953377515) true).map Grid.toRows)
private def box12077_0_gram24_right : Option (Grid 12) := box12077_0_gram24_rightRows.map Grid.ofRows
private theorem box12077_0_gram24_right_eq : splitChild? row12077Orientation.signs box12077_0_gram24_run0 0 0 8 10 (-73155953377515) true = box12077_0_gram24_right := by decide +kernel

private def box12077_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram24_left.bind (run row12077Orientation.signs 25 0xa1b7b1a7b1a6b1a4a19491646174613076a86084603240313260a6b884a643a6608487ba74baa6b984b9b4a984a9a9b8a6b8))).map Grid.toRows)
private def box12077_0_gram25_run0 : Option (Grid 12) := box12077_0_gram25_run0Rows.map Grid.ofRows
private theorem box12077_0_gram25_run0_eq : (box12077_0_gram24_left.bind (run row12077Orientation.signs 25 0xa1b7b1a7b1a6b1a4a19491646174613076a86084603240313260a6b884a643a6608487ba74baa6b984b9b4a984a9a9b8a6b8)) = box12077_0_gram25_run0 := by decide +kernel

private theorem box12077_0_gram25_run : box12077_0_gram24_left.bind (run row12077Orientation.signs 25 0xa1b7b1a7b1a6b1a4a19491646174613076a86084603240313260a6b884a643a6608487ba74baa6b984b9b4a984a9a9b8a6b8) = box12077_0_gram25_run0 :=
  box12077_0_gram25_run0_eq

def box12077_0_gram25 : Tree 12 := .close 25 0xa1b7b1a7b1a6b1a4a19491646174613076a86084603240313260a6b884a643a6608487ba74baa6b984b9b4a984a9a9b8a6b8
private theorem box12077_0_gram25_checked : box12077_0_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box12077_0_gram25_run (by decide +kernel)

private def box12077_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram24_right.bind (run row12077Orientation.signs 16 0x9176619491746174613063a8a38787a674a6a6b876b891a497ba87baa6b9a9b8))).map Grid.toRows)
private def box12077_0_gram26_run0 : Option (Grid 12) := box12077_0_gram26_run0Rows.map Grid.ofRows
private theorem box12077_0_gram26_run0_eq : (box12077_0_gram24_right.bind (run row12077Orientation.signs 16 0x9176619491746174613063a8a38787a674a6a6b876b891a497ba87baa6b9a9b8)) = box12077_0_gram26_run0 := by decide +kernel

private theorem box12077_0_gram26_run : box12077_0_gram24_right.bind (run row12077Orientation.signs 16 0x9176619491746174613063a8a38787a674a6a6b876b891a497ba87baa6b9a9b8) = box12077_0_gram26_run0 :=
  box12077_0_gram26_run0_eq

def box12077_0_gram26 : Tree 12 := .close 16 0x9176619491746174613063a8a38787a674a6a6b876b891a497ba87baa6b9a9b8
private theorem box12077_0_gram26_checked : box12077_0_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box12077_0_gram26_run (by decide +kernel)

def box12077_0_gram24 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-73155953377515) box12077_0_gram25 box12077_0_gram26
private theorem box12077_0_gram24_checked : box12077_0_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box12077_0_gram24_run box12077_0_gram24_left_eq box12077_0_gram24_right_eq box12077_0_gram25_checked box12077_0_gram26_checked

private def box12077_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram23_right.bind (run row12077Orientation.signs 23 0x4320421032a882b642b643a6b286b2954031b5a8a3b7b5a743a682a6a6b875a8b3a8a3b787baa6b9b4a9a9b8b3a8))).map Grid.toRows)
private def box12077_0_gram27_run0 : Option (Grid 12) := box12077_0_gram27_run0Rows.map Grid.ofRows
private theorem box12077_0_gram27_run0_eq : (box12077_0_gram23_right.bind (run row12077Orientation.signs 23 0x4320421032a882b642b643a6b286b2954031b5a8a3b7b5a743a682a6a6b875a8b3a8a3b787baa6b9b4a9a9b8b3a8)) = box12077_0_gram27_run0 := by decide +kernel

private theorem box12077_0_gram27_run : box12077_0_gram23_right.bind (run row12077Orientation.signs 23 0x4320421032a882b642b643a6b286b2954031b5a8a3b7b5a743a682a6a6b875a8b3a8a3b787baa6b9b4a9a9b8b3a8) = box12077_0_gram27_run0 :=
  box12077_0_gram27_run0_eq

def box12077_0_gram27 : Tree 12 := .close 23 0x4320421032a882b642b643a6b286b2954031b5a8a3b7b5a743a682a6a6b875a8b3a8a3b787baa6b9b4a9a9b8b3a8
private theorem box12077_0_gram27_checked : box12077_0_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box12077_0_gram27_run (by decide +kernel)

def box12077_0_gram23 : Tree 12 := .split 0 0x0 10 11 (-180338888924004) box12077_0_gram24 box12077_0_gram27
private theorem box12077_0_gram23_checked : box12077_0_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box12077_0_gram23_run box12077_0_gram23_left_eq box12077_0_gram23_right_eq box12077_0_gram24_checked box12077_0_gram27_checked

def box12077_0_gram17 : Tree 12 := .split 9 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7 8 10 (-85065168438236) box12077_0_gram18 box12077_0_gram23
private theorem box12077_0_gram17_checked : box12077_0_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box12077_0_gram17_run box12077_0_gram17_left_eq box12077_0_gram17_right_eq box12077_0_gram18_checked box12077_0_gram23_checked

private def box12077_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram16_right.bind (run row12077Orientation.signs 10 0x82a6a685658282a682a5a286a376a6b8a6b9a9b8))).map Grid.toRows)
private def box12077_0_gram28_run0 : Option (Grid 12) := box12077_0_gram28_run0Rows.map Grid.ofRows
private theorem box12077_0_gram28_run0_eq : (box12077_0_gram16_right.bind (run row12077Orientation.signs 10 0x82a6a685658282a682a5a286a376a6b8a6b9a9b8)) = box12077_0_gram28_run0 := by decide +kernel

private theorem box12077_0_gram28_run : box12077_0_gram16_right.bind (run row12077Orientation.signs 10 0x82a6a685658282a682a5a286a376a6b8a6b9a9b8) = box12077_0_gram28_run0 :=
  box12077_0_gram28_run0_eq

private def box12077_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram28_run0 0 0 8 10 (-85065168438236) false).map Grid.toRows)
private def box12077_0_gram28_left : Option (Grid 12) := box12077_0_gram28_leftRows.map Grid.ofRows
private theorem box12077_0_gram28_left_eq : splitChild? row12077Orientation.signs box12077_0_gram28_run0 0 0 8 10 (-85065168438236) false = box12077_0_gram28_left := by decide +kernel

private def box12077_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram28_run0 0 0 8 10 (-85065168438236) true).map Grid.toRows)
private def box12077_0_gram28_right : Option (Grid 12) := box12077_0_gram28_rightRows.map Grid.ofRows
private theorem box12077_0_gram28_right_eq : splitChild? row12077Orientation.signs box12077_0_gram28_run0 0 0 8 10 (-85065168438236) true = box12077_0_gram28_right := by decide +kernel

private def box12077_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram28_left.bind (run row12077Orientation.signs 6 0x52b8b5a8b2a8a8b6a6856582))).map Grid.toRows)
private def box12077_0_gram29_run0 : Option (Grid 12) := box12077_0_gram29_run0Rows.map Grid.ofRows
private theorem box12077_0_gram29_run0_eq : (box12077_0_gram28_left.bind (run row12077Orientation.signs 6 0x52b8b5a8b2a8a8b6a6856582)) = box12077_0_gram29_run0 := by decide +kernel

private theorem box12077_0_gram29_run : box12077_0_gram28_left.bind (run row12077Orientation.signs 6 0x52b8b5a8b2a8a8b6a6856582) = box12077_0_gram29_run0 :=
  box12077_0_gram29_run0_eq

def box12077_0_gram29 : Tree 12 := .close 6 0x52b8b5a8b2a8a8b6a6856582
private theorem box12077_0_gram29_checked : box12077_0_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box12077_0_gram29_run (by decide +kernel)

private def box12077_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram28_right.bind (run row12077Orientation.signs 32 0xa074a0647064a0636032324140312130431074ba43bab4a9a9b8a0b840b876a8b3a863a832a8a3b7b3a742b6b4a684a682a6ba86a986b286a376a685b0846582a05287bab4a9a9b8a6b8a2b8b3a8a3b784a682a6ba86b286a6856582))).map Grid.toRows)
private def box12077_0_gram30_run0 : Option (Grid 12) := box12077_0_gram30_run0Rows.map Grid.ofRows
private theorem box12077_0_gram30_run0_eq : (box12077_0_gram28_right.bind (run row12077Orientation.signs 32 0xa074a0647064a0636032324140312130431074ba43bab4a9a9b8a0b840b876a8b3a863a832a8a3b7b3a742b6b4a684a682a6ba86a986b286a376a685b0846582a05287bab4a9a9b8a6b8a2b8b3a8a3b784a682a6ba86b286a6856582)) = box12077_0_gram30_run0 := by decide +kernel

private def box12077_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram30_run0.bind (run row12077Orientation.signs 14 0xa074a0647064a0636032324140312130431074ba43bab4a9a9b8a0b8))).map Grid.toRows)
private def box12077_0_gram30_run32 : Option (Grid 12) := box12077_0_gram30_run32Rows.map Grid.ofRows
private theorem box12077_0_gram30_run32_eq : (box12077_0_gram30_run0.bind (run row12077Orientation.signs 14 0xa074a0647064a0636032324140312130431074ba43bab4a9a9b8a0b8)) = box12077_0_gram30_run32 := by decide +kernel

private theorem box12077_0_gram30_run : box12077_0_gram28_right.bind (run row12077Orientation.signs 46 0xa074a0647064a0636032324140312130431074ba43bab4a9a9b8a0b840b876a8b3a863a832a8a3b7b3a742b6b4a684a682a6ba86a986b286a376a685b0846582a05287bab4a9a9b8a6b8a2b8b3a8a3b784a682a6ba86b286a6856582) = box12077_0_gram30_run32 :=
  run_from_eq row12077Orientation.signs 32 14 0xa074a0647064a0636032324140312130431074ba43bab4a9a9b8a0b840b876a8b3a863a832a8a3b7b3a742b6b4a684a682a6ba86a986b286a376a685b0846582a05287bab4a9a9b8a6b8a2b8b3a8a3b784a682a6ba86b286a6856582 box12077_0_gram30_run0_eq (box12077_0_gram30_run32_eq)

def box12077_0_gram30 : Tree 12 := .close 46 0xa074a0647064a0636032324140312130431074ba43bab4a9a9b8a0b840b876a8b3a863a832a8a3b7b3a742b6b4a684a682a6ba86a986b286a376a685b0846582a05287bab4a9a9b8a6b8a2b8b3a8a3b784a682a6ba86b286a6856582
private theorem box12077_0_gram30_checked : box12077_0_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box12077_0_gram30_run (by decide +kernel)

def box12077_0_gram28 : Tree 12 := .split 10 0x82a6a685658282a682a5a286a376a6b8a6b9a9b8 8 10 (-85065168438236) box12077_0_gram29 box12077_0_gram30
private theorem box12077_0_gram28_checked : box12077_0_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box12077_0_gram28_run box12077_0_gram28_left_eq box12077_0_gram28_right_eq box12077_0_gram29_checked box12077_0_gram30_checked

def box12077_0_gram16 : Tree 12 := .split 2 0xa685a285 10 11 (-156520458802562) box12077_0_gram17 box12077_0_gram28
private theorem box12077_0_gram16_checked : box12077_0_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box12077_0_gram16_run box12077_0_gram16_left_eq box12077_0_gram16_right_eq box12077_0_gram17_checked box12077_0_gram28_checked

private theorem box12077_0_gram31_run : box12077_0_gram15_right.bind (run row12077Orientation.signs 0 0x0) = box12077_0_gram15_right :=
  run_from_zero row12077Orientation.signs 0 box12077_0_gram15_right

private def box12077_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram15_right 0 0 10 11 (-156520458802562) false).map Grid.toRows)
private def box12077_0_gram31_left : Option (Grid 12) := box12077_0_gram31_leftRows.map Grid.ofRows
private theorem box12077_0_gram31_left_eq : splitChild? row12077Orientation.signs box12077_0_gram15_right 0 0 10 11 (-156520458802562) false = box12077_0_gram31_left := by decide +kernel

private def box12077_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram15_right 0 0 10 11 (-156520458802562) true).map Grid.toRows)
private def box12077_0_gram31_right : Option (Grid 12) := box12077_0_gram31_rightRows.map Grid.ofRows
private theorem box12077_0_gram31_right_eq : splitChild? row12077Orientation.signs box12077_0_gram15_right 0 0 10 11 (-156520458802562) true = box12077_0_gram31_right := by decide +kernel

private theorem box12077_0_gram32_run : box12077_0_gram31_left.bind (run row12077Orientation.signs 0 0x0) = box12077_0_gram31_left :=
  run_from_zero row12077Orientation.signs 0 box12077_0_gram31_left

private def box12077_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram31_left 0 0 8 10 (-37428308195352) false).map Grid.toRows)
private def box12077_0_gram32_left : Option (Grid 12) := box12077_0_gram32_leftRows.map Grid.ofRows
private theorem box12077_0_gram32_left_eq : splitChild? row12077Orientation.signs box12077_0_gram31_left 0 0 8 10 (-37428308195352) false = box12077_0_gram32_left := by decide +kernel

private def box12077_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram31_left 0 0 8 10 (-37428308195352) true).map Grid.toRows)
private def box12077_0_gram32_right : Option (Grid 12) := box12077_0_gram32_rightRows.map Grid.ofRows
private theorem box12077_0_gram32_right_eq : splitChild? row12077Orientation.signs box12077_0_gram31_left 0 0 8 10 (-37428308195352) true = box12077_0_gram32_right := by decide +kernel

private def box12077_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram32_left.bind (run row12077Orientation.signs 2 0x75a887ba))).map Grid.toRows)
private def box12077_0_gram33_run0 : Option (Grid 12) := box12077_0_gram33_run0Rows.map Grid.ofRows
private theorem box12077_0_gram33_run0_eq : (box12077_0_gram32_left.bind (run row12077Orientation.signs 2 0x75a887ba)) = box12077_0_gram33_run0 := by decide +kernel

private theorem box12077_0_gram33_run : box12077_0_gram32_left.bind (run row12077Orientation.signs 2 0x75a887ba) = box12077_0_gram33_run0 :=
  box12077_0_gram33_run0_eq

private def box12077_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram33_run0 0 0 10 11 (-180338888924004) false).map Grid.toRows)
private def box12077_0_gram33_left : Option (Grid 12) := box12077_0_gram33_leftRows.map Grid.ofRows
private theorem box12077_0_gram33_left_eq : splitChild? row12077Orientation.signs box12077_0_gram33_run0 0 0 10 11 (-180338888924004) false = box12077_0_gram33_left := by decide +kernel

private def box12077_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram33_run0 0 0 10 11 (-180338888924004) true).map Grid.toRows)
private def box12077_0_gram33_right : Option (Grid 12) := box12077_0_gram33_rightRows.map Grid.ofRows
private theorem box12077_0_gram33_right_eq : splitChild? row12077Orientation.signs box12077_0_gram33_run0 0 0 10 11 (-180338888924004) true = box12077_0_gram33_right := by decide +kernel

private def box12077_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram33_left.bind (run row12077Orientation.signs 4 0xb5a775a8a38787ba))).map Grid.toRows)
private def box12077_0_gram34_run0 : Option (Grid 12) := box12077_0_gram34_run0Rows.map Grid.ofRows
private theorem box12077_0_gram34_run0_eq : (box12077_0_gram33_left.bind (run row12077Orientation.signs 4 0xb5a775a8a38787ba)) = box12077_0_gram34_run0 := by decide +kernel

private theorem box12077_0_gram34_run : box12077_0_gram33_left.bind (run row12077Orientation.signs 4 0xb5a775a8a38787ba) = box12077_0_gram34_run0 :=
  box12077_0_gram34_run0_eq

private def box12077_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram34_run0 0 0 8 10 (-49337523256073) false).map Grid.toRows)
private def box12077_0_gram34_left : Option (Grid 12) := box12077_0_gram34_leftRows.map Grid.ofRows
private theorem box12077_0_gram34_left_eq : splitChild? row12077Orientation.signs box12077_0_gram34_run0 0 0 8 10 (-49337523256073) false = box12077_0_gram34_left := by decide +kernel

private def box12077_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram34_run0 0 0 8 10 (-49337523256073) true).map Grid.toRows)
private def box12077_0_gram34_right : Option (Grid 12) := box12077_0_gram34_rightRows.map Grid.ofRows
private theorem box12077_0_gram34_right_eq : splitChild? row12077Orientation.signs box12077_0_gram34_run0 0 0 8 10 (-49337523256073) true = box12077_0_gram34_right := by decide +kernel

private def box12077_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram34_left.bind (run row12077Orientation.signs 25 0x204142314031213032104297219774a643a6729591a497baa9b8a6b876b875a8a3b7b3a7a986a68587ba65b965b8b5a8b3a8))).map Grid.toRows)
private def box12077_0_gram35_run0 : Option (Grid 12) := box12077_0_gram35_run0Rows.map Grid.ofRows
private theorem box12077_0_gram35_run0_eq : (box12077_0_gram34_left.bind (run row12077Orientation.signs 25 0x204142314031213032104297219774a643a6729591a497baa9b8a6b876b875a8a3b7b3a7a986a68587ba65b965b8b5a8b3a8)) = box12077_0_gram35_run0 := by decide +kernel

private theorem box12077_0_gram35_run : box12077_0_gram34_left.bind (run row12077Orientation.signs 25 0x204142314031213032104297219774a643a6729591a497baa9b8a6b876b875a8a3b7b3a7a986a68587ba65b965b8b5a8b3a8) = box12077_0_gram35_run0 :=
  box12077_0_gram35_run0_eq

def box12077_0_gram35 : Tree 12 := .close 25 0x204142314031213032104297219774a643a6729591a497baa9b8a6b876b875a8a3b7b3a7a986a68587ba65b965b8b5a8b3a8
private theorem box12077_0_gram35_checked : box12077_0_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box12077_0_gram35_run (by decide +kernel)

private def box12077_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram34_right.bind (run row12077Orientation.signs 32 0xa32121303210a1b8a3b7b3a7b1a781a721977295a2858265b1a491a4a19487a3917297bab4a9a9b865b875a8b3a8a3b7b3a7a98682957295a68587ba65b997b8a6b895b8b5a875a8b3a8a38787a3))).map Grid.toRows)
private def box12077_0_gram36_run0 : Option (Grid 12) := box12077_0_gram36_run0Rows.map Grid.ofRows
private theorem box12077_0_gram36_run0_eq : (box12077_0_gram34_right.bind (run row12077Orientation.signs 32 0xa32121303210a1b8a3b7b3a7b1a781a721977295a2858265b1a491a4a19487a3917297bab4a9a9b865b875a8b3a8a3b7b3a7a98682957295a68587ba65b997b8a6b895b8b5a875a8b3a8a38787a3)) = box12077_0_gram36_run0 := by decide +kernel

private def box12077_0_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram36_run0.bind (run row12077Orientation.signs 7 0xa32121303210a1b8a3b7b3a7b1a7))).map Grid.toRows)
private def box12077_0_gram36_run32 : Option (Grid 12) := box12077_0_gram36_run32Rows.map Grid.ofRows
private theorem box12077_0_gram36_run32_eq : (box12077_0_gram36_run0.bind (run row12077Orientation.signs 7 0xa32121303210a1b8a3b7b3a7b1a7)) = box12077_0_gram36_run32 := by decide +kernel

private theorem box12077_0_gram36_run : box12077_0_gram34_right.bind (run row12077Orientation.signs 39 0xa32121303210a1b8a3b7b3a7b1a781a721977295a2858265b1a491a4a19487a3917297bab4a9a9b865b875a8b3a8a3b7b3a7a98682957295a68587ba65b997b8a6b895b8b5a875a8b3a8a38787a3) = box12077_0_gram36_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0xa32121303210a1b8a3b7b3a7b1a781a721977295a2858265b1a491a4a19487a3917297bab4a9a9b865b875a8b3a8a3b7b3a7a98682957295a68587ba65b997b8a6b895b8b5a875a8b3a8a38787a3 box12077_0_gram36_run0_eq (box12077_0_gram36_run32_eq)

def box12077_0_gram36 : Tree 12 := .close 39 0xa32121303210a1b8a3b7b3a7b1a781a721977295a2858265b1a491a4a19487a3917297bab4a9a9b865b875a8b3a8a3b7b3a7a98682957295a68587ba65b997b8a6b895b8b5a875a8b3a8a38787a3
private theorem box12077_0_gram36_checked : box12077_0_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box12077_0_gram36_run (by decide +kernel)

def box12077_0_gram34 : Tree 12 := .split 4 0xb5a775a8a38787ba 8 10 (-49337523256073) box12077_0_gram35 box12077_0_gram36
private theorem box12077_0_gram34_checked : box12077_0_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box12077_0_gram34_run box12077_0_gram34_left_eq box12077_0_gram34_right_eq box12077_0_gram35_checked box12077_0_gram36_checked

private def box12077_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram33_right.bind (run row12077Orientation.signs 31 0x20414231403121303210219792b642b643a6b286b2958295729591a497bab4a9a9b8a6b875a8a3b7a986a685826587ba65b995b8b5a8b3a8a3b7b5a7b3a7))).map Grid.toRows)
private def box12077_0_gram37_run0 : Option (Grid 12) := box12077_0_gram37_run0Rows.map Grid.ofRows
private theorem box12077_0_gram37_run0_eq : (box12077_0_gram33_right.bind (run row12077Orientation.signs 31 0x20414231403121303210219792b642b643a6b286b2958295729591a497bab4a9a9b8a6b875a8a3b7a986a685826587ba65b995b8b5a8b3a8a3b7b5a7b3a7)) = box12077_0_gram37_run0 := by decide +kernel

private theorem box12077_0_gram37_run : box12077_0_gram33_right.bind (run row12077Orientation.signs 31 0x20414231403121303210219792b642b643a6b286b2958295729591a497bab4a9a9b8a6b875a8a3b7a986a685826587ba65b995b8b5a8b3a8a3b7b5a7b3a7) = box12077_0_gram37_run0 :=
  box12077_0_gram37_run0_eq

def box12077_0_gram37 : Tree 12 := .close 31 0x20414231403121303210219792b642b643a6b286b2958295729591a497bab4a9a9b8a6b875a8a3b7a986a685826587ba65b995b8b5a8b3a8a3b7b5a7b3a7
private theorem box12077_0_gram37_checked : box12077_0_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box12077_0_gram37_run (by decide +kernel)

def box12077_0_gram33 : Tree 12 := .split 2 0x75a887ba 10 11 (-180338888924004) box12077_0_gram34 box12077_0_gram37
private theorem box12077_0_gram33_checked : box12077_0_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram32_left = true :=
  Tree.checkToFrom_split_eq box12077_0_gram33_run box12077_0_gram33_left_eq box12077_0_gram33_right_eq box12077_0_gram34_checked box12077_0_gram37_checked

private def box12077_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram32_right.bind (run row12077Orientation.signs 15 0x97b8b3a8a3b7b3a8a3b787a3b083b3a8a3b7b3a8b3a7a38787baa6b8a085))).map Grid.toRows)
private def box12077_0_gram38_run0 : Option (Grid 12) := box12077_0_gram38_run0Rows.map Grid.ofRows
private theorem box12077_0_gram38_run0_eq : (box12077_0_gram32_right.bind (run row12077Orientation.signs 15 0x97b8b3a8a3b7b3a8a3b787a3b083b3a8a3b7b3a8b3a7a38787baa6b8a085)) = box12077_0_gram38_run0 := by decide +kernel

private theorem box12077_0_gram38_run : box12077_0_gram32_right.bind (run row12077Orientation.signs 15 0x97b8b3a8a3b7b3a8a3b787a3b083b3a8a3b7b3a8b3a7a38787baa6b8a085) = box12077_0_gram38_run0 :=
  box12077_0_gram38_run0_eq

private def box12077_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram38_run0 0 0 10 11 (-180338888924004) false).map Grid.toRows)
private def box12077_0_gram38_left : Option (Grid 12) := box12077_0_gram38_leftRows.map Grid.ofRows
private theorem box12077_0_gram38_left_eq : splitChild? row12077Orientation.signs box12077_0_gram38_run0 0 0 10 11 (-180338888924004) false = box12077_0_gram38_left := by decide +kernel

private def box12077_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram38_run0 0 0 10 11 (-180338888924004) true).map Grid.toRows)
private def box12077_0_gram38_right : Option (Grid 12) := box12077_0_gram38_rightRows.map Grid.ofRows
private theorem box12077_0_gram38_right_eq : splitChild? row12077Orientation.signs box12077_0_gram38_run0 0 0 10 11 (-180338888924004) true = box12077_0_gram38_right := by decide +kernel

private def box12077_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram38_left.bind (run row12077Orientation.signs 32 0x431043a640a660a4a07470644031431074bab4a9a9b8a6b8b4a743a6a6b376b3a963403174baa6b993b863b8a3b7b4a7b3a743a6a96474baa6b9a9b8a6b863b8b3a8a9b7a3b7b4a7b3a7))).map Grid.toRows)
private def box12077_0_gram39_run0 : Option (Grid 12) := box12077_0_gram39_run0Rows.map Grid.ofRows
private theorem box12077_0_gram39_run0_eq : (box12077_0_gram38_left.bind (run row12077Orientation.signs 32 0x431043a640a660a4a07470644031431074bab4a9a9b8a6b8b4a743a6a6b376b3a963403174baa6b993b863b8a3b7b4a7b3a743a6a96474baa6b9a9b8a6b863b8b3a8a9b7a3b7b4a7b3a7)) = box12077_0_gram39_run0 := by decide +kernel

private def box12077_0_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram39_run0.bind (run row12077Orientation.signs 5 0x431043a640a660a4a074))).map Grid.toRows)
private def box12077_0_gram39_run32 : Option (Grid 12) := box12077_0_gram39_run32Rows.map Grid.ofRows
private theorem box12077_0_gram39_run32_eq : (box12077_0_gram39_run0.bind (run row12077Orientation.signs 5 0x431043a640a660a4a074)) = box12077_0_gram39_run32 := by decide +kernel

private theorem box12077_0_gram39_run : box12077_0_gram38_left.bind (run row12077Orientation.signs 37 0x431043a640a660a4a07470644031431074bab4a9a9b8a6b8b4a743a6a6b376b3a963403174baa6b993b863b8a3b7b4a7b3a743a6a96474baa6b9a9b8a6b863b8b3a8a9b7a3b7b4a7b3a7) = box12077_0_gram39_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0x431043a640a660a4a07470644031431074bab4a9a9b8a6b8b4a743a6a6b376b3a963403174baa6b993b863b8a3b7b4a7b3a743a6a96474baa6b9a9b8a6b863b8b3a8a9b7a3b7b4a7b3a7 box12077_0_gram39_run0_eq (box12077_0_gram39_run32_eq)

def box12077_0_gram39 : Tree 12 := .close 37 0x431043a640a660a4a07470644031431074bab4a9a9b8a6b8b4a743a6a6b376b3a963403174baa6b993b863b8a3b7b4a7b3a743a6a96474baa6b9a9b8a6b863b8b3a8a9b7a3b7b4a7b3a7
private theorem box12077_0_gram39_checked : box12077_0_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box12077_0_gram39_run (by decide +kernel)

private def box12077_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram38_right.bind (run row12077Orientation.signs 20 0xa074a064706476a3a063403174bab4a9a9b8a6b863b8b3a8a3b743a6a963a6b9a9b893b8a0b8b3a8))).map Grid.toRows)
private def box12077_0_gram40_run0 : Option (Grid 12) := box12077_0_gram40_run0Rows.map Grid.ofRows
private theorem box12077_0_gram40_run0_eq : (box12077_0_gram38_right.bind (run row12077Orientation.signs 20 0xa074a064706476a3a063403174bab4a9a9b8a6b863b8b3a8a3b743a6a963a6b9a9b893b8a0b8b3a8)) = box12077_0_gram40_run0 := by decide +kernel

private theorem box12077_0_gram40_run : box12077_0_gram38_right.bind (run row12077Orientation.signs 20 0xa074a064706476a3a063403174bab4a9a9b8a6b863b8b3a8a3b743a6a963a6b9a9b893b8a0b8b3a8) = box12077_0_gram40_run0 :=
  box12077_0_gram40_run0_eq

def box12077_0_gram40 : Tree 12 := .close 20 0xa074a064706476a3a063403174bab4a9a9b8a6b863b8b3a8a3b743a6a963a6b9a9b893b8a0b8b3a8
private theorem box12077_0_gram40_checked : box12077_0_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box12077_0_gram40_run (by decide +kernel)

def box12077_0_gram38 : Tree 12 := .split 15 0x97b8b3a8a3b7b3a8a3b787a3b083b3a8a3b7b3a8b3a7a38787baa6b8a085 10 11 (-180338888924004) box12077_0_gram39 box12077_0_gram40
private theorem box12077_0_gram38_checked : box12077_0_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box12077_0_gram38_run box12077_0_gram38_left_eq box12077_0_gram38_right_eq box12077_0_gram39_checked box12077_0_gram40_checked

def box12077_0_gram32 : Tree 12 := .split 0 0x0 8 10 (-37428308195352) box12077_0_gram33 box12077_0_gram38
private theorem box12077_0_gram32_checked : box12077_0_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box12077_0_gram32_run box12077_0_gram32_left_eq box12077_0_gram32_right_eq box12077_0_gram33_checked box12077_0_gram38_checked

private def box12077_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram31_right.bind (run row12077Orientation.signs 8 0x65b865b9b5a7a6b875a887baa6b9a9b8))).map Grid.toRows)
private def box12077_0_gram41_run0 : Option (Grid 12) := box12077_0_gram41_run0Rows.map Grid.ofRows
private theorem box12077_0_gram41_run0_eq : (box12077_0_gram31_right.bind (run row12077Orientation.signs 8 0x65b865b9b5a7a6b875a887baa6b9a9b8)) = box12077_0_gram41_run0 := by decide +kernel

private theorem box12077_0_gram41_run : box12077_0_gram31_right.bind (run row12077Orientation.signs 8 0x65b865b9b5a7a6b875a887baa6b9a9b8) = box12077_0_gram41_run0 :=
  box12077_0_gram41_run0_eq

private def box12077_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram41_run0 0 0 8 10 (-37428308195352) false).map Grid.toRows)
private def box12077_0_gram41_left : Option (Grid 12) := box12077_0_gram41_leftRows.map Grid.ofRows
private theorem box12077_0_gram41_left_eq : splitChild? row12077Orientation.signs box12077_0_gram41_run0 0 0 8 10 (-37428308195352) false = box12077_0_gram41_left := by decide +kernel

private def box12077_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram41_run0 0 0 8 10 (-37428308195352) true).map Grid.toRows)
private def box12077_0_gram41_right : Option (Grid 12) := box12077_0_gram41_rightRows.map Grid.ofRows
private theorem box12077_0_gram41_right_eq : splitChild? row12077Orientation.signs box12077_0_gram41_run0 0 0 8 10 (-37428308195352) true = box12077_0_gram41_right := by decide +kernel

private def box12077_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram41_left.bind (run row12077Orientation.signs 32 0xa064a06340634361403161304320a0b860b863a8a3b742b643a6b286b295ba85b085608582655062a052b5a865a8b3a863a860a8a3b7b586b4a9a9b8a6b865a8b3a8a38787a6a286a685a083))).map Grid.toRows)
private def box12077_0_gram42_run0 : Option (Grid 12) := box12077_0_gram42_run0Rows.map Grid.ofRows
private theorem box12077_0_gram42_run0_eq : (box12077_0_gram41_left.bind (run row12077Orientation.signs 32 0xa064a06340634361403161304320a0b860b863a8a3b742b643a6b286b295ba85b085608582655062a052b5a865a8b3a863a860a8a3b7b586b4a9a9b8a6b865a8b3a8a38787a6a286a685a083)) = box12077_0_gram42_run0 := by decide +kernel

private def box12077_0_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram42_run0.bind (run row12077Orientation.signs 6 0xa064a0634063436140316130))).map Grid.toRows)
private def box12077_0_gram42_run32 : Option (Grid 12) := box12077_0_gram42_run32Rows.map Grid.ofRows
private theorem box12077_0_gram42_run32_eq : (box12077_0_gram42_run0.bind (run row12077Orientation.signs 6 0xa064a0634063436140316130)) = box12077_0_gram42_run32 := by decide +kernel

private theorem box12077_0_gram42_run : box12077_0_gram41_left.bind (run row12077Orientation.signs 38 0xa064a06340634361403161304320a0b860b863a8a3b742b643a6b286b295ba85b085608582655062a052b5a865a8b3a863a860a8a3b7b586b4a9a9b8a6b865a8b3a8a38787a6a286a685a083) = box12077_0_gram42_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0xa064a06340634361403161304320a0b860b863a8a3b742b643a6b286b295ba85b085608582655062a052b5a865a8b3a863a860a8a3b7b586b4a9a9b8a6b865a8b3a8a38787a6a286a685a083 box12077_0_gram42_run0_eq (box12077_0_gram42_run32_eq)

def box12077_0_gram42 : Tree 12 := .close 38 0xa064a06340634361403161304320a0b860b863a8a3b742b643a6b286b295ba85b085608582655062a052b5a865a8b3a863a860a8a3b7b586b4a9a9b8a6b865a8b3a8a38787a6a286a685a083
private theorem box12077_0_gram42_checked : box12077_0_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram41_left = true :=
  Tree.checkToFrom_close_eq box12077_0_gram42_run (by decide +kernel)

private def box12077_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram41_right.bind (run row12077Orientation.signs 22 0x40314310409890b643a6b085608550626032326065b863a860a8a3b7b5a784a6a6b875a8b3a8a387a085a083))).map Grid.toRows)
private def box12077_0_gram43_run0 : Option (Grid 12) := box12077_0_gram43_run0Rows.map Grid.ofRows
private theorem box12077_0_gram43_run0_eq : (box12077_0_gram41_right.bind (run row12077Orientation.signs 22 0x40314310409890b643a6b085608550626032326065b863a860a8a3b7b5a784a6a6b875a8b3a8a387a085a083)) = box12077_0_gram43_run0 := by decide +kernel

private theorem box12077_0_gram43_run : box12077_0_gram41_right.bind (run row12077Orientation.signs 22 0x40314310409890b643a6b085608550626032326065b863a860a8a3b7b5a784a6a6b875a8b3a8a387a085a083) = box12077_0_gram43_run0 :=
  box12077_0_gram43_run0_eq

def box12077_0_gram43 : Tree 12 := .close 22 0x40314310409890b643a6b085608550626032326065b863a860a8a3b7b5a784a6a6b875a8b3a8a387a085a083
private theorem box12077_0_gram43_checked : box12077_0_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram41_right = true :=
  Tree.checkToFrom_close_eq box12077_0_gram43_run (by decide +kernel)

def box12077_0_gram41 : Tree 12 := .split 8 0x65b865b9b5a7a6b875a887baa6b9a9b8 8 10 (-37428308195352) box12077_0_gram42 box12077_0_gram43
private theorem box12077_0_gram41_checked : box12077_0_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram31_right = true :=
  Tree.checkToFrom_split_eq box12077_0_gram41_run box12077_0_gram41_left_eq box12077_0_gram41_right_eq box12077_0_gram42_checked box12077_0_gram43_checked

def box12077_0_gram31 : Tree 12 := .split 0 0x0 10 11 (-156520458802562) box12077_0_gram32 box12077_0_gram41
private theorem box12077_0_gram31_checked : box12077_0_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box12077_0_gram31_run box12077_0_gram31_left_eq box12077_0_gram31_right_eq box12077_0_gram32_checked box12077_0_gram41_checked

def box12077_0_gram15 : Tree 12 := .split 0 0x0 8 10 (-61246738316794) box12077_0_gram16 box12077_0_gram31
private theorem box12077_0_gram15_checked : box12077_0_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box12077_0_gram15_run box12077_0_gram15_left_eq box12077_0_gram15_right_eq box12077_0_gram16_checked box12077_0_gram31_checked

private theorem box12077_0_gram44_run : box12077_0_gram14_right.bind (run row12077Orientation.signs 0 0x0) = box12077_0_gram14_right :=
  run_from_zero row12077Orientation.signs 0 box12077_0_gram14_right

private def box12077_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram14_right 0 0 8 10 (-61246738316794) false).map Grid.toRows)
private def box12077_0_gram44_left : Option (Grid 12) := box12077_0_gram44_leftRows.map Grid.ofRows
private theorem box12077_0_gram44_left_eq : splitChild? row12077Orientation.signs box12077_0_gram14_right 0 0 8 10 (-61246738316794) false = box12077_0_gram44_left := by decide +kernel

private def box12077_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram14_right 0 0 8 10 (-61246738316794) true).map Grid.toRows)
private def box12077_0_gram44_right : Option (Grid 12) := box12077_0_gram44_rightRows.map Grid.ofRows
private theorem box12077_0_gram44_right_eq : splitChild? row12077Orientation.signs box12077_0_gram14_right 0 0 8 10 (-61246738316794) true = box12077_0_gram44_right := by decide +kernel

private def box12077_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram44_left.bind (run row12077Orientation.signs 6 0xba86a685a6b9a9b865b8b5a8))).map Grid.toRows)
private def box12077_0_gram45_run0 : Option (Grid 12) := box12077_0_gram45_run0Rows.map Grid.ofRows
private theorem box12077_0_gram45_run0_eq : (box12077_0_gram44_left.bind (run row12077Orientation.signs 6 0xba86a685a6b9a9b865b8b5a8)) = box12077_0_gram45_run0 := by decide +kernel

private theorem box12077_0_gram45_run : box12077_0_gram44_left.bind (run row12077Orientation.signs 6 0xba86a685a6b9a9b865b8b5a8) = box12077_0_gram45_run0 :=
  box12077_0_gram45_run0_eq

def box12077_0_gram45 : Tree 12 := .close 6 0xba86a685a6b9a9b865b8b5a8
private theorem box12077_0_gram45_checked : box12077_0_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box12077_0_gram45_run (by decide +kernel)

private def box12077_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram44_right.bind (run row12077Orientation.signs 13 0x90b8b0a8a083a376a6b8a6b9a9b8a0b875a8b0a8a685a085a083))).map Grid.toRows)
private def box12077_0_gram46_run0 : Option (Grid 12) := box12077_0_gram46_run0Rows.map Grid.ofRows
private theorem box12077_0_gram46_run0_eq : (box12077_0_gram44_right.bind (run row12077Orientation.signs 13 0x90b8b0a8a083a376a6b8a6b9a9b8a0b875a8b0a8a685a085a083)) = box12077_0_gram46_run0 := by decide +kernel

private theorem box12077_0_gram46_run : box12077_0_gram44_right.bind (run row12077Orientation.signs 13 0x90b8b0a8a083a376a6b8a6b9a9b8a0b875a8b0a8a685a085a083) = box12077_0_gram46_run0 :=
  box12077_0_gram46_run0_eq

private def box12077_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram46_run0 0 0 10 11 (-61246738316794) false).map Grid.toRows)
private def box12077_0_gram46_left : Option (Grid 12) := box12077_0_gram46_leftRows.map Grid.ofRows
private theorem box12077_0_gram46_left_eq : splitChild? row12077Orientation.signs box12077_0_gram46_run0 0 0 10 11 (-61246738316794) false = box12077_0_gram46_left := by decide +kernel

private def box12077_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_0_gram46_run0 0 0 10 11 (-61246738316794) true).map Grid.toRows)
private def box12077_0_gram46_right : Option (Grid 12) := box12077_0_gram46_rightRows.map Grid.ofRows
private theorem box12077_0_gram46_right_eq : splitChild? row12077Orientation.signs box12077_0_gram46_run0 0 0 10 11 (-61246738316794) true = box12077_0_gram46_right := by decide +kernel

private def box12077_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram46_left.bind (run row12077Orientation.signs 32 0x90b6908690545092603240313260431054ba609890b6b0969054605440314310409590a440314310b49540954065506254ba65b890b6b586b4956032326065b9b5a754ba75a860a8548687ba84bab4a9a9b8a6b8b5a7))).map Grid.toRows)
private def box12077_0_gram47_run0 : Option (Grid 12) := box12077_0_gram47_run0Rows.map Grid.ofRows
private theorem box12077_0_gram47_run0_eq : (box12077_0_gram46_left.bind (run row12077Orientation.signs 32 0x90b6908690545092603240313260431054ba609890b6b0969054605440314310409590a440314310b49540954065506254ba65b890b6b586b4956032326065b9b5a754ba75a860a8548687ba84bab4a9a9b8a6b8b5a7)) = box12077_0_gram47_run0 := by decide +kernel

private def box12077_0_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram47_run0.bind (run row12077Orientation.signs 11 0x90b6908690545092603240313260431054ba609890b6))).map Grid.toRows)
private def box12077_0_gram47_run32 : Option (Grid 12) := box12077_0_gram47_run32Rows.map Grid.ofRows
private theorem box12077_0_gram47_run32_eq : (box12077_0_gram47_run0.bind (run row12077Orientation.signs 11 0x90b6908690545092603240313260431054ba609890b6)) = box12077_0_gram47_run32 := by decide +kernel

private theorem box12077_0_gram47_run : box12077_0_gram46_left.bind (run row12077Orientation.signs 43 0x90b6908690545092603240313260431054ba609890b6b0969054605440314310409590a440314310b49540954065506254ba65b890b6b586b4956032326065b9b5a754ba75a860a8548687ba84bab4a9a9b8a6b8b5a7) = box12077_0_gram47_run32 :=
  run_from_eq row12077Orientation.signs 32 11 0x90b6908690545092603240313260431054ba609890b6b0969054605440314310409590a440314310b49540954065506254ba65b890b6b586b4956032326065b9b5a754ba75a860a8548687ba84bab4a9a9b8a6b8b5a7 box12077_0_gram47_run0_eq (box12077_0_gram47_run32_eq)

def box12077_0_gram47 : Tree 12 := .close 43 0x90b6908690545092603240313260431054ba609890b6b0969054605440314310409590a440314310b49540954065506254ba65b890b6b586b4956032326065b9b5a754ba75a860a8548687ba84bab4a9a9b8a6b8b5a7
private theorem box12077_0_gram47_checked : box12077_0_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box12077_0_gram47_run (by decide +kernel)

private def box12077_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_0_gram46_right.bind (run row12077Orientation.signs 28 0x908690a460a2a062a952a6524031431060b8b0a8409890b6a28690a4a083a263326060b865a860a8a376a38084bab4a9a9b8a6b8a0b8b0a8))).map Grid.toRows)
private def box12077_0_gram48_run0 : Option (Grid 12) := box12077_0_gram48_run0Rows.map Grid.ofRows
private theorem box12077_0_gram48_run0_eq : (box12077_0_gram46_right.bind (run row12077Orientation.signs 28 0x908690a460a2a062a952a6524031431060b8b0a8409890b6a28690a4a083a263326060b865a860a8a376a38084bab4a9a9b8a6b8a0b8b0a8)) = box12077_0_gram48_run0 := by decide +kernel

private theorem box12077_0_gram48_run : box12077_0_gram46_right.bind (run row12077Orientation.signs 28 0x908690a460a2a062a952a6524031431060b8b0a8409890b6a28690a4a083a263326060b865a860a8a376a38084bab4a9a9b8a6b8a0b8b0a8) = box12077_0_gram48_run0 :=
  box12077_0_gram48_run0_eq

def box12077_0_gram48 : Tree 12 := .close 28 0x908690a460a2a062a952a6524031431060b8b0a8409890b6a28690a4a083a263326060b865a860a8a376a38084bab4a9a9b8a6b8a0b8b0a8
private theorem box12077_0_gram48_checked : box12077_0_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box12077_0_gram48_run (by decide +kernel)

def box12077_0_gram46 : Tree 12 := .split 13 0x90b8b0a8a083a376a6b8a6b9a9b8a0b875a8b0a8a685a085a083 10 11 (-61246738316794) box12077_0_gram47 box12077_0_gram48
private theorem box12077_0_gram46_checked : box12077_0_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram44_right = true :=
  Tree.checkToFrom_split_eq box12077_0_gram46_run box12077_0_gram46_left_eq box12077_0_gram46_right_eq box12077_0_gram47_checked box12077_0_gram48_checked

def box12077_0_gram44 : Tree 12 := .split 0 0x0 8 10 (-61246738316794) box12077_0_gram45 box12077_0_gram46
private theorem box12077_0_gram44_checked : box12077_0_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box12077_0_gram44_run box12077_0_gram44_left_eq box12077_0_gram44_right_eq box12077_0_gram45_checked box12077_0_gram46_checked

def box12077_0_gram14 : Tree 12 := .split 0 0x0 10 11 (-108883598559678) box12077_0_gram15 box12077_0_gram44
theorem box12077_0_gram14_checked : box12077_0_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_0_gram14_run box12077_0_gram14_left_eq box12077_0_gram14_right_eq box12077_0_gram15_checked box12077_0_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
