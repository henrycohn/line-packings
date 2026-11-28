module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box03.Bounds

/-! # Gram checks for row 12077 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_3_gram14_run : box12077_3_gram0_right.bind (run row12077Orientation.signs 0 0x0) = box12077_3_gram0_right :=
  run_from_zero row12077Orientation.signs 0 box12077_3_gram0_right

private def box12077_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram0_right 0 0 10 11 (-111046945961444) false).map Grid.toRows)
private def box12077_3_gram14_left : Option (Grid 12) := box12077_3_gram14_leftRows.map Grid.ofRows
private theorem box12077_3_gram14_left_eq : splitChild? row12077Orientation.signs box12077_3_gram0_right 0 0 10 11 (-111046945961444) false = box12077_3_gram14_left := by decide +kernel

private def box12077_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram0_right 0 0 10 11 (-111046945961444) true).map Grid.toRows)
private def box12077_3_gram14_right : Option (Grid 12) := box12077_3_gram14_rightRows.map Grid.ofRows
private theorem box12077_3_gram14_right_eq : splitChild? row12077Orientation.signs box12077_3_gram0_right 0 0 10 11 (-111046945961444) true = box12077_3_gram14_right := by decide +kernel

private theorem box12077_3_gram15_run : box12077_3_gram14_left.bind (run row12077Orientation.signs 0 0x0) = box12077_3_gram14_left :=
  run_from_zero row12077Orientation.signs 0 box12077_3_gram14_left

private def box12077_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram14_left 0 0 8 10 (-63937605559043) false).map Grid.toRows)
private def box12077_3_gram15_left : Option (Grid 12) := box12077_3_gram15_leftRows.map Grid.ofRows
private theorem box12077_3_gram15_left_eq : splitChild? row12077Orientation.signs box12077_3_gram14_left 0 0 8 10 (-63937605559043) false = box12077_3_gram15_left := by decide +kernel

private def box12077_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram14_left 0 0 8 10 (-63937605559043) true).map Grid.toRows)
private def box12077_3_gram15_right : Option (Grid 12) := box12077_3_gram15_rightRows.map Grid.ofRows
private theorem box12077_3_gram15_right_eq : splitChild? row12077Orientation.signs box12077_3_gram14_left 0 0 8 10 (-63937605559043) true = box12077_3_gram15_right := by decide +kernel

private def box12077_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram15_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_3_gram16_run0 : Option (Grid 12) := box12077_3_gram16_run0Rows.map Grid.ofRows
private theorem box12077_3_gram16_run0_eq : (box12077_3_gram15_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_3_gram16_run0 := by decide +kernel

private theorem box12077_3_gram16_run : box12077_3_gram15_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_3_gram16_run0 :=
  box12077_3_gram16_run0_eq

private def box12077_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram16_run0 0 0 10 11 (-158156286363845) false).map Grid.toRows)
private def box12077_3_gram16_left : Option (Grid 12) := box12077_3_gram16_leftRows.map Grid.ofRows
private theorem box12077_3_gram16_left_eq : splitChild? row12077Orientation.signs box12077_3_gram16_run0 0 0 10 11 (-158156286363845) false = box12077_3_gram16_left := by decide +kernel

private def box12077_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram16_run0 0 0 10 11 (-158156286363845) true).map Grid.toRows)
private def box12077_3_gram16_right : Option (Grid 12) := box12077_3_gram16_rightRows.map Grid.ofRows
private theorem box12077_3_gram16_right_eq : splitChild? row12077Orientation.signs box12077_3_gram16_run0 0 0 10 11 (-158156286363845) true = box12077_3_gram16_right := by decide +kernel

private def box12077_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram16_left.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b7))).map Grid.toRows)
private def box12077_3_gram17_run0 : Option (Grid 12) := box12077_3_gram17_run0Rows.map Grid.ofRows
private theorem box12077_3_gram17_run0_eq : (box12077_3_gram16_left.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b7)) = box12077_3_gram17_run0 := by decide +kernel

private theorem box12077_3_gram17_run : box12077_3_gram16_left.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b7) = box12077_3_gram17_run0 :=
  box12077_3_gram17_run0_eq

private def box12077_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram17_run0 0 0 8 10 (-87492275760244) false).map Grid.toRows)
private def box12077_3_gram17_left : Option (Grid 12) := box12077_3_gram17_leftRows.map Grid.ofRows
private theorem box12077_3_gram17_left_eq : splitChild? row12077Orientation.signs box12077_3_gram17_run0 0 0 8 10 (-87492275760244) false = box12077_3_gram17_left := by decide +kernel

private def box12077_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram17_run0 0 0 8 10 (-87492275760244) true).map Grid.toRows)
private def box12077_3_gram17_right : Option (Grid 12) := box12077_3_gram17_rightRows.map Grid.ofRows
private theorem box12077_3_gram17_right_eq : splitChild? row12077Orientation.signs box12077_3_gram17_run0 0 0 8 10 (-87492275760244) true = box12077_3_gram17_right := by decide +kernel

private def box12077_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram17_left.bind (run row12077Orientation.signs 2 0xa6b8a285))).map Grid.toRows)
private def box12077_3_gram18_run0 : Option (Grid 12) := box12077_3_gram18_run0Rows.map Grid.ofRows
private theorem box12077_3_gram18_run0_eq : (box12077_3_gram17_left.bind (run row12077Orientation.signs 2 0xa6b8a285)) = box12077_3_gram18_run0 := by decide +kernel

private theorem box12077_3_gram18_run : box12077_3_gram17_left.bind (run row12077Orientation.signs 2 0xa6b8a285) = box12077_3_gram18_run0 :=
  box12077_3_gram18_run0_eq

private def box12077_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram18_run0 0 0 10 11 (-181710956565045) false).map Grid.toRows)
private def box12077_3_gram18_left : Option (Grid 12) := box12077_3_gram18_leftRows.map Grid.ofRows
private theorem box12077_3_gram18_left_eq : splitChild? row12077Orientation.signs box12077_3_gram18_run0 0 0 10 11 (-181710956565045) false = box12077_3_gram18_left := by decide +kernel

private def box12077_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram18_run0 0 0 10 11 (-181710956565045) true).map Grid.toRows)
private def box12077_3_gram18_right : Option (Grid 12) := box12077_3_gram18_rightRows.map Grid.ofRows
private theorem box12077_3_gram18_right_eq : splitChild? row12077Orientation.signs box12077_3_gram18_run0 0 0 10 11 (-181710956565045) true = box12077_3_gram18_right := by decide +kernel

private def box12077_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram18_left.bind (run row12077Orientation.signs 4 0x97baa9b8a9b784a6))).map Grid.toRows)
private def box12077_3_gram19_run0 : Option (Grid 12) := box12077_3_gram19_run0Rows.map Grid.ofRows
private theorem box12077_3_gram19_run0_eq : (box12077_3_gram18_left.bind (run row12077Orientation.signs 4 0x97baa9b8a9b784a6)) = box12077_3_gram19_run0 := by decide +kernel

private theorem box12077_3_gram19_run : box12077_3_gram18_left.bind (run row12077Orientation.signs 4 0x97baa9b8a9b784a6) = box12077_3_gram19_run0 :=
  box12077_3_gram19_run0_eq

private def box12077_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram19_run0 0 0 8 10 (-99269610860844) false).map Grid.toRows)
private def box12077_3_gram19_left : Option (Grid 12) := box12077_3_gram19_leftRows.map Grid.ofRows
private theorem box12077_3_gram19_left_eq : splitChild? row12077Orientation.signs box12077_3_gram19_run0 0 0 8 10 (-99269610860844) false = box12077_3_gram19_left := by decide +kernel

private def box12077_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram19_run0 0 0 8 10 (-99269610860844) true).map Grid.toRows)
private def box12077_3_gram19_right : Option (Grid 12) := box12077_3_gram19_rightRows.map Grid.ofRows
private theorem box12077_3_gram19_right_eq : splitChild? row12077Orientation.signs box12077_3_gram19_run0 0 0 8 10 (-99269610860844) true = box12077_3_gram19_right := by decide +kernel

private def box12077_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram19_left.bind (run row12077Orientation.signs 32 0x602121306120321061a921a9619891a7a19791a4a194608491a26032403121303210a197219743a691a4a194917272a9a6b8a3b7a19797baa6b984b9b4a9a9b8b3a8a9b7a285))).map Grid.toRows)
private def box12077_3_gram20_run0 : Option (Grid 12) := box12077_3_gram20_run0Rows.map Grid.ofRows
private theorem box12077_3_gram20_run0_eq : (box12077_3_gram19_left.bind (run row12077Orientation.signs 32 0x602121306120321061a921a9619891a7a19791a4a194608491a26032403121303210a197219743a691a4a194917272a9a6b8a3b7a19797baa6b984b9b4a9a9b8b3a8a9b7a285)) = box12077_3_gram20_run0 := by decide +kernel

private def box12077_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram20_run0.bind (run row12077Orientation.signs 3 0x602121306120))).map Grid.toRows)
private def box12077_3_gram20_run32 : Option (Grid 12) := box12077_3_gram20_run32Rows.map Grid.ofRows
private theorem box12077_3_gram20_run32_eq : (box12077_3_gram20_run0.bind (run row12077Orientation.signs 3 0x602121306120)) = box12077_3_gram20_run32 := by decide +kernel

private theorem box12077_3_gram20_run : box12077_3_gram19_left.bind (run row12077Orientation.signs 35 0x602121306120321061a921a9619891a7a19791a4a194608491a26032403121303210a197219743a691a4a194917272a9a6b8a3b7a19797baa6b984b9b4a9a9b8b3a8a9b7a285) = box12077_3_gram20_run32 :=
  run_from_eq row12077Orientation.signs 32 3 0x602121306120321061a921a9619891a7a19791a4a194608491a26032403121303210a197219743a691a4a194917272a9a6b8a3b7a19797baa6b984b9b4a9a9b8b3a8a9b7a285 box12077_3_gram20_run0_eq (box12077_3_gram20_run32_eq)

def box12077_3_gram20 : Tree 12 := .close 35 0x602121306120321061a921a9619891a7a19791a4a194608491a26032403121303210a197219743a691a4a194917272a9a6b8a3b7a19797baa6b984b9b4a9a9b8b3a8a9b7a285
private theorem box12077_3_gram20_checked : box12077_3_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram20_run (by decide +kernel)

private def box12077_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram19_right.bind (run row12077Orientation.signs 32 0xa1b7b1a7b1a6b194a194617461a261302130321091a7a194608491a260324031213032102197a285a1949172213072a943a682a672953260a6b876b875a8608497ba87ba74baa6b984b9b4a9a9b8a9b7))).map Grid.toRows)
private def box12077_3_gram21_run0 : Option (Grid 12) := box12077_3_gram21_run0Rows.map Grid.ofRows
private theorem box12077_3_gram21_run0_eq : (box12077_3_gram19_right.bind (run row12077Orientation.signs 32 0xa1b7b1a7b1a6b194a194617461a261302130321091a7a194608491a260324031213032102197a285a1949172213072a943a682a672953260a6b876b875a8608497ba87ba74baa6b984b9b4a9a9b8a9b7)) = box12077_3_gram21_run0 := by decide +kernel

private def box12077_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram21_run0.bind (run row12077Orientation.signs 8 0xa1b7b1a7b1a6b194a194617461a26130))).map Grid.toRows)
private def box12077_3_gram21_run32 : Option (Grid 12) := box12077_3_gram21_run32Rows.map Grid.ofRows
private theorem box12077_3_gram21_run32_eq : (box12077_3_gram21_run0.bind (run row12077Orientation.signs 8 0xa1b7b1a7b1a6b194a194617461a26130)) = box12077_3_gram21_run32 := by decide +kernel

private theorem box12077_3_gram21_run : box12077_3_gram19_right.bind (run row12077Orientation.signs 40 0xa1b7b1a7b1a6b194a194617461a261302130321091a7a194608491a260324031213032102197a285a1949172213072a943a682a672953260a6b876b875a8608497ba87ba74baa6b984b9b4a9a9b8a9b7) = box12077_3_gram21_run32 :=
  run_from_eq row12077Orientation.signs 32 8 0xa1b7b1a7b1a6b194a194617461a261302130321091a7a194608491a260324031213032102197a285a1949172213072a943a682a672953260a6b876b875a8608497ba87ba74baa6b984b9b4a9a9b8a9b7 box12077_3_gram21_run0_eq (box12077_3_gram21_run32_eq)

def box12077_3_gram21 : Tree 12 := .close 40 0xa1b7b1a7b1a6b194a194617461a261302130321091a7a194608491a260324031213032102197a285a1949172213072a943a682a672953260a6b876b875a8608497ba87ba74baa6b984b9b4a9a9b8a9b7
private theorem box12077_3_gram21_checked : box12077_3_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram21_run (by decide +kernel)

def box12077_3_gram19 : Tree 12 := .split 4 0x97baa9b8a9b784a6 8 10 (-99269610860844) box12077_3_gram20 box12077_3_gram21
private theorem box12077_3_gram19_checked : box12077_3_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram19_run box12077_3_gram19_left_eq box12077_3_gram19_right_eq box12077_3_gram20_checked box12077_3_gram21_checked

private def box12077_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram18_right.bind (run row12077Orientation.signs 32 0xa08787a580a5a08587a37583a073539270925092a38293829082a362321072a990b8219792b682b6b28690b5b29582957295a285b08550622130321072a995b865b8b5a8219792b6b586b28660847064403172a965a884a643a682a6a685a2856582a3b7b3a782a6a6b876b875a897ba87ba74baa6b9a9b8))).map Grid.toRows)
private def box12077_3_gram22_run0 : Option (Grid 12) := box12077_3_gram22_run0Rows.map Grid.ofRows
private theorem box12077_3_gram22_run0_eq : (box12077_3_gram18_right.bind (run row12077Orientation.signs 32 0xa08787a580a5a08587a37583a073539270925092a38293829082a362321072a990b8219792b682b6b28690b5b29582957295a285b08550622130321072a995b865b8b5a8219792b6b586b28660847064403172a965a884a643a682a6a685a2856582a3b7b3a782a6a6b876b875a897ba87ba74baa6b9a9b8)) = box12077_3_gram22_run0 := by decide +kernel

private def box12077_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram22_run0.bind (run row12077Orientation.signs 28 0xa08787a580a5a08587a37583a073539270925092a38293829082a362321072a990b8219792b682b6b28690b5b29582957295a285b0855062))).map Grid.toRows)
private def box12077_3_gram22_run32 : Option (Grid 12) := box12077_3_gram22_run32Rows.map Grid.ofRows
private theorem box12077_3_gram22_run32_eq : (box12077_3_gram22_run0.bind (run row12077Orientation.signs 28 0xa08787a580a5a08587a37583a073539270925092a38293829082a362321072a990b8219792b682b6b28690b5b29582957295a285b0855062)) = box12077_3_gram22_run32 := by decide +kernel

private theorem box12077_3_gram22_run : box12077_3_gram18_right.bind (run row12077Orientation.signs 60 0xa08787a580a5a08587a37583a073539270925092a38293829082a362321072a990b8219792b682b6b28690b5b29582957295a285b08550622130321072a995b865b8b5a8219792b6b586b28660847064403172a965a884a643a682a6a685a2856582a3b7b3a782a6a6b876b875a897ba87ba74baa6b9a9b8) = box12077_3_gram22_run32 :=
  run_from_eq row12077Orientation.signs 32 28 0xa08787a580a5a08587a37583a073539270925092a38293829082a362321072a990b8219792b682b6b28690b5b29582957295a285b08550622130321072a995b865b8b5a8219792b6b586b28660847064403172a965a884a643a682a6a685a2856582a3b7b3a782a6a6b876b875a897ba87ba74baa6b9a9b8 box12077_3_gram22_run0_eq (box12077_3_gram22_run32_eq)

def box12077_3_gram22 : Tree 12 := .close 60 0xa08787a580a5a08587a37583a073539270925092a38293829082a362321072a990b8219792b682b6b28690b5b29582957295a285b08550622130321072a995b865b8b5a8219792b6b586b28660847064403172a965a884a643a682a6a685a2856582a3b7b3a782a6a6b876b875a897ba87ba74baa6b9a9b8
private theorem box12077_3_gram22_checked : box12077_3_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram22_run (by decide +kernel)

def box12077_3_gram18 : Tree 12 := .split 2 0xa6b8a285 10 11 (-181710956565045) box12077_3_gram19 box12077_3_gram22
private theorem box12077_3_gram18_checked : box12077_3_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram18_run box12077_3_gram18_left_eq box12077_3_gram18_right_eq box12077_3_gram19_checked box12077_3_gram22_checked

private theorem box12077_3_gram23_run : box12077_3_gram17_right.bind (run row12077Orientation.signs 0 0x0) = box12077_3_gram17_right :=
  run_from_zero row12077Orientation.signs 0 box12077_3_gram17_right

private def box12077_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram17_right 0 0 10 11 (-181710956565045) false).map Grid.toRows)
private def box12077_3_gram23_left : Option (Grid 12) := box12077_3_gram23_leftRows.map Grid.ofRows
private theorem box12077_3_gram23_left_eq : splitChild? row12077Orientation.signs box12077_3_gram17_right 0 0 10 11 (-181710956565045) false = box12077_3_gram23_left := by decide +kernel

private def box12077_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram17_right 0 0 10 11 (-181710956565045) true).map Grid.toRows)
private def box12077_3_gram23_right : Option (Grid 12) := box12077_3_gram23_rightRows.map Grid.ofRows
private theorem box12077_3_gram23_right_eq : splitChild? row12077Orientation.signs box12077_3_gram17_right 0 0 10 11 (-181710956565045) true = box12077_3_gram23_right := by decide +kernel

private def box12077_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_3_gram24_run0 : Option (Grid 12) := box12077_3_gram24_run0Rows.map Grid.ofRows
private theorem box12077_3_gram24_run0_eq : (box12077_3_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_3_gram24_run0 := by decide +kernel

private theorem box12077_3_gram24_run : box12077_3_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_3_gram24_run0 :=
  box12077_3_gram24_run0_eq

private def box12077_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram24_run0 0 0 8 10 (-75714940659644) false).map Grid.toRows)
private def box12077_3_gram24_left : Option (Grid 12) := box12077_3_gram24_leftRows.map Grid.ofRows
private theorem box12077_3_gram24_left_eq : splitChild? row12077Orientation.signs box12077_3_gram24_run0 0 0 8 10 (-75714940659644) false = box12077_3_gram24_left := by decide +kernel

private def box12077_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram24_run0 0 0 8 10 (-75714940659644) true).map Grid.toRows)
private def box12077_3_gram24_right : Option (Grid 12) := box12077_3_gram24_rightRows.map Grid.ofRows
private theorem box12077_3_gram24_right_eq : splitChild? row12077Orientation.signs box12077_3_gram24_run0 0 0 8 10 (-75714940659644) true = box12077_3_gram24_right := by decide +kernel

private def box12077_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram24_left.bind (run row12077Orientation.signs 1 0x76b8))).map Grid.toRows)
private def box12077_3_gram25_run0 : Option (Grid 12) := box12077_3_gram25_run0Rows.map Grid.ofRows
private theorem box12077_3_gram25_run0_eq : (box12077_3_gram24_left.bind (run row12077Orientation.signs 1 0x76b8)) = box12077_3_gram25_run0 := by decide +kernel

private theorem box12077_3_gram25_run : box12077_3_gram24_left.bind (run row12077Orientation.signs 1 0x76b8) = box12077_3_gram25_run0 :=
  box12077_3_gram25_run0_eq

private def box12077_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram25_run0 0 0 10 11 (-193488291665645) false).map Grid.toRows)
private def box12077_3_gram25_left : Option (Grid 12) := box12077_3_gram25_leftRows.map Grid.ofRows
private theorem box12077_3_gram25_left_eq : splitChild? row12077Orientation.signs box12077_3_gram25_run0 0 0 10 11 (-193488291665645) false = box12077_3_gram25_left := by decide +kernel

private def box12077_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram25_run0 0 0 10 11 (-193488291665645) true).map Grid.toRows)
private def box12077_3_gram25_right : Option (Grid 12) := box12077_3_gram25_rightRows.map Grid.ofRows
private theorem box12077_3_gram25_right_eq : splitChild? row12077Orientation.signs box12077_3_gram25_run0 0 0 10 11 (-193488291665645) true = box12077_3_gram25_right := by decide +kernel

private def box12077_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram25_left.bind (run row12077Orientation.signs 8 0x61949174617497ba74ba64b9b4a9a9b8))).map Grid.toRows)
private def box12077_3_gram26_run0 : Option (Grid 12) := box12077_3_gram26_run0Rows.map Grid.ofRows
private theorem box12077_3_gram26_run0_eq : (box12077_3_gram25_left.bind (run row12077Orientation.signs 8 0x61949174617497ba74ba64b9b4a9a9b8)) = box12077_3_gram26_run0 := by decide +kernel

private theorem box12077_3_gram26_run : box12077_3_gram25_left.bind (run row12077Orientation.signs 8 0x61949174617497ba74ba64b9b4a9a9b8) = box12077_3_gram26_run0 :=
  box12077_3_gram26_run0_eq

def box12077_3_gram26 : Tree 12 := .close 8 0x61949174617497ba74ba64b9b4a9a9b8
private theorem box12077_3_gram26_checked : box12077_3_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram26_run (by decide +kernel)

private def box12077_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram25_right.bind (run row12077Orientation.signs 7 0x61949174617497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_3_gram27_run0 : Option (Grid 12) := box12077_3_gram27_run0Rows.map Grid.ofRows
private theorem box12077_3_gram27_run0_eq : (box12077_3_gram25_right.bind (run row12077Orientation.signs 7 0x61949174617497ba74bab4a9a9b8)) = box12077_3_gram27_run0 := by decide +kernel

private theorem box12077_3_gram27_run : box12077_3_gram25_right.bind (run row12077Orientation.signs 7 0x61949174617497ba74bab4a9a9b8) = box12077_3_gram27_run0 :=
  box12077_3_gram27_run0_eq

def box12077_3_gram27 : Tree 12 := .close 7 0x61949174617497ba74bab4a9a9b8
private theorem box12077_3_gram27_checked : box12077_3_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram27_run (by decide +kernel)

def box12077_3_gram25 : Tree 12 := .split 1 0x76b8 10 11 (-193488291665645) box12077_3_gram26 box12077_3_gram27
private theorem box12077_3_gram25_checked : box12077_3_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram25_run box12077_3_gram25_left_eq box12077_3_gram25_right_eq box12077_3_gram26_checked box12077_3_gram27_checked

private def box12077_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram24_right.bind (run row12077Orientation.signs 28 0xb1a7b1a6a194719491a761a774a6b1a4a19491722130321076a82197729521303210a6b875a82197729591a497ba87baa6b9b4a9a9b875a8))).map Grid.toRows)
private def box12077_3_gram28_run0 : Option (Grid 12) := box12077_3_gram28_run0Rows.map Grid.ofRows
private theorem box12077_3_gram28_run0_eq : (box12077_3_gram24_right.bind (run row12077Orientation.signs 28 0xb1a7b1a6a194719491a761a774a6b1a4a19491722130321076a82197729521303210a6b875a82197729591a497ba87baa6b9b4a9a9b875a8)) = box12077_3_gram28_run0 := by decide +kernel

private theorem box12077_3_gram28_run : box12077_3_gram24_right.bind (run row12077Orientation.signs 28 0xb1a7b1a6a194719491a761a774a6b1a4a19491722130321076a82197729521303210a6b875a82197729591a497ba87baa6b9b4a9a9b875a8) = box12077_3_gram28_run0 :=
  box12077_3_gram28_run0_eq

def box12077_3_gram28 : Tree 12 := .close 28 0xb1a7b1a6a194719491a761a774a6b1a4a19491722130321076a82197729521303210a6b875a82197729591a497ba87baa6b9b4a9a9b875a8
private theorem box12077_3_gram28_checked : box12077_3_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram28_run (by decide +kernel)

def box12077_3_gram24 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-75714940659644) box12077_3_gram25 box12077_3_gram28
private theorem box12077_3_gram24_checked : box12077_3_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram24_run box12077_3_gram24_left_eq box12077_3_gram24_right_eq box12077_3_gram25_checked box12077_3_gram28_checked

private def box12077_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram23_right.bind (run row12077Orientation.signs 7 0xb5a775a8a6b876b887baa6b9a9b8))).map Grid.toRows)
private def box12077_3_gram29_run0 : Option (Grid 12) := box12077_3_gram29_run0Rows.map Grid.ofRows
private theorem box12077_3_gram29_run0_eq : (box12077_3_gram23_right.bind (run row12077Orientation.signs 7 0xb5a775a8a6b876b887baa6b9a9b8)) = box12077_3_gram29_run0 := by decide +kernel

private theorem box12077_3_gram29_run : box12077_3_gram23_right.bind (run row12077Orientation.signs 7 0xb5a775a8a6b876b887baa6b9a9b8) = box12077_3_gram29_run0 :=
  box12077_3_gram29_run0_eq

private def box12077_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram29_run0 0 0 8 10 (-75714940659644) false).map Grid.toRows)
private def box12077_3_gram29_left : Option (Grid 12) := box12077_3_gram29_leftRows.map Grid.ofRows
private theorem box12077_3_gram29_left_eq : splitChild? row12077Orientation.signs box12077_3_gram29_run0 0 0 8 10 (-75714940659644) false = box12077_3_gram29_left := by decide +kernel

private def box12077_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram29_run0 0 0 8 10 (-75714940659644) true).map Grid.toRows)
private def box12077_3_gram29_right : Option (Grid 12) := box12077_3_gram29_rightRows.map Grid.ofRows
private theorem box12077_3_gram29_right_eq : splitChild? row12077Orientation.signs box12077_3_gram29_run0 0 0 8 10 (-75714940659644) true = box12077_3_gram29_right := by decide +kernel

private def box12077_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram29_left.bind (run row12077Orientation.signs 22 0x312032a82197a38792b682b687a6b286b29582957295a685a28591a497ba87ba75ba65b9a9b8a6b895b8b5a8))).map Grid.toRows)
private def box12077_3_gram30_run0 : Option (Grid 12) := box12077_3_gram30_run0Rows.map Grid.ofRows
private theorem box12077_3_gram30_run0_eq : (box12077_3_gram29_left.bind (run row12077Orientation.signs 22 0x312032a82197a38792b682b687a6b286b29582957295a685a28591a497ba87ba75ba65b9a9b8a6b895b8b5a8)) = box12077_3_gram30_run0 := by decide +kernel

private theorem box12077_3_gram30_run : box12077_3_gram29_left.bind (run row12077Orientation.signs 22 0x312032a82197a38792b682b687a6b286b29582957295a685a28591a497ba87ba75ba65b9a9b8a6b895b8b5a8) = box12077_3_gram30_run0 :=
  box12077_3_gram30_run0_eq

def box12077_3_gram30 : Tree 12 := .close 22 0x312032a82197a38792b682b687a6b286b29582957295a685a28591a497ba87ba75ba65b9a9b8a6b895b8b5a8
private theorem box12077_3_gram30_checked : box12077_3_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram30_run (by decide +kernel)

private def box12077_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram29_right.bind (run row12077Orientation.signs 22 0x312032a8a3b7b3a7219792b682b6b286b29582957295826591a497ba65b9a9b895b8b5a875a8b3a8a38787a6))).map Grid.toRows)
private def box12077_3_gram31_run0 : Option (Grid 12) := box12077_3_gram31_run0Rows.map Grid.ofRows
private theorem box12077_3_gram31_run0_eq : (box12077_3_gram29_right.bind (run row12077Orientation.signs 22 0x312032a8a3b7b3a7219792b682b6b286b29582957295826591a497ba65b9a9b895b8b5a875a8b3a8a38787a6)) = box12077_3_gram31_run0 := by decide +kernel

private theorem box12077_3_gram31_run : box12077_3_gram29_right.bind (run row12077Orientation.signs 22 0x312032a8a3b7b3a7219792b682b6b286b29582957295826591a497ba65b9a9b895b8b5a875a8b3a8a38787a6) = box12077_3_gram31_run0 :=
  box12077_3_gram31_run0_eq

def box12077_3_gram31 : Tree 12 := .close 22 0x312032a8a3b7b3a7219792b682b6b286b29582957295826591a497ba65b9a9b895b8b5a875a8b3a8a38787a6
private theorem box12077_3_gram31_checked : box12077_3_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram31_run (by decide +kernel)

def box12077_3_gram29 : Tree 12 := .split 7 0xb5a775a8a6b876b887baa6b9a9b8 8 10 (-75714940659644) box12077_3_gram30 box12077_3_gram31
private theorem box12077_3_gram29_checked : box12077_3_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram29_run box12077_3_gram29_left_eq box12077_3_gram29_right_eq box12077_3_gram30_checked box12077_3_gram31_checked

def box12077_3_gram23 : Tree 12 := .split 0 0x0 10 11 (-181710956565045) box12077_3_gram24 box12077_3_gram29
private theorem box12077_3_gram23_checked : box12077_3_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram23_run box12077_3_gram23_left_eq box12077_3_gram23_right_eq box12077_3_gram24_checked box12077_3_gram29_checked

def box12077_3_gram17 : Tree 12 := .split 3 0xa3b7b3a7a3b7 8 10 (-87492275760244) box12077_3_gram18 box12077_3_gram23
private theorem box12077_3_gram17_checked : box12077_3_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram17_run box12077_3_gram17_left_eq box12077_3_gram17_right_eq box12077_3_gram18_checked box12077_3_gram23_checked

private def box12077_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8))).map Grid.toRows)
private def box12077_3_gram32_run0 : Option (Grid 12) := box12077_3_gram32_run0Rows.map Grid.ofRows
private theorem box12077_3_gram32_run0_eq : (box12077_3_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8)) = box12077_3_gram32_run0 := by decide +kernel

private theorem box12077_3_gram32_run : box12077_3_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8) = box12077_3_gram32_run0 :=
  box12077_3_gram32_run0_eq

private def box12077_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram32_run0 0 0 8 10 (-87492275760244) false).map Grid.toRows)
private def box12077_3_gram32_left : Option (Grid 12) := box12077_3_gram32_leftRows.map Grid.ofRows
private theorem box12077_3_gram32_left_eq : splitChild? row12077Orientation.signs box12077_3_gram32_run0 0 0 8 10 (-87492275760244) false = box12077_3_gram32_left := by decide +kernel

private def box12077_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram32_run0 0 0 8 10 (-87492275760244) true).map Grid.toRows)
private def box12077_3_gram32_right : Option (Grid 12) := box12077_3_gram32_rightRows.map Grid.ofRows
private theorem box12077_3_gram32_right_eq : splitChild? row12077Orientation.signs box12077_3_gram32_run0 0 0 8 10 (-87492275760244) true = box12077_3_gram32_right := by decide +kernel

private def box12077_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram32_left.bind (run row12077Orientation.signs 6 0xa8b6a685658282a6a685a285))).map Grid.toRows)
private def box12077_3_gram33_run0 : Option (Grid 12) := box12077_3_gram33_run0Rows.map Grid.ofRows
private theorem box12077_3_gram33_run0_eq : (box12077_3_gram32_left.bind (run row12077Orientation.signs 6 0xa8b6a685658282a6a685a285)) = box12077_3_gram33_run0 := by decide +kernel

private theorem box12077_3_gram33_run : box12077_3_gram32_left.bind (run row12077Orientation.signs 6 0xa8b6a685658282a6a685a285) = box12077_3_gram33_run0 :=
  box12077_3_gram33_run0_eq

def box12077_3_gram33 : Tree 12 := .close 6 0xa8b6a685658282a6a685a285
private theorem box12077_3_gram33_checked : box12077_3_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram33_run (by decide +kernel)

private def box12077_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram32_right.bind (run row12077Orientation.signs 32 0x312032a8a3b7219792b682b672b6b286a8b5b2958295ba8591a497ba95b8b5a8b3a872a8a3b7b58665a8b3a8a3b7ba86a986a286a376a685658287baa6b882a6a685))).map Grid.toRows)
private def box12077_3_gram34_run0 : Option (Grid 12) := box12077_3_gram34_run0Rows.map Grid.ofRows
private theorem box12077_3_gram34_run0_eq : (box12077_3_gram32_right.bind (run row12077Orientation.signs 32 0x312032a8a3b7219792b682b672b6b286a8b5b2958295ba8591a497ba95b8b5a8b3a872a8a3b7b58665a8b3a8a3b7ba86a986a286a376a685658287baa6b882a6a685)) = box12077_3_gram34_run0 := by decide +kernel

private def box12077_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram34_run0.bind (run row12077Orientation.signs 1 0x3120))).map Grid.toRows)
private def box12077_3_gram34_run32 : Option (Grid 12) := box12077_3_gram34_run32Rows.map Grid.ofRows
private theorem box12077_3_gram34_run32_eq : (box12077_3_gram34_run0.bind (run row12077Orientation.signs 1 0x3120)) = box12077_3_gram34_run32 := by decide +kernel

private theorem box12077_3_gram34_run : box12077_3_gram32_right.bind (run row12077Orientation.signs 33 0x312032a8a3b7219792b682b672b6b286a8b5b2958295ba8591a497ba95b8b5a8b3a872a8a3b7b58665a8b3a8a3b7ba86a986a286a376a685658287baa6b882a6a685) = box12077_3_gram34_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0x312032a8a3b7219792b682b672b6b286a8b5b2958295ba8591a497ba95b8b5a8b3a872a8a3b7b58665a8b3a8a3b7ba86a986a286a376a685658287baa6b882a6a685 box12077_3_gram34_run0_eq (box12077_3_gram34_run32_eq)

def box12077_3_gram34 : Tree 12 := .close 33 0x312032a8a3b7219792b682b672b6b286a8b5b2958295ba8591a497ba95b8b5a8b3a872a8a3b7b58665a8b3a8a3b7ba86a986a286a376a685658287baa6b882a6a685
private theorem box12077_3_gram34_checked : box12077_3_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram34_run (by decide +kernel)

def box12077_3_gram32 : Tree 12 := .split 3 0xa6b8a6b9a9b8 8 10 (-87492275760244) box12077_3_gram33 box12077_3_gram34
private theorem box12077_3_gram32_checked : box12077_3_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram32_run box12077_3_gram32_left_eq box12077_3_gram32_right_eq box12077_3_gram33_checked box12077_3_gram34_checked

def box12077_3_gram16 : Tree 12 := .split 1 0xa285 10 11 (-158156286363845) box12077_3_gram17 box12077_3_gram32
private theorem box12077_3_gram16_checked : box12077_3_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram16_run box12077_3_gram16_left_eq box12077_3_gram16_right_eq box12077_3_gram17_checked box12077_3_gram32_checked

private theorem box12077_3_gram35_run : box12077_3_gram15_right.bind (run row12077Orientation.signs 0 0x0) = box12077_3_gram15_right :=
  run_from_zero row12077Orientation.signs 0 box12077_3_gram15_right

private def box12077_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram15_right 0 0 10 11 (-158156286363845) false).map Grid.toRows)
private def box12077_3_gram35_left : Option (Grid 12) := box12077_3_gram35_leftRows.map Grid.ofRows
private theorem box12077_3_gram35_left_eq : splitChild? row12077Orientation.signs box12077_3_gram15_right 0 0 10 11 (-158156286363845) false = box12077_3_gram35_left := by decide +kernel

private def box12077_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram15_right 0 0 10 11 (-158156286363845) true).map Grid.toRows)
private def box12077_3_gram35_right : Option (Grid 12) := box12077_3_gram35_rightRows.map Grid.ofRows
private theorem box12077_3_gram35_right_eq : splitChild? row12077Orientation.signs box12077_3_gram15_right 0 0 10 11 (-158156286363845) true = box12077_3_gram35_right := by decide +kernel

private theorem box12077_3_gram36_run : box12077_3_gram35_left.bind (run row12077Orientation.signs 0 0x0) = box12077_3_gram35_left :=
  run_from_zero row12077Orientation.signs 0 box12077_3_gram35_left

private def box12077_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram35_left 0 0 8 10 (-40382935357843) false).map Grid.toRows)
private def box12077_3_gram36_left : Option (Grid 12) := box12077_3_gram36_leftRows.map Grid.ofRows
private theorem box12077_3_gram36_left_eq : splitChild? row12077Orientation.signs box12077_3_gram35_left 0 0 8 10 (-40382935357843) false = box12077_3_gram36_left := by decide +kernel

private def box12077_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram35_left 0 0 8 10 (-40382935357843) true).map Grid.toRows)
private def box12077_3_gram36_right : Option (Grid 12) := box12077_3_gram36_rightRows.map Grid.ofRows
private theorem box12077_3_gram36_right_eq : splitChild? row12077Orientation.signs box12077_3_gram35_left 0 0 8 10 (-40382935357843) true = box12077_3_gram36_right := by decide +kernel

private theorem box12077_3_gram37_run : box12077_3_gram36_left.bind (run row12077Orientation.signs 0 0x0) = box12077_3_gram36_left :=
  run_from_zero row12077Orientation.signs 0 box12077_3_gram36_left

private def box12077_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram36_left 0 0 10 11 (-181710956565045) false).map Grid.toRows)
private def box12077_3_gram37_left : Option (Grid 12) := box12077_3_gram37_leftRows.map Grid.ofRows
private theorem box12077_3_gram37_left_eq : splitChild? row12077Orientation.signs box12077_3_gram36_left 0 0 10 11 (-181710956565045) false = box12077_3_gram37_left := by decide +kernel

private def box12077_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram36_left 0 0 10 11 (-181710956565045) true).map Grid.toRows)
private def box12077_3_gram37_right : Option (Grid 12) := box12077_3_gram37_rightRows.map Grid.ofRows
private theorem box12077_3_gram37_right_eq : splitChild? row12077Orientation.signs box12077_3_gram36_left 0 0 10 11 (-181710956565045) true = box12077_3_gram37_right := by decide +kernel

private def box12077_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram37_left.bind (run row12077Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12077_3_gram38_run0 : Option (Grid 12) := box12077_3_gram38_run0Rows.map Grid.ofRows
private theorem box12077_3_gram38_run0_eq : (box12077_3_gram37_left.bind (run row12077Orientation.signs 1 0x87ba)) = box12077_3_gram38_run0 := by decide +kernel

private theorem box12077_3_gram38_run : box12077_3_gram37_left.bind (run row12077Orientation.signs 1 0x87ba) = box12077_3_gram38_run0 :=
  box12077_3_gram38_run0_eq

private def box12077_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram38_run0 0 0 8 10 (-52160270458443) false).map Grid.toRows)
private def box12077_3_gram38_left : Option (Grid 12) := box12077_3_gram38_leftRows.map Grid.ofRows
private theorem box12077_3_gram38_left_eq : splitChild? row12077Orientation.signs box12077_3_gram38_run0 0 0 8 10 (-52160270458443) false = box12077_3_gram38_left := by decide +kernel

private def box12077_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram38_run0 0 0 8 10 (-52160270458443) true).map Grid.toRows)
private def box12077_3_gram38_right : Option (Grid 12) := box12077_3_gram38_rightRows.map Grid.ofRows
private theorem box12077_3_gram38_right_eq : splitChild? row12077Orientation.signs box12077_3_gram38_run0 0 0 8 10 (-52160270458443) true = box12077_3_gram38_right := by decide +kernel

private def box12077_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram38_left.bind (run row12077Orientation.signs 24 0x61a76197a19461949174917274a6729591a497baa9b8a6b876b875a8a986a68565b995b8b5a8b5a787ba65b8b5a875a8))).map Grid.toRows)
private def box12077_3_gram39_run0 : Option (Grid 12) := box12077_3_gram39_run0Rows.map Grid.ofRows
private theorem box12077_3_gram39_run0_eq : (box12077_3_gram38_left.bind (run row12077Orientation.signs 24 0x61a76197a19461949174917274a6729591a497baa9b8a6b876b875a8a986a68565b995b8b5a8b5a787ba65b8b5a875a8)) = box12077_3_gram39_run0 := by decide +kernel

private theorem box12077_3_gram39_run : box12077_3_gram38_left.bind (run row12077Orientation.signs 24 0x61a76197a19461949174917274a6729591a497baa9b8a6b876b875a8a986a68565b995b8b5a8b5a787ba65b8b5a875a8) = box12077_3_gram39_run0 :=
  box12077_3_gram39_run0_eq

def box12077_3_gram39 : Tree 12 := .close 24 0x61a76197a19461949174917274a6729591a497baa9b8a6b876b875a8a986a68565b995b8b5a8b5a787ba65b8b5a875a8
private theorem box12077_3_gram39_checked : box12077_3_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram39_run (by decide +kernel)

private def box12077_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram38_right.bind (run row12077Orientation.signs 32 0x643161a8619881a761a743a6a19487a3917297baa9b8a6b876b8a3b7a9867295a68565b997b895b8b5a875a8b3a8a3b7b5a787a387baa6b875a8b3a8b3a7a387))).map Grid.toRows)
private def box12077_3_gram40_run0 : Option (Grid 12) := box12077_3_gram40_run0Rows.map Grid.ofRows
private theorem box12077_3_gram40_run0_eq : (box12077_3_gram38_right.bind (run row12077Orientation.signs 32 0x643161a8619881a761a743a6a19487a3917297baa9b8a6b876b8a3b7a9867295a68565b997b895b8b5a875a8b3a8a3b7b5a787a387baa6b875a8b3a8b3a7a387)) = box12077_3_gram40_run0 := by decide +kernel

private theorem box12077_3_gram40_run : box12077_3_gram38_right.bind (run row12077Orientation.signs 32 0x643161a8619881a761a743a6a19487a3917297baa9b8a6b876b8a3b7a9867295a68565b997b895b8b5a875a8b3a8a3b7b5a787a387baa6b875a8b3a8b3a7a387) = box12077_3_gram40_run0 :=
  box12077_3_gram40_run0_eq

def box12077_3_gram40 : Tree 12 := .close 32 0x643161a8619881a761a743a6a19487a3917297baa9b8a6b876b8a3b7a9867295a68565b997b895b8b5a875a8b3a8a3b7b5a787a387baa6b875a8b3a8b3a7a387
private theorem box12077_3_gram40_checked : box12077_3_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram40_run (by decide +kernel)

def box12077_3_gram38 : Tree 12 := .split 1 0x87ba 8 10 (-52160270458443) box12077_3_gram39 box12077_3_gram40
private theorem box12077_3_gram38_checked : box12077_3_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram38_run box12077_3_gram38_left_eq box12077_3_gram38_right_eq box12077_3_gram39_checked box12077_3_gram40_checked

private def box12077_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram37_right.bind (run row12077Orientation.signs 31 0x2196219591a461a4a1949164a183518381635163613065b9a9b895b8b5a863a853a8a3b7b5a7a986a6b875a8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7))).map Grid.toRows)
private def box12077_3_gram41_run0 : Option (Grid 12) := box12077_3_gram41_run0Rows.map Grid.ofRows
private theorem box12077_3_gram41_run0_eq : (box12077_3_gram37_right.bind (run row12077Orientation.signs 31 0x2196219591a461a4a1949164a183518381635163613065b9a9b895b8b5a863a853a8a3b7b5a7a986a6b875a8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7)) = box12077_3_gram41_run0 := by decide +kernel

private theorem box12077_3_gram41_run : box12077_3_gram37_right.bind (run row12077Orientation.signs 31 0x2196219591a461a4a1949164a183518381635163613065b9a9b895b8b5a863a853a8a3b7b5a7a986a6b875a8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7) = box12077_3_gram41_run0 :=
  box12077_3_gram41_run0_eq

def box12077_3_gram41 : Tree 12 := .close 31 0x2196219591a461a4a1949164a183518381635163613065b9a9b895b8b5a863a853a8a3b7b5a7a986a6b875a8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7
private theorem box12077_3_gram41_checked : box12077_3_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram41_run (by decide +kernel)

def box12077_3_gram37 : Tree 12 := .split 0 0x0 10 11 (-181710956565045) box12077_3_gram38 box12077_3_gram41
private theorem box12077_3_gram37_checked : box12077_3_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram36_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram37_run box12077_3_gram37_left_eq box12077_3_gram37_right_eq box12077_3_gram38_checked box12077_3_gram41_checked

private def box12077_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram36_right.bind (run row12077Orientation.signs 18 0xb3a8a3b7b3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a8a3b7b3a7a3b7b3a7a6b8a985a085))).map Grid.toRows)
private def box12077_3_gram42_run0 : Option (Grid 12) := box12077_3_gram42_run0Rows.map Grid.ofRows
private theorem box12077_3_gram42_run0_eq : (box12077_3_gram36_right.bind (run row12077Orientation.signs 18 0xb3a8a3b7b3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a8a3b7b3a7a3b7b3a7a6b8a985a085)) = box12077_3_gram42_run0 := by decide +kernel

private theorem box12077_3_gram42_run : box12077_3_gram36_right.bind (run row12077Orientation.signs 18 0xb3a8a3b7b3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a8a3b7b3a7a3b7b3a7a6b8a985a085) = box12077_3_gram42_run0 :=
  box12077_3_gram42_run0_eq

private def box12077_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram42_run0 0 0 10 11 (-181710956565045) false).map Grid.toRows)
private def box12077_3_gram42_left : Option (Grid 12) := box12077_3_gram42_leftRows.map Grid.ofRows
private theorem box12077_3_gram42_left_eq : splitChild? row12077Orientation.signs box12077_3_gram42_run0 0 0 10 11 (-181710956565045) false = box12077_3_gram42_left := by decide +kernel

private def box12077_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram42_run0 0 0 10 11 (-181710956565045) true).map Grid.toRows)
private def box12077_3_gram42_right : Option (Grid 12) := box12077_3_gram42_rightRows.map Grid.ofRows
private theorem box12077_3_gram42_right_eq : splitChild? row12077Orientation.signs box12077_3_gram42_run0 0 0 10 11 (-181710956565045) true = box12077_3_gram42_right := by decide +kernel

private def box12077_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram42_left.bind (run row12077Orientation.signs 29 0x204142314031213032104297219774a643a6729591a4a19497ba74baa6b9a9b8a963a6b976b893b875a8b3a8a3b7b3a7a96487a387baa9b8a6b8))).map Grid.toRows)
private def box12077_3_gram43_run0 : Option (Grid 12) := box12077_3_gram43_run0Rows.map Grid.ofRows
private theorem box12077_3_gram43_run0_eq : (box12077_3_gram42_left.bind (run row12077Orientation.signs 29 0x204142314031213032104297219774a643a6729591a4a19497ba74baa6b9a9b8a963a6b976b893b875a8b3a8a3b7b3a7a96487a387baa9b8a6b8)) = box12077_3_gram43_run0 := by decide +kernel

private theorem box12077_3_gram43_run : box12077_3_gram42_left.bind (run row12077Orientation.signs 29 0x204142314031213032104297219774a643a6729591a4a19497ba74baa6b9a9b8a963a6b976b893b875a8b3a8a3b7b3a7a96487a387baa9b8a6b8) = box12077_3_gram43_run0 :=
  box12077_3_gram43_run0_eq

def box12077_3_gram43 : Tree 12 := .close 29 0x204142314031213032104297219774a643a6729591a4a19497ba74baa6b9a9b8a963a6b976b893b875a8b3a8a3b7b3a7a96487a387baa9b8a6b8
private theorem box12077_3_gram43_checked : box12077_3_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram43_run (by decide +kernel)

private def box12077_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram42_right.bind (run row12077Orientation.signs 28 0x30a8a3b7a0b780b6b09690a460a4a074706476a3b083403174bab4a9a9b8a6b8b3a8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b3a7b083))).map Grid.toRows)
private def box12077_3_gram44_run0 : Option (Grid 12) := box12077_3_gram44_run0Rows.map Grid.ofRows
private theorem box12077_3_gram44_run0_eq : (box12077_3_gram42_right.bind (run row12077Orientation.signs 28 0x30a8a3b7a0b780b6b09690a460a4a074706476a3b083403174bab4a9a9b8a6b8b3a8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b3a7b083)) = box12077_3_gram44_run0 := by decide +kernel

private theorem box12077_3_gram44_run : box12077_3_gram42_right.bind (run row12077Orientation.signs 28 0x30a8a3b7a0b780b6b09690a460a4a074706476a3b083403174bab4a9a9b8a6b8b3a8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b3a7b083) = box12077_3_gram44_run0 :=
  box12077_3_gram44_run0_eq

def box12077_3_gram44 : Tree 12 := .close 28 0x30a8a3b7a0b780b6b09690a460a4a074706476a3b083403174bab4a9a9b8a6b8b3a8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b3a7b083
private theorem box12077_3_gram44_checked : box12077_3_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram44_run (by decide +kernel)

def box12077_3_gram42 : Tree 12 := .split 18 0xb3a8a3b7b3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a8a3b7b3a7a3b7b3a7a6b8a985a085 10 11 (-181710956565045) box12077_3_gram43 box12077_3_gram44
private theorem box12077_3_gram42_checked : box12077_3_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram42_run box12077_3_gram42_left_eq box12077_3_gram42_right_eq box12077_3_gram43_checked box12077_3_gram44_checked

def box12077_3_gram36 : Tree 12 := .split 0 0x0 8 10 (-40382935357843) box12077_3_gram37 box12077_3_gram42
private theorem box12077_3_gram36_checked : box12077_3_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram35_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram36_run box12077_3_gram36_left_eq box12077_3_gram36_right_eq box12077_3_gram37_checked box12077_3_gram42_checked

private def box12077_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram35_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8))).map Grid.toRows)
private def box12077_3_gram45_run0 : Option (Grid 12) := box12077_3_gram45_run0Rows.map Grid.ofRows
private theorem box12077_3_gram45_run0_eq : (box12077_3_gram35_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8)) = box12077_3_gram45_run0 := by decide +kernel

private theorem box12077_3_gram45_run : box12077_3_gram35_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8) = box12077_3_gram45_run0 :=
  box12077_3_gram45_run0_eq

private def box12077_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram45_run0 0 0 8 10 (-40382935357843) false).map Grid.toRows)
private def box12077_3_gram45_left : Option (Grid 12) := box12077_3_gram45_leftRows.map Grid.ofRows
private theorem box12077_3_gram45_left_eq : splitChild? row12077Orientation.signs box12077_3_gram45_run0 0 0 8 10 (-40382935357843) false = box12077_3_gram45_left := by decide +kernel

private def box12077_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram45_run0 0 0 8 10 (-40382935357843) true).map Grid.toRows)
private def box12077_3_gram45_right : Option (Grid 12) := box12077_3_gram45_rightRows.map Grid.ofRows
private theorem box12077_3_gram45_right_eq : splitChild? row12077Orientation.signs box12077_3_gram45_run0 0 0 8 10 (-40382935357843) true = box12077_3_gram45_right := by decide +kernel

private def box12077_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram45_left.bind (run row12077Orientation.signs 32 0x1096918690b5608591a461a4a1949164a18381635062613063a8a3b7a685b0856085506265b8b5a8b3a860a8a3b7b5a7a083a05265b975a8b3a8b5a7a38787a6a37687baa6b875a8))).map Grid.toRows)
private def box12077_3_gram46_run0 : Option (Grid 12) := box12077_3_gram46_run0Rows.map Grid.ofRows
private theorem box12077_3_gram46_run0_eq : (box12077_3_gram45_left.bind (run row12077Orientation.signs 32 0x1096918690b5608591a461a4a1949164a18381635062613063a8a3b7a685b0856085506265b8b5a8b3a860a8a3b7b5a7a083a05265b975a8b3a8b5a7a38787a6a37687baa6b875a8)) = box12077_3_gram46_run0 := by decide +kernel

private def box12077_3_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram46_run0.bind (run row12077Orientation.signs 4 0x1096918690b56085))).map Grid.toRows)
private def box12077_3_gram46_run32 : Option (Grid 12) := box12077_3_gram46_run32Rows.map Grid.ofRows
private theorem box12077_3_gram46_run32_eq : (box12077_3_gram46_run0.bind (run row12077Orientation.signs 4 0x1096918690b56085)) = box12077_3_gram46_run32 := by decide +kernel

private theorem box12077_3_gram46_run : box12077_3_gram45_left.bind (run row12077Orientation.signs 36 0x1096918690b5608591a461a4a1949164a18381635062613063a8a3b7a685b0856085506265b8b5a8b3a860a8a3b7b5a7a083a05265b975a8b3a8b5a7a38787a6a37687baa6b875a8) = box12077_3_gram46_run32 :=
  run_from_eq row12077Orientation.signs 32 4 0x1096918690b5608591a461a4a1949164a18381635062613063a8a3b7a685b0856085506265b8b5a8b3a860a8a3b7b5a7a083a05265b975a8b3a8b5a7a38787a6a37687baa6b875a8 box12077_3_gram46_run0_eq (box12077_3_gram46_run32_eq)

def box12077_3_gram46 : Tree 12 := .close 36 0x1096918690b5608591a461a4a1949164a18381635062613063a8a3b7a685b0856085506265b8b5a8b3a860a8a3b7b5a7a083a05265b975a8b3a8b5a7a38787a6a37687baa6b875a8
private theorem box12077_3_gram46_checked : box12077_3_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram46_run (by decide +kernel)

private def box12077_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram45_right.bind (run row12077Orientation.signs 23 0xa194a1838163913232606130213093b8b3a863a8a3b760323260b3a863a860a8a3b7a9b8a6b8b3a8a387a085a083))).map Grid.toRows)
private def box12077_3_gram47_run0 : Option (Grid 12) := box12077_3_gram47_run0Rows.map Grid.ofRows
private theorem box12077_3_gram47_run0_eq : (box12077_3_gram45_right.bind (run row12077Orientation.signs 23 0xa194a1838163913232606130213093b8b3a863a8a3b760323260b3a863a860a8a3b7a9b8a6b8b3a8a387a085a083)) = box12077_3_gram47_run0 := by decide +kernel

private theorem box12077_3_gram47_run : box12077_3_gram45_right.bind (run row12077Orientation.signs 23 0xa194a1838163913232606130213093b8b3a863a8a3b760323260b3a863a860a8a3b7a9b8a6b8b3a8a387a085a083) = box12077_3_gram47_run0 :=
  box12077_3_gram47_run0_eq

def box12077_3_gram47 : Tree 12 := .close 23 0xa194a1838163913232606130213093b8b3a863a8a3b760323260b3a863a860a8a3b7a9b8a6b8b3a8a387a085a083
private theorem box12077_3_gram47_checked : box12077_3_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram47_run (by decide +kernel)

def box12077_3_gram45 : Tree 12 := .split 3 0x87baa6b9a9b8 8 10 (-40382935357843) box12077_3_gram46 box12077_3_gram47
private theorem box12077_3_gram45_checked : box12077_3_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram45_run box12077_3_gram45_left_eq box12077_3_gram45_right_eq box12077_3_gram46_checked box12077_3_gram47_checked

def box12077_3_gram35 : Tree 12 := .split 0 0x0 10 11 (-158156286363845) box12077_3_gram36 box12077_3_gram45
private theorem box12077_3_gram35_checked : box12077_3_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram35_run box12077_3_gram35_left_eq box12077_3_gram35_right_eq box12077_3_gram36_checked box12077_3_gram45_checked

def box12077_3_gram15 : Tree 12 := .split 0 0x0 8 10 (-63937605559043) box12077_3_gram16 box12077_3_gram35
private theorem box12077_3_gram15_checked : box12077_3_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram15_run box12077_3_gram15_left_eq box12077_3_gram15_right_eq box12077_3_gram16_checked box12077_3_gram35_checked

private theorem box12077_3_gram48_run : box12077_3_gram14_right.bind (run row12077Orientation.signs 0 0x0) = box12077_3_gram14_right :=
  run_from_zero row12077Orientation.signs 0 box12077_3_gram14_right

private def box12077_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram14_right 0 0 8 10 (-63937605559043) false).map Grid.toRows)
private def box12077_3_gram48_left : Option (Grid 12) := box12077_3_gram48_leftRows.map Grid.ofRows
private theorem box12077_3_gram48_left_eq : splitChild? row12077Orientation.signs box12077_3_gram14_right 0 0 8 10 (-63937605559043) false = box12077_3_gram48_left := by decide +kernel

private def box12077_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram14_right 0 0 8 10 (-63937605559043) true).map Grid.toRows)
private def box12077_3_gram48_right : Option (Grid 12) := box12077_3_gram48_rightRows.map Grid.ofRows
private theorem box12077_3_gram48_right_eq : splitChild? row12077Orientation.signs box12077_3_gram14_right 0 0 8 10 (-63937605559043) true = box12077_3_gram48_right := by decide +kernel

private def box12077_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram48_left.bind (run row12077Orientation.signs 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285))).map Grid.toRows)
private def box12077_3_gram49_run0 : Option (Grid 12) := box12077_3_gram49_run0Rows.map Grid.ofRows
private theorem box12077_3_gram49_run0_eq : (box12077_3_gram48_left.bind (run row12077Orientation.signs 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285)) = box12077_3_gram49_run0 := by decide +kernel

private theorem box12077_3_gram49_run : box12077_3_gram48_left.bind (run row12077Orientation.signs 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285) = box12077_3_gram49_run0 :=
  box12077_3_gram49_run0_eq

def box12077_3_gram49 : Tree 12 := .close 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285
private theorem box12077_3_gram49_checked : box12077_3_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram49_run (by decide +kernel)

private def box12077_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram48_right.bind (run row12077Orientation.signs 13 0xb0a890b6a08360a8a376a6b8a6b9a9b8a0b8b0a8a685a085a083))).map Grid.toRows)
private def box12077_3_gram50_run0 : Option (Grid 12) := box12077_3_gram50_run0Rows.map Grid.ofRows
private theorem box12077_3_gram50_run0_eq : (box12077_3_gram48_right.bind (run row12077Orientation.signs 13 0xb0a890b6a08360a8a376a6b8a6b9a9b8a0b8b0a8a685a085a083)) = box12077_3_gram50_run0 := by decide +kernel

private theorem box12077_3_gram50_run : box12077_3_gram48_right.bind (run row12077Orientation.signs 13 0xb0a890b6a08360a8a376a6b8a6b9a9b8a0b8b0a8a685a085a083) = box12077_3_gram50_run0 :=
  box12077_3_gram50_run0_eq

private def box12077_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram50_run0 0 0 10 11 (-63937605559043) false).map Grid.toRows)
private def box12077_3_gram50_left : Option (Grid 12) := box12077_3_gram50_leftRows.map Grid.ofRows
private theorem box12077_3_gram50_left_eq : splitChild? row12077Orientation.signs box12077_3_gram50_run0 0 0 10 11 (-63937605559043) false = box12077_3_gram50_left := by decide +kernel

private def box12077_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram50_run0 0 0 10 11 (-63937605559043) true).map Grid.toRows)
private def box12077_3_gram50_right : Option (Grid 12) := box12077_3_gram50_rightRows.map Grid.ofRows
private theorem box12077_3_gram50_right_eq : splitChild? row12077Orientation.signs box12077_3_gram50_run0 0 0 10 11 (-63937605559043) true = box12077_3_gram50_right := by decide +kernel

private def box12077_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram50_left.bind (run row12077Orientation.signs 7 0x65b9b5a790b675a860a887baa6b8))).map Grid.toRows)
private def box12077_3_gram51_run0 : Option (Grid 12) := box12077_3_gram51_run0Rows.map Grid.ofRows
private theorem box12077_3_gram51_run0_eq : (box12077_3_gram50_left.bind (run row12077Orientation.signs 7 0x65b9b5a790b675a860a887baa6b8)) = box12077_3_gram51_run0 := by decide +kernel

private theorem box12077_3_gram51_run : box12077_3_gram50_left.bind (run row12077Orientation.signs 7 0x65b9b5a790b675a860a887baa6b8) = box12077_3_gram51_run0 :=
  box12077_3_gram51_run0_eq

private def box12077_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram51_run0 0 0 8 10 (-40382935357843) false).map Grid.toRows)
private def box12077_3_gram51_left : Option (Grid 12) := box12077_3_gram51_leftRows.map Grid.ofRows
private theorem box12077_3_gram51_left_eq : splitChild? row12077Orientation.signs box12077_3_gram51_run0 0 0 8 10 (-40382935357843) false = box12077_3_gram51_left := by decide +kernel

private def box12077_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_3_gram51_run0 0 0 8 10 (-40382935357843) true).map Grid.toRows)
private def box12077_3_gram51_right : Option (Grid 12) := box12077_3_gram51_rightRows.map Grid.ofRows
private theorem box12077_3_gram51_right_eq : splitChild? row12077Orientation.signs box12077_3_gram51_run0 0 0 8 10 (-40382935357843) true = box12077_3_gram51_right := by decide +kernel

private def box12077_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram51_left.bind (run row12077Orientation.signs 4 0xb5a8a8b6ba86a685))).map Grid.toRows)
private def box12077_3_gram52_run0 : Option (Grid 12) := box12077_3_gram52_run0Rows.map Grid.ofRows
private theorem box12077_3_gram52_run0_eq : (box12077_3_gram51_left.bind (run row12077Orientation.signs 4 0xb5a8a8b6ba86a685)) = box12077_3_gram52_run0 := by decide +kernel

private theorem box12077_3_gram52_run : box12077_3_gram51_left.bind (run row12077Orientation.signs 4 0xb5a8a8b6ba86a685) = box12077_3_gram52_run0 :=
  box12077_3_gram52_run0_eq

def box12077_3_gram52 : Tree 12 := .close 4 0xb5a8a8b6ba86a685
private theorem box12077_3_gram52_checked : box12077_3_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram51_left = true :=
  Tree.checkToFrom_close_eq box12077_3_gram52_run (by decide +kernel)

private def box12077_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram51_right.bind (run row12077Orientation.signs 32 0xb09890b6b096809690a4a0646032403132604310609890b6409590545062603240313260431054ba65b860a8b5a790b640a6b586409550626032326054bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a685a083))).map Grid.toRows)
private def box12077_3_gram53_run0 : Option (Grid 12) := box12077_3_gram53_run0Rows.map Grid.ofRows
private theorem box12077_3_gram53_run0_eq : (box12077_3_gram51_right.bind (run row12077Orientation.signs 32 0xb09890b6b096809690a4a0646032403132604310609890b6409590545062603240313260431054ba65b860a8b5a790b640a6b586409550626032326054bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a685a083)) = box12077_3_gram53_run0 := by decide +kernel

private def box12077_3_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram53_run0.bind (run row12077Orientation.signs 11 0xb09890b6b096809690a4a06460324031326043106098))).map Grid.toRows)
private def box12077_3_gram53_run32 : Option (Grid 12) := box12077_3_gram53_run32Rows.map Grid.ofRows
private theorem box12077_3_gram53_run32_eq : (box12077_3_gram53_run0.bind (run row12077Orientation.signs 11 0xb09890b6b096809690a4a06460324031326043106098)) = box12077_3_gram53_run32 := by decide +kernel

private theorem box12077_3_gram53_run : box12077_3_gram51_right.bind (run row12077Orientation.signs 43 0xb09890b6b096809690a4a0646032403132604310609890b6409590545062603240313260431054ba65b860a8b5a790b640a6b586409550626032326054bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a685a083) = box12077_3_gram53_run32 :=
  run_from_eq row12077Orientation.signs 32 11 0xb09890b6b096809690a4a0646032403132604310609890b6409590545062603240313260431054ba65b860a8b5a790b640a6b586409550626032326054bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a685a083 box12077_3_gram53_run0_eq (box12077_3_gram53_run32_eq)

def box12077_3_gram53 : Tree 12 := .close 43 0xb09890b6b096809690a4a0646032403132604310609890b6409590545062603240313260431054ba65b860a8b5a790b640a6b586409550626032326054bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a685a083
private theorem box12077_3_gram53_checked : box12077_3_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram53_run (by decide +kernel)

def box12077_3_gram51 : Tree 12 := .split 7 0x65b9b5a790b675a860a887baa6b8 8 10 (-40382935357843) box12077_3_gram52 box12077_3_gram53
private theorem box12077_3_gram51_checked : box12077_3_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram50_left = true :=
  Tree.checkToFrom_split_eq box12077_3_gram51_run box12077_3_gram51_left_eq box12077_3_gram51_right_eq box12077_3_gram52_checked box12077_3_gram53_checked

private def box12077_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram50_right.bind (run row12077Orientation.signs 32 0x908690a460a4a064a952a6526032403165a0a26032606320431090b860b8b0a890b680a640a6a062a65260324031326043ba60b8b0a860a8a286a083a25065a8a3765092a6b8a0b890b8b0a8))).map Grid.toRows)
private def box12077_3_gram54_run0 : Option (Grid 12) := box12077_3_gram54_run0Rows.map Grid.ofRows
private theorem box12077_3_gram54_run0_eq : (box12077_3_gram50_right.bind (run row12077Orientation.signs 32 0x908690a460a4a064a952a6526032403165a0a26032606320431090b860b8b0a890b680a640a6a062a65260324031326043ba60b8b0a860a8a286a083a25065a8a3765092a6b8a0b890b8b0a8)) = box12077_3_gram54_run0 := by decide +kernel

private def box12077_3_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_3_gram54_run0.bind (run row12077Orientation.signs 6 0x908690a460a4a064a952a652))).map Grid.toRows)
private def box12077_3_gram54_run32 : Option (Grid 12) := box12077_3_gram54_run32Rows.map Grid.ofRows
private theorem box12077_3_gram54_run32_eq : (box12077_3_gram54_run0.bind (run row12077Orientation.signs 6 0x908690a460a4a064a952a652)) = box12077_3_gram54_run32 := by decide +kernel

private theorem box12077_3_gram54_run : box12077_3_gram50_right.bind (run row12077Orientation.signs 38 0x908690a460a4a064a952a6526032403165a0a26032606320431090b860b8b0a890b680a640a6a062a65260324031326043ba60b8b0a860a8a286a083a25065a8a3765092a6b8a0b890b8b0a8) = box12077_3_gram54_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0x908690a460a4a064a952a6526032403165a0a26032606320431090b860b8b0a890b680a640a6a062a65260324031326043ba60b8b0a860a8a286a083a25065a8a3765092a6b8a0b890b8b0a8 box12077_3_gram54_run0_eq (box12077_3_gram54_run32_eq)

def box12077_3_gram54 : Tree 12 := .close 38 0x908690a460a4a064a952a6526032403165a0a26032606320431090b860b8b0a890b680a640a6a062a65260324031326043ba60b8b0a860a8a286a083a25065a8a3765092a6b8a0b890b8b0a8
private theorem box12077_3_gram54_checked : box12077_3_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram50_right = true :=
  Tree.checkToFrom_close_eq box12077_3_gram54_run (by decide +kernel)

def box12077_3_gram50 : Tree 12 := .split 13 0xb0a890b6a08360a8a376a6b8a6b9a9b8a0b8b0a8a685a085a083 10 11 (-63937605559043) box12077_3_gram51 box12077_3_gram54
private theorem box12077_3_gram50_checked : box12077_3_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram48_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram50_run box12077_3_gram50_left_eq box12077_3_gram50_right_eq box12077_3_gram51_checked box12077_3_gram54_checked

def box12077_3_gram48 : Tree 12 := .split 0 0x0 8 10 (-63937605559043) box12077_3_gram49 box12077_3_gram50
private theorem box12077_3_gram48_checked : box12077_3_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram48_run box12077_3_gram48_left_eq box12077_3_gram48_right_eq box12077_3_gram49_checked box12077_3_gram50_checked

def box12077_3_gram14 : Tree 12 := .split 0 0x0 10 11 (-111046945961444) box12077_3_gram15 box12077_3_gram48
theorem box12077_3_gram14_checked : box12077_3_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_3_gram14_run box12077_3_gram14_left_eq box12077_3_gram14_right_eq box12077_3_gram15_checked box12077_3_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
