module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box12.Bounds

/-! # Gram checks for row 12077 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_12_gram20_run : box12077_12_gram19_left.bind (run row12077Orientation.signs 0 0x0) = box12077_12_gram19_left :=
  run_from_zero row12077Orientation.signs 0 box12077_12_gram19_left

private def box12077_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram19_left 0 0 8 10 (-70861200318567) false).map Grid.toRows)
private def box12077_12_gram20_left : Option (Grid 12) := box12077_12_gram20_leftRows.map Grid.ofRows
private theorem box12077_12_gram20_left_eq : splitChild? row12077Orientation.signs box12077_12_gram19_left 0 0 8 10 (-70861200318567) false = box12077_12_gram20_left := by decide +kernel

private def box12077_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram19_left 0 0 8 10 (-70861200318567) true).map Grid.toRows)
private def box12077_12_gram20_right : Option (Grid 12) := box12077_12_gram20_rightRows.map Grid.ofRows
private theorem box12077_12_gram20_right_eq : splitChild? row12077Orientation.signs box12077_12_gram19_left 0 0 8 10 (-70861200318567) true = box12077_12_gram20_right := by decide +kernel

private theorem box12077_12_gram21_run : box12077_12_gram20_left.bind (run row12077Orientation.signs 0 0x0) = box12077_12_gram20_left :=
  run_from_zero row12077Orientation.signs 0 box12077_12_gram20_left

private def box12077_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram20_left 0 0 10 11 (-185840251373118) false).map Grid.toRows)
private def box12077_12_gram21_left : Option (Grid 12) := box12077_12_gram21_leftRows.map Grid.ofRows
private theorem box12077_12_gram21_left_eq : splitChild? row12077Orientation.signs box12077_12_gram20_left 0 0 10 11 (-185840251373118) false = box12077_12_gram21_left := by decide +kernel

private def box12077_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram20_left 0 0 10 11 (-185840251373118) true).map Grid.toRows)
private def box12077_12_gram21_right : Option (Grid 12) := box12077_12_gram21_rightRows.map Grid.ofRows
private theorem box12077_12_gram21_right_eq : splitChild? row12077Orientation.signs box12077_12_gram20_left 0 0 10 11 (-185840251373118) true = box12077_12_gram21_right := by decide +kernel

private def box12077_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram21_left.bind (run row12077Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box12077_12_gram22_run0 : Option (Grid 12) := box12077_12_gram22_run0Rows.map Grid.ofRows
private theorem box12077_12_gram22_run0_eq : (box12077_12_gram21_left.bind (run row12077Orientation.signs 1 0xa6b9)) = box12077_12_gram22_run0 := by decide +kernel

private theorem box12077_12_gram22_run : box12077_12_gram21_left.bind (run row12077Orientation.signs 1 0xa6b9) = box12077_12_gram22_run0 :=
  box12077_12_gram22_run0_eq

private def box12077_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram22_run0 0 0 8 10 (-92997719735622) false).map Grid.toRows)
private def box12077_12_gram22_left : Option (Grid 12) := box12077_12_gram22_leftRows.map Grid.ofRows
private theorem box12077_12_gram22_left_eq : splitChild? row12077Orientation.signs box12077_12_gram22_run0 0 0 8 10 (-92997719735622) false = box12077_12_gram22_left := by decide +kernel

private def box12077_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram22_run0 0 0 8 10 (-92997719735622) true).map Grid.toRows)
private def box12077_12_gram22_right : Option (Grid 12) := box12077_12_gram22_rightRows.map Grid.ofRows
private theorem box12077_12_gram22_right_eq : splitChild? row12077Orientation.signs box12077_12_gram22_run0 0 0 8 10 (-92997719735622) true = box12077_12_gram22_right := by decide +kernel

private def box12077_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram22_left.bind (run row12077Orientation.signs 7 0x97baa9b797baa9b8a3b884a6a684))).map Grid.toRows)
private def box12077_12_gram23_run0 : Option (Grid 12) := box12077_12_gram23_run0Rows.map Grid.ofRows
private theorem box12077_12_gram23_run0_eq : (box12077_12_gram22_left.bind (run row12077Orientation.signs 7 0x97baa9b797baa9b8a3b884a6a684)) = box12077_12_gram23_run0 := by decide +kernel

private theorem box12077_12_gram23_run : box12077_12_gram22_left.bind (run row12077Orientation.signs 7 0x97baa9b797baa9b8a3b884a6a684) = box12077_12_gram23_run0 :=
  box12077_12_gram23_run0_eq

private def box12077_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram23_run0 0 0 10 11 (-197215400650879) false).map Grid.toRows)
private def box12077_12_gram23_left : Option (Grid 12) := box12077_12_gram23_leftRows.map Grid.ofRows
private theorem box12077_12_gram23_left_eq : splitChild? row12077Orientation.signs box12077_12_gram23_run0 0 0 10 11 (-197215400650879) false = box12077_12_gram23_left := by decide +kernel

private def box12077_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram23_run0 0 0 10 11 (-197215400650879) true).map Grid.toRows)
private def box12077_12_gram23_right : Option (Grid 12) := box12077_12_gram23_rightRows.map Grid.ofRows
private theorem box12077_12_gram23_right_eq : splitChild? row12077Orientation.signs box12077_12_gram23_run0 0 0 10 11 (-197215400650879) true = box12077_12_gram23_right := by decide +kernel

private def box12077_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram23_left.bind (run row12077Orientation.signs 32 0x936464a3a643436161a96198a3b7a1b7b3a7b1a791a6b19471946174a16476b391836183b173816361306398a194608481939173403193b8a3b7b3a793b643a6a3b7b3a797ba74baa6b984b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7))).map Grid.toRows)
private def box12077_12_gram24_run0 : Option (Grid 12) := box12077_12_gram24_run0Rows.map Grid.ofRows
private theorem box12077_12_gram24_run0_eq : (box12077_12_gram23_left.bind (run row12077Orientation.signs 32 0x936464a3a643436161a96198a3b7a1b7b3a7b1a791a6b19471946174a16476b391836183b173816361306398a194608481939173403193b8a3b7b3a793b643a6a3b7b3a797ba74baa6b984b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7)) = box12077_12_gram24_run0 := by decide +kernel

private def box12077_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram24_run0.bind (run row12077Orientation.signs 13 0x936464a3a643436161a96198a3b7a1b7b3a7b1a791a6b1947194))).map Grid.toRows)
private def box12077_12_gram24_run32 : Option (Grid 12) := box12077_12_gram24_run32Rows.map Grid.ofRows
private theorem box12077_12_gram24_run32_eq : (box12077_12_gram24_run0.bind (run row12077Orientation.signs 13 0x936464a3a643436161a96198a3b7a1b7b3a7b1a791a6b1947194)) = box12077_12_gram24_run32 := by decide +kernel

private theorem box12077_12_gram24_run : box12077_12_gram23_left.bind (run row12077Orientation.signs 45 0x936464a3a643436161a96198a3b7a1b7b3a7b1a791a6b19471946174a16476b391836183b173816361306398a194608481939173403193b8a3b7b3a793b643a6a3b7b3a797ba74baa6b984b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7) = box12077_12_gram24_run32 :=
  run_from_eq row12077Orientation.signs 32 13 0x936464a3a643436161a96198a3b7a1b7b3a7b1a791a6b19471946174a16476b391836183b173816361306398a194608481939173403193b8a3b7b3a793b643a6a3b7b3a797ba74baa6b984b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7 box12077_12_gram24_run0_eq (box12077_12_gram24_run32_eq)

def box12077_12_gram24 : Tree 12 := .close 45 0x936464a3a643436161a96198a3b7a1b7b3a7b1a791a6b19471946174a16476b391836183b173816361306398a194608481939173403193b8a3b7b3a793b643a6a3b7b3a797ba74baa6b984b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7
private theorem box12077_12_gram24_checked : box12077_12_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram24_run (by decide +kernel)

private def box12077_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram23_right.bind (run row12077Orientation.signs 17 0xa3b7b3a7403163b8a3b7b3a743a6a6b8a3b7b3a797ba74baa6b9b4a9a9b8a3b7b3a7))).map Grid.toRows)
private def box12077_12_gram25_run0 : Option (Grid 12) := box12077_12_gram25_run0Rows.map Grid.ofRows
private theorem box12077_12_gram25_run0_eq : (box12077_12_gram23_right.bind (run row12077Orientation.signs 17 0xa3b7b3a7403163b8a3b7b3a743a6a6b8a3b7b3a797ba74baa6b9b4a9a9b8a3b7b3a7)) = box12077_12_gram25_run0 := by decide +kernel

private theorem box12077_12_gram25_run : box12077_12_gram23_right.bind (run row12077Orientation.signs 17 0xa3b7b3a7403163b8a3b7b3a743a6a6b8a3b7b3a797ba74baa6b9b4a9a9b8a3b7b3a7) = box12077_12_gram25_run0 :=
  box12077_12_gram25_run0_eq

private def box12077_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram25_run0 0 0 8 10 (-104065979444149) false).map Grid.toRows)
private def box12077_12_gram25_left : Option (Grid 12) := box12077_12_gram25_leftRows.map Grid.ofRows
private theorem box12077_12_gram25_left_eq : splitChild? row12077Orientation.signs box12077_12_gram25_run0 0 0 8 10 (-104065979444149) false = box12077_12_gram25_left := by decide +kernel

private def box12077_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram25_run0 0 0 8 10 (-104065979444149) true).map Grid.toRows)
private def box12077_12_gram25_right : Option (Grid 12) := box12077_12_gram25_rightRows.map Grid.ofRows
private theorem box12077_12_gram25_right_eq : splitChild? row12077Orientation.signs box12077_12_gram25_run0 0 0 8 10 (-104065979444149) true = box12077_12_gram25_right := by decide +kernel

private def box12077_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram25_left.bind (run row12077Orientation.signs 32 0xa64161a9a1b7b1a791a7b194a19471946174913261302130321063986198219772957194608481939183403176b993b875a8b3a793a643a6817397ba87ba84b976a9b4a9a9b8a6b8a3b8))).map Grid.toRows)
private def box12077_12_gram26_run0 : Option (Grid 12) := box12077_12_gram26_run0Rows.map Grid.ofRows
private theorem box12077_12_gram26_run0_eq : (box12077_12_gram25_left.bind (run row12077Orientation.signs 32 0xa64161a9a1b7b1a791a7b194a19471946174913261302130321063986198219772957194608481939183403176b993b875a8b3a793a643a6817397ba87ba84b976a9b4a9a9b8a6b8a3b8)) = box12077_12_gram26_run0 := by decide +kernel

private def box12077_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram26_run0.bind (run row12077Orientation.signs 5 0xa64161a9a1b7b1a791a7))).map Grid.toRows)
private def box12077_12_gram26_run32 : Option (Grid 12) := box12077_12_gram26_run32Rows.map Grid.ofRows
private theorem box12077_12_gram26_run32_eq : (box12077_12_gram26_run0.bind (run row12077Orientation.signs 5 0xa64161a9a1b7b1a791a7)) = box12077_12_gram26_run32 := by decide +kernel

private theorem box12077_12_gram26_run : box12077_12_gram25_left.bind (run row12077Orientation.signs 37 0xa64161a9a1b7b1a791a7b194a19471946174913261302130321063986198219772957194608481939183403176b993b875a8b3a793a643a6817397ba87ba84b976a9b4a9a9b8a6b8a3b8) = box12077_12_gram26_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0xa64161a9a1b7b1a791a7b194a19471946174913261302130321063986198219772957194608481939183403176b993b875a8b3a793a643a6817397ba87ba84b976a9b4a9a9b8a6b8a3b8 box12077_12_gram26_run0_eq (box12077_12_gram26_run32_eq)

def box12077_12_gram26 : Tree 12 := .close 37 0xa64161a9a1b7b1a791a7b194a19471946174913261302130321063986198219772957194608481939183403176b993b875a8b3a793a643a6817397ba87ba84b976a9b4a9a9b8a6b8a3b8
private theorem box12077_12_gram26_checked : box12077_12_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram26_run (by decide +kernel)

private def box12077_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram25_right.bind (run row12077Orientation.signs 32 0x30747483847370434031431040a6a0646032403143203210a0b72197a08743a67295b084706460324031326076b863b875a8b3a7a38743a64286608497ba87ba74ba84b964b976a9b4a9a9b8a6b8a085))).map Grid.toRows)
private def box12077_12_gram27_run0 : Option (Grid 12) := box12077_12_gram27_run0Rows.map Grid.ofRows
private theorem box12077_12_gram27_run0_eq : (box12077_12_gram25_right.bind (run row12077Orientation.signs 32 0x30747483847370434031431040a6a0646032403143203210a0b72197a08743a67295b084706460324031326076b863b875a8b3a7a38743a64286608497ba87ba74ba84b964b976a9b4a9a9b8a6b8a085)) = box12077_12_gram27_run0 := by decide +kernel

private def box12077_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram27_run0.bind (run row12077Orientation.signs 8 0x30747483847370434031431040a6a064))).map Grid.toRows)
private def box12077_12_gram27_run32 : Option (Grid 12) := box12077_12_gram27_run32Rows.map Grid.ofRows
private theorem box12077_12_gram27_run32_eq : (box12077_12_gram27_run0.bind (run row12077Orientation.signs 8 0x30747483847370434031431040a6a064)) = box12077_12_gram27_run32 := by decide +kernel

private theorem box12077_12_gram27_run : box12077_12_gram25_right.bind (run row12077Orientation.signs 40 0x30747483847370434031431040a6a0646032403143203210a0b72197a08743a67295b084706460324031326076b863b875a8b3a7a38743a64286608497ba87ba74ba84b964b976a9b4a9a9b8a6b8a085) = box12077_12_gram27_run32 :=
  run_from_eq row12077Orientation.signs 32 8 0x30747483847370434031431040a6a0646032403143203210a0b72197a08743a67295b084706460324031326076b863b875a8b3a7a38743a64286608497ba87ba74ba84b964b976a9b4a9a9b8a6b8a085 box12077_12_gram27_run0_eq (box12077_12_gram27_run32_eq)

def box12077_12_gram27 : Tree 12 := .close 40 0x30747483847370434031431040a6a0646032403143203210a0b72197a08743a67295b084706460324031326076b863b875a8b3a7a38743a64286608497ba87ba74ba84b964b976a9b4a9a9b8a6b8a085
private theorem box12077_12_gram27_checked : box12077_12_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram27_run (by decide +kernel)

def box12077_12_gram25 : Tree 12 := .split 17 0xa3b7b3a7403163b8a3b7b3a743a6a6b8a3b7b3a797ba74baa6b9b4a9a9b8a3b7b3a7 8 10 (-104065979444149) box12077_12_gram26 box12077_12_gram27
private theorem box12077_12_gram25_checked : box12077_12_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram25_run box12077_12_gram25_left_eq box12077_12_gram25_right_eq box12077_12_gram26_checked box12077_12_gram27_checked

def box12077_12_gram23 : Tree 12 := .split 7 0x97baa9b797baa9b8a3b884a6a684 10 11 (-197215400650879) box12077_12_gram24 box12077_12_gram25
private theorem box12077_12_gram23_checked : box12077_12_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram23_run box12077_12_gram23_left_eq box12077_12_gram23_right_eq box12077_12_gram24_checked box12077_12_gram25_checked

private def box12077_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram22_right.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_12_gram28_run0 : Option (Grid 12) := box12077_12_gram28_run0Rows.map Grid.ofRows
private theorem box12077_12_gram28_run0_eq : (box12077_12_gram22_right.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_12_gram28_run0 := by decide +kernel

private theorem box12077_12_gram28_run : box12077_12_gram22_right.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_12_gram28_run0 :=
  box12077_12_gram28_run0_eq

private def box12077_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram28_run0 0 0 10 11 (-197215400650879) false).map Grid.toRows)
private def box12077_12_gram28_left : Option (Grid 12) := box12077_12_gram28_leftRows.map Grid.ofRows
private theorem box12077_12_gram28_left_eq : splitChild? row12077Orientation.signs box12077_12_gram28_run0 0 0 10 11 (-197215400650879) false = box12077_12_gram28_left := by decide +kernel

private def box12077_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram28_run0 0 0 10 11 (-197215400650879) true).map Grid.toRows)
private def box12077_12_gram28_right : Option (Grid 12) := box12077_12_gram28_rightRows.map Grid.ofRows
private theorem box12077_12_gram28_right_eq : splitChild? row12077Orientation.signs box12077_12_gram28_run0 0 0 10 11 (-197215400650879) true = box12077_12_gram28_right := by decide +kernel

private def box12077_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram28_left.bind (run row12077Orientation.signs 7 0x403143a6a6b887baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_12_gram29_run0 : Option (Grid 12) := box12077_12_gram29_run0Rows.map Grid.ofRows
private theorem box12077_12_gram29_run0_eq : (box12077_12_gram28_left.bind (run row12077Orientation.signs 7 0x403143a6a6b887baa6b9a9b8a9b7)) = box12077_12_gram29_run0 := by decide +kernel

private theorem box12077_12_gram29_run : box12077_12_gram28_left.bind (run row12077Orientation.signs 7 0x403143a6a6b887baa6b9a9b8a9b7) = box12077_12_gram29_run0 :=
  box12077_12_gram29_run0_eq

private def box12077_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram29_run0 0 0 8 10 (-81929460027095) false).map Grid.toRows)
private def box12077_12_gram29_left : Option (Grid 12) := box12077_12_gram29_leftRows.map Grid.ofRows
private theorem box12077_12_gram29_left_eq : splitChild? row12077Orientation.signs box12077_12_gram29_run0 0 0 8 10 (-81929460027095) false = box12077_12_gram29_left := by decide +kernel

private def box12077_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram29_run0 0 0 8 10 (-81929460027095) true).map Grid.toRows)
private def box12077_12_gram29_right : Option (Grid 12) := box12077_12_gram29_rightRows.map Grid.ofRows
private theorem box12077_12_gram29_right_eq : splitChild? row12077Orientation.signs box12077_12_gram29_run0 0 0 8 10 (-81929460027095) true = box12077_12_gram29_right := by decide +kernel

private def box12077_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram29_left.bind (run row12077Orientation.signs 17 0x9174974191a7a197a19471949172213032102197729575a897ba87ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_12_gram30_run0 : Option (Grid 12) := box12077_12_gram30_run0Rows.map Grid.ofRows
private theorem box12077_12_gram30_run0_eq : (box12077_12_gram29_left.bind (run row12077Orientation.signs 17 0x9174974191a7a197a19471949172213032102197729575a897ba87ba74bab4a9a9b8)) = box12077_12_gram30_run0 := by decide +kernel

private theorem box12077_12_gram30_run : box12077_12_gram29_left.bind (run row12077Orientation.signs 17 0x9174974191a7a197a19471949172213032102197729575a897ba87ba74bab4a9a9b8) = box12077_12_gram30_run0 :=
  box12077_12_gram30_run0_eq

def box12077_12_gram30 : Tree 12 := .close 17 0x9174974191a7a197a19471949172213032102197729575a897ba87ba74bab4a9a9b8
private theorem box12077_12_gram30_checked : box12077_12_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram30_run (by decide +kernel)

private def box12077_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram29_right.bind (run row12077Orientation.signs 21 0x71a6a19661a4a194619491749172613076b8729591a4608497ba87ba74ba84b964b9b4a9a9b8a6b875a8))).map Grid.toRows)
private def box12077_12_gram31_run0 : Option (Grid 12) := box12077_12_gram31_run0Rows.map Grid.ofRows
private theorem box12077_12_gram31_run0_eq : (box12077_12_gram29_right.bind (run row12077Orientation.signs 21 0x71a6a19661a4a194619491749172613076b8729591a4608497ba87ba74ba84b964b9b4a9a9b8a6b875a8)) = box12077_12_gram31_run0 := by decide +kernel

private theorem box12077_12_gram31_run : box12077_12_gram29_right.bind (run row12077Orientation.signs 21 0x71a6a19661a4a194619491749172613076b8729591a4608497ba87ba74ba84b964b9b4a9a9b8a6b875a8) = box12077_12_gram31_run0 :=
  box12077_12_gram31_run0_eq

def box12077_12_gram31 : Tree 12 := .close 21 0x71a6a19661a4a194619491749172613076b8729591a4608497ba87ba74ba84b964b9b4a9a9b8a6b875a8
private theorem box12077_12_gram31_checked : box12077_12_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram31_run (by decide +kernel)

def box12077_12_gram29 : Tree 12 := .split 7 0x403143a6a6b887baa6b9a9b8a9b7 8 10 (-81929460027095) box12077_12_gram30 box12077_12_gram31
private theorem box12077_12_gram29_checked : box12077_12_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram29_run box12077_12_gram29_left_eq box12077_12_gram29_right_eq box12077_12_gram30_checked box12077_12_gram31_checked

private def box12077_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram28_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8))).map Grid.toRows)
private def box12077_12_gram32_run0 : Option (Grid 12) := box12077_12_gram32_run0Rows.map Grid.ofRows
private theorem box12077_12_gram32_run0_eq : (box12077_12_gram28_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8)) = box12077_12_gram32_run0 := by decide +kernel

private theorem box12077_12_gram32_run : box12077_12_gram28_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8) = box12077_12_gram32_run0 :=
  box12077_12_gram32_run0_eq

private def box12077_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram32_run0 0 0 8 10 (-81929460027095) false).map Grid.toRows)
private def box12077_12_gram32_left : Option (Grid 12) := box12077_12_gram32_leftRows.map Grid.ofRows
private theorem box12077_12_gram32_left_eq : splitChild? row12077Orientation.signs box12077_12_gram32_run0 0 0 8 10 (-81929460027095) false = box12077_12_gram32_left := by decide +kernel

private def box12077_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram32_run0 0 0 8 10 (-81929460027095) true).map Grid.toRows)
private def box12077_12_gram32_right : Option (Grid 12) := box12077_12_gram32_rightRows.map Grid.ofRows
private theorem box12077_12_gram32_right_eq : splitChild? row12077Orientation.signs box12077_12_gram32_run0 0 0 8 10 (-81929460027095) true = box12077_12_gram32_right := by decide +kernel

private def box12077_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram32_left.bind (run row12077Orientation.signs 20 0x7194917221303210219792b6b286b2958295729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_12_gram33_run0 : Option (Grid 12) := box12077_12_gram33_run0Rows.map Grid.ofRows
private theorem box12077_12_gram33_run0_eq : (box12077_12_gram32_left.bind (run row12077Orientation.signs 20 0x7194917221303210219792b6b286b2958295729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8)) = box12077_12_gram33_run0 := by decide +kernel

private theorem box12077_12_gram33_run : box12077_12_gram32_left.bind (run row12077Orientation.signs 20 0x7194917221303210219792b6b286b2958295729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8) = box12077_12_gram33_run0 :=
  box12077_12_gram33_run0_eq

def box12077_12_gram33 : Tree 12 := .close 20 0x7194917221303210219792b6b286b2958295729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8
private theorem box12077_12_gram33_checked : box12077_12_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram33_run (by decide +kernel)

private def box12077_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram32_right.bind (run row12077Orientation.signs 17 0x719661a4a19461949174613076a863a8a38791a497ba87ba74ba64b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_12_gram34_run0 : Option (Grid 12) := box12077_12_gram34_run0Rows.map Grid.ofRows
private theorem box12077_12_gram34_run0_eq : (box12077_12_gram32_right.bind (run row12077Orientation.signs 17 0x719661a4a19461949174613076a863a8a38791a497ba87ba74ba64b9b4a9a9b8a6b8)) = box12077_12_gram34_run0 := by decide +kernel

private theorem box12077_12_gram34_run : box12077_12_gram32_right.bind (run row12077Orientation.signs 17 0x719661a4a19461949174613076a863a8a38791a497ba87ba74ba64b9b4a9a9b8a6b8) = box12077_12_gram34_run0 :=
  box12077_12_gram34_run0_eq

def box12077_12_gram34 : Tree 12 := .close 17 0x719661a4a19461949174613076a863a8a38791a497ba87ba74ba64b9b4a9a9b8a6b8
private theorem box12077_12_gram34_checked : box12077_12_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram34_run (by decide +kernel)

def box12077_12_gram32 : Tree 12 := .split 3 0x87baa6b9a9b8 8 10 (-81929460027095) box12077_12_gram33 box12077_12_gram34
private theorem box12077_12_gram32_checked : box12077_12_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram32_run box12077_12_gram32_left_eq box12077_12_gram32_right_eq box12077_12_gram33_checked box12077_12_gram34_checked

def box12077_12_gram28 : Tree 12 := .split 3 0xa9b797b887ba 10 11 (-197215400650879) box12077_12_gram29 box12077_12_gram32
private theorem box12077_12_gram28_checked : box12077_12_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram28_run box12077_12_gram28_left_eq box12077_12_gram28_right_eq box12077_12_gram29_checked box12077_12_gram32_checked

def box12077_12_gram22 : Tree 12 := .split 1 0xa6b9 8 10 (-92997719735622) box12077_12_gram23 box12077_12_gram28
private theorem box12077_12_gram22_checked : box12077_12_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram22_run box12077_12_gram22_left_eq box12077_12_gram22_right_eq box12077_12_gram23_checked box12077_12_gram28_checked

private theorem box12077_12_gram35_run : box12077_12_gram21_right.bind (run row12077Orientation.signs 0 0x0) = box12077_12_gram21_right :=
  run_from_zero row12077Orientation.signs 0 box12077_12_gram21_right

private def box12077_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram21_right 0 0 8 10 (-92997719735622) false).map Grid.toRows)
private def box12077_12_gram35_left : Option (Grid 12) := box12077_12_gram35_leftRows.map Grid.ofRows
private theorem box12077_12_gram35_left_eq : splitChild? row12077Orientation.signs box12077_12_gram21_right 0 0 8 10 (-92997719735622) false = box12077_12_gram35_left := by decide +kernel

private def box12077_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram21_right 0 0 8 10 (-92997719735622) true).map Grid.toRows)
private def box12077_12_gram35_right : Option (Grid 12) := box12077_12_gram35_rightRows.map Grid.ofRows
private theorem box12077_12_gram35_right_eq : splitChild? row12077Orientation.signs box12077_12_gram21_right 0 0 8 10 (-92997719735622) true = box12077_12_gram35_right := by decide +kernel

private def box12077_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285))).map Grid.toRows)
private def box12077_12_gram36_run0 : Option (Grid 12) := box12077_12_gram36_run0Rows.map Grid.ofRows
private theorem box12077_12_gram36_run0_eq : (box12077_12_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285)) = box12077_12_gram36_run0 := by decide +kernel

private theorem box12077_12_gram36_run : box12077_12_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285) = box12077_12_gram36_run0 :=
  box12077_12_gram36_run0_eq

private def box12077_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram36_run0 0 0 10 11 (-174465102095357) false).map Grid.toRows)
private def box12077_12_gram36_left : Option (Grid 12) := box12077_12_gram36_leftRows.map Grid.ofRows
private theorem box12077_12_gram36_left_eq : splitChild? row12077Orientation.signs box12077_12_gram36_run0 0 0 10 11 (-174465102095357) false = box12077_12_gram36_left := by decide +kernel

private def box12077_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram36_run0 0 0 10 11 (-174465102095357) true).map Grid.toRows)
private def box12077_12_gram36_right : Option (Grid 12) := box12077_12_gram36_rightRows.map Grid.ofRows
private theorem box12077_12_gram36_right_eq : splitChild? row12077Orientation.signs box12077_12_gram36_run0 0 0 10 11 (-174465102095357) true = box12077_12_gram36_right := by decide +kernel

private def box12077_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram36_left.bind (run row12077Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12077_12_gram37_run0 : Option (Grid 12) := box12077_12_gram37_run0Rows.map Grid.ofRows
private theorem box12077_12_gram37_run0_eq : (box12077_12_gram36_left.bind (run row12077Orientation.signs 1 0x87ba)) = box12077_12_gram37_run0 := by decide +kernel

private theorem box12077_12_gram37_run : box12077_12_gram36_left.bind (run row12077Orientation.signs 1 0x87ba) = box12077_12_gram37_run0 :=
  box12077_12_gram37_run0_eq

private def box12077_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram37_run0 0 0 8 10 (-104065979444149) false).map Grid.toRows)
private def box12077_12_gram37_left : Option (Grid 12) := box12077_12_gram37_leftRows.map Grid.ofRows
private theorem box12077_12_gram37_left_eq : splitChild? row12077Orientation.signs box12077_12_gram37_run0 0 0 8 10 (-104065979444149) false = box12077_12_gram37_left := by decide +kernel

private def box12077_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram37_run0 0 0 8 10 (-104065979444149) true).map Grid.toRows)
private def box12077_12_gram37_right : Option (Grid 12) := box12077_12_gram37_rightRows.map Grid.ofRows
private theorem box12077_12_gram37_right_eq : splitChild? row12077Orientation.signs box12077_12_gram37_run0 0 0 8 10 (-104065979444149) true = box12077_12_gram37_right := by decide +kernel

private def box12077_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram37_left.bind (run row12077Orientation.signs 31 0xb1a7b194a194917491322130321093b8219792b693a6b286b2957295b5a875a8b5a7b3a7a38782a69184817397ba87ba74ba84b9b4a9a9b8a6b8a3b875a8))).map Grid.toRows)
private def box12077_12_gram38_run0 : Option (Grid 12) := box12077_12_gram38_run0Rows.map Grid.ofRows
private theorem box12077_12_gram38_run0_eq : (box12077_12_gram37_left.bind (run row12077Orientation.signs 31 0xb1a7b194a194917491322130321093b8219792b693a6b286b2957295b5a875a8b5a7b3a7a38782a69184817397ba87ba74ba84b9b4a9a9b8a6b8a3b875a8)) = box12077_12_gram38_run0 := by decide +kernel

private theorem box12077_12_gram38_run : box12077_12_gram37_left.bind (run row12077Orientation.signs 31 0xb1a7b194a194917491322130321093b8219792b693a6b286b2957295b5a875a8b5a7b3a7a38782a69184817397ba87ba74ba84b9b4a9a9b8a6b8a3b875a8) = box12077_12_gram38_run0 :=
  box12077_12_gram38_run0_eq

def box12077_12_gram38 : Tree 12 := .close 31 0xb1a7b194a194917491322130321093b8219792b693a6b286b2957295b5a875a8b5a7b3a7a38782a69184817397ba87ba74ba84b9b4a9a9b8a6b8a3b875a8
private theorem box12077_12_gram38_checked : box12077_12_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram38_run (by decide +kernel)

private def box12077_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram37_right.bind (run row12077Orientation.signs 27 0xa197a1949174913221303210219792b693a6b286b295729595b8b5a8b5a7a38782a69184817397ba87ba74ba84b9b4a9a9b8a6b875a8))).map Grid.toRows)
private def box12077_12_gram39_run0 : Option (Grid 12) := box12077_12_gram39_run0Rows.map Grid.ofRows
private theorem box12077_12_gram39_run0_eq : (box12077_12_gram37_right.bind (run row12077Orientation.signs 27 0xa197a1949174913221303210219792b693a6b286b295729595b8b5a8b5a7a38782a69184817397ba87ba74ba84b9b4a9a9b8a6b875a8)) = box12077_12_gram39_run0 := by decide +kernel

private theorem box12077_12_gram39_run : box12077_12_gram37_right.bind (run row12077Orientation.signs 27 0xa197a1949174913221303210219792b693a6b286b295729595b8b5a8b5a7a38782a69184817397ba87ba74ba84b9b4a9a9b8a6b875a8) = box12077_12_gram39_run0 :=
  box12077_12_gram39_run0_eq

def box12077_12_gram39 : Tree 12 := .close 27 0xa197a1949174913221303210219792b693a6b286b295729595b8b5a8b5a7a38782a69184817397ba87ba74ba84b9b4a9a9b8a6b875a8
private theorem box12077_12_gram39_checked : box12077_12_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram39_run (by decide +kernel)

def box12077_12_gram37 : Tree 12 := .split 1 0x87ba 8 10 (-104065979444149) box12077_12_gram38 box12077_12_gram39
private theorem box12077_12_gram37_checked : box12077_12_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram37_run box12077_12_gram37_left_eq box12077_12_gram37_right_eq box12077_12_gram38_checked box12077_12_gram39_checked

private def box12077_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram36_right.bind (run row12077Orientation.signs 32 0xb1a7b1a4a194917491baa1b7b1a7b1a6b194a194719491a261a221303210219792b6b2957295a285a19491722130321072a9219792b682b6b286b2958295729595b8b5a8b5a774a675a882a697ba87ba74bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_12_gram40_run0 : Option (Grid 12) := box12077_12_gram40_run0Rows.map Grid.ofRows
private theorem box12077_12_gram40_run0_eq : (box12077_12_gram36_right.bind (run row12077Orientation.signs 32 0xb1a7b1a4a194917491baa1b7b1a7b1a6b194a194719491a261a221303210219792b6b2957295a285a19491722130321072a9219792b682b6b286b2958295729595b8b5a8b5a774a675a882a697ba87ba74bab4a9a9b8a6b8)) = box12077_12_gram40_run0 := by decide +kernel

private def box12077_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram40_run0.bind (run row12077Orientation.signs 12 0xb1a7b1a4a194917491baa1b7b1a7b1a6b194a194719491a2))).map Grid.toRows)
private def box12077_12_gram40_run32 : Option (Grid 12) := box12077_12_gram40_run32Rows.map Grid.ofRows
private theorem box12077_12_gram40_run32_eq : (box12077_12_gram40_run0.bind (run row12077Orientation.signs 12 0xb1a7b1a4a194917491baa1b7b1a7b1a6b194a194719491a2)) = box12077_12_gram40_run32 := by decide +kernel

private theorem box12077_12_gram40_run : box12077_12_gram36_right.bind (run row12077Orientation.signs 44 0xb1a7b1a4a194917491baa1b7b1a7b1a6b194a194719491a261a221303210219792b6b2957295a285a19491722130321072a9219792b682b6b286b2958295729595b8b5a8b5a774a675a882a697ba87ba74bab4a9a9b8a6b8) = box12077_12_gram40_run32 :=
  run_from_eq row12077Orientation.signs 32 12 0xb1a7b1a4a194917491baa1b7b1a7b1a6b194a194719491a261a221303210219792b6b2957295a285a19491722130321072a9219792b682b6b286b2958295729595b8b5a8b5a774a675a882a697ba87ba74bab4a9a9b8a6b8 box12077_12_gram40_run0_eq (box12077_12_gram40_run32_eq)

def box12077_12_gram40 : Tree 12 := .close 44 0xb1a7b1a4a194917491baa1b7b1a7b1a6b194a194719491a261a221303210219792b6b2957295a285a19491722130321072a9219792b682b6b286b2958295729595b8b5a8b5a774a675a882a697ba87ba74bab4a9a9b8a6b8
private theorem box12077_12_gram40_checked : box12077_12_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram40_run (by decide +kernel)

def box12077_12_gram36 : Tree 12 := .split 3 0xa6b9a9b8a285 10 11 (-174465102095357) box12077_12_gram37 box12077_12_gram40
private theorem box12077_12_gram36_checked : box12077_12_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram36_run box12077_12_gram36_left_eq box12077_12_gram36_right_eq box12077_12_gram37_checked box12077_12_gram40_checked

private def box12077_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram35_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085))).map Grid.toRows)
private def box12077_12_gram41_run0 : Option (Grid 12) := box12077_12_gram41_run0Rows.map Grid.ofRows
private theorem box12077_12_gram41_run0_eq : (box12077_12_gram35_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085)) = box12077_12_gram41_run0 := by decide +kernel

private theorem box12077_12_gram41_run : box12077_12_gram35_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085) = box12077_12_gram41_run0 :=
  box12077_12_gram41_run0_eq

private def box12077_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram41_run0 0 0 10 11 (-174465102095357) false).map Grid.toRows)
private def box12077_12_gram41_left : Option (Grid 12) := box12077_12_gram41_leftRows.map Grid.ofRows
private theorem box12077_12_gram41_left_eq : splitChild? row12077Orientation.signs box12077_12_gram41_run0 0 0 10 11 (-174465102095357) false = box12077_12_gram41_left := by decide +kernel

private def box12077_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram41_run0 0 0 10 11 (-174465102095357) true).map Grid.toRows)
private def box12077_12_gram41_right : Option (Grid 12) := box12077_12_gram41_rightRows.map Grid.ofRows
private theorem box12077_12_gram41_right_eq : splitChild? row12077Orientation.signs box12077_12_gram41_run0 0 0 10 11 (-174465102095357) true = box12077_12_gram41_right := by decide +kernel

private def box12077_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram41_left.bind (run row12077Orientation.signs 30 0x6084403143204031432040314320b28642868295729582654031431095b865b8403165b9b5a8b5a743a675a8a38797ba87ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_12_gram42_run0 : Option (Grid 12) := box12077_12_gram42_run0Rows.map Grid.ofRows
private theorem box12077_12_gram42_run0_eq : (box12077_12_gram41_left.bind (run row12077Orientation.signs 30 0x6084403143204031432040314320b28642868295729582654031431095b865b8403165b9b5a8b5a743a675a8a38797ba87ba84b964b9b4a9a9b8a6b8)) = box12077_12_gram42_run0 := by decide +kernel

private theorem box12077_12_gram42_run : box12077_12_gram41_left.bind (run row12077Orientation.signs 30 0x6084403143204031432040314320b28642868295729582654031431095b865b8403165b9b5a8b5a743a675a8a38797ba87ba84b964b9b4a9a9b8a6b8) = box12077_12_gram42_run0 :=
  box12077_12_gram42_run0_eq

private def box12077_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram42_run0 0 0 8 10 (-81929460027095) false).map Grid.toRows)
private def box12077_12_gram42_left : Option (Grid 12) := box12077_12_gram42_leftRows.map Grid.ofRows
private theorem box12077_12_gram42_left_eq : splitChild? row12077Orientation.signs box12077_12_gram42_run0 0 0 8 10 (-81929460027095) false = box12077_12_gram42_left := by decide +kernel

private def box12077_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram42_run0 0 0 8 10 (-81929460027095) true).map Grid.toRows)
private def box12077_12_gram42_right : Option (Grid 12) := box12077_12_gram42_rightRows.map Grid.ofRows
private theorem box12077_12_gram42_right_eq : splitChild? row12077Orientation.signs box12077_12_gram42_run0 0 0 8 10 (-81929460027095) true = box12077_12_gram42_right := by decide +kernel

private def box12077_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram42_left.bind (run row12077Orientation.signs 32 0x917474839172436161a061302130321063a860a82197a387a08792b643a6a376b2957295a194a064706491726032403132602130432097ba87ba74ba84b964b942b9b4a972a9a9b8a6b895b8a0b876a8b5a875a863a8a387a285b0846084403132604320))).map Grid.toRows)
private def box12077_12_gram43_run0 : Option (Grid 12) := box12077_12_gram43_run0Rows.map Grid.ofRows
private theorem box12077_12_gram43_run0_eq : (box12077_12_gram42_left.bind (run row12077Orientation.signs 32 0x917474839172436161a061302130321063a860a82197a387a08792b643a6a376b2957295a194a064706491726032403132602130432097ba87ba74ba84b964b942b9b4a972a9a9b8a6b895b8a0b876a8b5a875a863a8a387a285b0846084403132604320)) = box12077_12_gram43_run0 := by decide +kernel

private def box12077_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram43_run0.bind (run row12077Orientation.signs 18 0x917474839172436161a061302130321063a860a82197a387a08792b643a6a376b2957295))).map Grid.toRows)
private def box12077_12_gram43_run32 : Option (Grid 12) := box12077_12_gram43_run32Rows.map Grid.ofRows
private theorem box12077_12_gram43_run32_eq : (box12077_12_gram43_run0.bind (run row12077Orientation.signs 18 0x917474839172436161a061302130321063a860a82197a387a08792b643a6a376b2957295)) = box12077_12_gram43_run32 := by decide +kernel

private theorem box12077_12_gram43_run : box12077_12_gram42_left.bind (run row12077Orientation.signs 50 0x917474839172436161a061302130321063a860a82197a387a08792b643a6a376b2957295a194a064706491726032403132602130432097ba87ba74ba84b964b942b9b4a972a9a9b8a6b895b8a0b876a8b5a875a863a8a387a285b0846084403132604320) = box12077_12_gram43_run32 :=
  run_from_eq row12077Orientation.signs 32 18 0x917474839172436161a061302130321063a860a82197a387a08792b643a6a376b2957295a194a064706491726032403132602130432097ba87ba74ba84b964b942b9b4a972a9a9b8a6b895b8a0b876a8b5a875a863a8a387a285b0846084403132604320 box12077_12_gram43_run0_eq (box12077_12_gram43_run32_eq)

def box12077_12_gram43 : Tree 12 := .close 50 0x917474839172436161a061302130321063a860a82197a387a08792b643a6a376b2957295a194a064706491726032403132602130432097ba87ba74ba84b964b942b9b4a972a9a9b8a6b895b8a0b876a8b5a875a863a8a387a285b0846084403132604320
private theorem box12077_12_gram43_checked : box12077_12_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram43_run (by decide +kernel)

private def box12077_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram42_right.bind (run row12077Orientation.signs 22 0x91749172723021303210219792b6b295729591a470644031432097ba74ba64b942b9b4a9a9b876a8b5a875a8))).map Grid.toRows)
private def box12077_12_gram44_run0 : Option (Grid 12) := box12077_12_gram44_run0Rows.map Grid.ofRows
private theorem box12077_12_gram44_run0_eq : (box12077_12_gram42_right.bind (run row12077Orientation.signs 22 0x91749172723021303210219792b6b295729591a470644031432097ba74ba64b942b9b4a9a9b876a8b5a875a8)) = box12077_12_gram44_run0 := by decide +kernel

private theorem box12077_12_gram44_run : box12077_12_gram42_right.bind (run row12077Orientation.signs 22 0x91749172723021303210219792b6b295729591a470644031432097ba74ba64b942b9b4a9a9b876a8b5a875a8) = box12077_12_gram44_run0 :=
  box12077_12_gram44_run0_eq

def box12077_12_gram44 : Tree 12 := .close 22 0x91749172723021303210219792b6b295729591a470644031432097ba74ba64b942b9b4a9a9b876a8b5a875a8
private theorem box12077_12_gram44_checked : box12077_12_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram44_run (by decide +kernel)

def box12077_12_gram42 : Tree 12 := .split 30 0x6084403143204031432040314320b28642868295729582654031431095b865b8403165b9b5a8b5a743a675a8a38797ba87ba84b964b9b4a9a9b8a6b8 8 10 (-81929460027095) box12077_12_gram43 box12077_12_gram44
private theorem box12077_12_gram42_checked : box12077_12_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram42_run box12077_12_gram42_left_eq box12077_12_gram42_right_eq box12077_12_gram43_checked box12077_12_gram44_checked

private def box12077_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram41_right.bind (run row12077Orientation.signs 32 0x204142314031326021402130432043ba42b9a3b863b8b3a792b6b295a364603240313260432060a8a064603240313260432042b9a0b7a08792b643a6b286b2958295826560847064403165b995b8b5a863a8b5a743a6a37676a875a863a8a38787ba74ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_12_gram45_run0 : Option (Grid 12) := box12077_12_gram45_run0Rows.map Grid.ofRows
private theorem box12077_12_gram45_run0_eq : (box12077_12_gram41_right.bind (run row12077Orientation.signs 32 0x204142314031326021402130432043ba42b9a3b863b8b3a792b6b295a364603240313260432060a8a064603240313260432042b9a0b7a08792b643a6b286b2958295826560847064403165b995b8b5a863a8b5a743a6a37676a875a863a8a38787ba74ba84b964b9b4a9a9b8a6b8)) = box12077_12_gram45_run0 := by decide +kernel

private def box12077_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram45_run0.bind (run row12077Orientation.signs 23 0x204142314031326021402130432043ba42b9a3b863b8b3a792b6b295a364603240313260432060a8a06460324031))).map Grid.toRows)
private def box12077_12_gram45_run32 : Option (Grid 12) := box12077_12_gram45_run32Rows.map Grid.ofRows
private theorem box12077_12_gram45_run32_eq : (box12077_12_gram45_run0.bind (run row12077Orientation.signs 23 0x204142314031326021402130432043ba42b9a3b863b8b3a792b6b295a364603240313260432060a8a06460324031)) = box12077_12_gram45_run32 := by decide +kernel

private theorem box12077_12_gram45_run : box12077_12_gram41_right.bind (run row12077Orientation.signs 55 0x204142314031326021402130432043ba42b9a3b863b8b3a792b6b295a364603240313260432060a8a064603240313260432042b9a0b7a08792b643a6b286b2958295826560847064403165b995b8b5a863a8b5a743a6a37676a875a863a8a38787ba74ba84b964b9b4a9a9b8a6b8) = box12077_12_gram45_run32 :=
  run_from_eq row12077Orientation.signs 32 23 0x204142314031326021402130432043ba42b9a3b863b8b3a792b6b295a364603240313260432060a8a064603240313260432042b9a0b7a08792b643a6b286b2958295826560847064403165b995b8b5a863a8b5a743a6a37676a875a863a8a38787ba74ba84b964b9b4a9a9b8a6b8 box12077_12_gram45_run0_eq (box12077_12_gram45_run32_eq)

def box12077_12_gram45 : Tree 12 := .close 55 0x204142314031326021402130432043ba42b9a3b863b8b3a792b6b295a364603240313260432060a8a064603240313260432042b9a0b7a08792b643a6b286b2958295826560847064403165b995b8b5a863a8b5a743a6a37676a875a863a8a38787ba74ba84b964b9b4a9a9b8a6b8
private theorem box12077_12_gram45_checked : box12077_12_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram45_run (by decide +kernel)

def box12077_12_gram41 : Tree 12 := .split 3 0xa6b9a9b8a085 10 11 (-174465102095357) box12077_12_gram42 box12077_12_gram45
private theorem box12077_12_gram41_checked : box12077_12_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram41_run box12077_12_gram41_left_eq box12077_12_gram41_right_eq box12077_12_gram42_checked box12077_12_gram45_checked

def box12077_12_gram35 : Tree 12 := .split 0 0x0 8 10 (-92997719735622) box12077_12_gram36 box12077_12_gram41
private theorem box12077_12_gram35_checked : box12077_12_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram35_run box12077_12_gram35_left_eq box12077_12_gram35_right_eq box12077_12_gram36_checked box12077_12_gram41_checked

def box12077_12_gram21 : Tree 12 := .split 0 0x0 10 11 (-185840251373118) box12077_12_gram22 box12077_12_gram35
private theorem box12077_12_gram21_checked : box12077_12_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram21_run box12077_12_gram21_left_eq box12077_12_gram21_right_eq box12077_12_gram22_checked box12077_12_gram35_checked

private theorem box12077_12_gram46_run : box12077_12_gram20_right.bind (run row12077Orientation.signs 0 0x0) = box12077_12_gram20_right :=
  run_from_zero row12077Orientation.signs 0 box12077_12_gram20_right

private def box12077_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram20_right 0 0 10 11 (-185840251373118) false).map Grid.toRows)
private def box12077_12_gram46_left : Option (Grid 12) := box12077_12_gram46_leftRows.map Grid.ofRows
private theorem box12077_12_gram46_left_eq : splitChild? row12077Orientation.signs box12077_12_gram20_right 0 0 10 11 (-185840251373118) false = box12077_12_gram46_left := by decide +kernel

private def box12077_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram20_right 0 0 10 11 (-185840251373118) true).map Grid.toRows)
private def box12077_12_gram46_right : Option (Grid 12) := box12077_12_gram46_rightRows.map Grid.ofRows
private theorem box12077_12_gram46_right_eq : splitChild? row12077Orientation.signs box12077_12_gram20_right 0 0 10 11 (-185840251373118) true = box12077_12_gram46_right := by decide +kernel

private theorem box12077_12_gram47_run : box12077_12_gram46_left.bind (run row12077Orientation.signs 0 0x0) = box12077_12_gram46_left :=
  run_from_zero row12077Orientation.signs 0 box12077_12_gram46_left

private def box12077_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram46_left 0 0 8 10 (-48724680901513) false).map Grid.toRows)
private def box12077_12_gram47_left : Option (Grid 12) := box12077_12_gram47_leftRows.map Grid.ofRows
private theorem box12077_12_gram47_left_eq : splitChild? row12077Orientation.signs box12077_12_gram46_left 0 0 8 10 (-48724680901513) false = box12077_12_gram47_left := by decide +kernel

private def box12077_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram46_left 0 0 8 10 (-48724680901513) true).map Grid.toRows)
private def box12077_12_gram47_right : Option (Grid 12) := box12077_12_gram47_rightRows.map Grid.ofRows
private theorem box12077_12_gram47_right_eq : splitChild? row12077Orientation.signs box12077_12_gram46_left 0 0 8 10 (-48724680901513) true = box12077_12_gram47_right := by decide +kernel

private def box12077_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram47_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_12_gram48_run0 : Option (Grid 12) := box12077_12_gram48_run0Rows.map Grid.ofRows
private theorem box12077_12_gram48_run0_eq : (box12077_12_gram47_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_12_gram48_run0 := by decide +kernel

private theorem box12077_12_gram48_run : box12077_12_gram47_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_12_gram48_run0 :=
  box12077_12_gram48_run0_eq

private def box12077_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram48_run0 0 0 10 11 (-197215400650879) false).map Grid.toRows)
private def box12077_12_gram48_left : Option (Grid 12) := box12077_12_gram48_leftRows.map Grid.ofRows
private theorem box12077_12_gram48_left_eq : splitChild? row12077Orientation.signs box12077_12_gram48_run0 0 0 10 11 (-197215400650879) false = box12077_12_gram48_left := by decide +kernel

private def box12077_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram48_run0 0 0 10 11 (-197215400650879) true).map Grid.toRows)
private def box12077_12_gram48_right : Option (Grid 12) := box12077_12_gram48_rightRows.map Grid.ofRows
private theorem box12077_12_gram48_right_eq : splitChild? row12077Orientation.signs box12077_12_gram48_run0 0 0 10 11 (-197215400650879) true = box12077_12_gram48_right := by decide +kernel

private def box12077_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram48_left.bind (run row12077Orientation.signs 10 0x7295a6b876b875a891a497ba87baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_12_gram49_run0 : Option (Grid 12) := box12077_12_gram49_run0Rows.map Grid.ofRows
private theorem box12077_12_gram49_run0_eq : (box12077_12_gram48_left.bind (run row12077Orientation.signs 10 0x7295a6b876b875a891a497ba87baa6b9a9b8a9b7)) = box12077_12_gram49_run0 := by decide +kernel

private theorem box12077_12_gram49_run : box12077_12_gram48_left.bind (run row12077Orientation.signs 10 0x7295a6b876b875a891a497ba87baa6b9a9b8a9b7) = box12077_12_gram49_run0 :=
  box12077_12_gram49_run0_eq

private def box12077_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram49_run0 0 0 8 10 (-59792940610040) false).map Grid.toRows)
private def box12077_12_gram49_left : Option (Grid 12) := box12077_12_gram49_leftRows.map Grid.ofRows
private theorem box12077_12_gram49_left_eq : splitChild? row12077Orientation.signs box12077_12_gram49_run0 0 0 8 10 (-59792940610040) false = box12077_12_gram49_left := by decide +kernel

private def box12077_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram49_run0 0 0 8 10 (-59792940610040) true).map Grid.toRows)
private def box12077_12_gram49_right : Option (Grid 12) := box12077_12_gram49_rightRows.map Grid.ofRows
private theorem box12077_12_gram49_right_eq : splitChild? row12077Orientation.signs box12077_12_gram49_run0 0 0 8 10 (-59792940610040) true = box12077_12_gram49_right := by decide +kernel

private def box12077_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram49_left.bind (run row12077Orientation.signs 13 0x61a7a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_12_gram50_run0 : Option (Grid 12) := box12077_12_gram50_run0Rows.map Grid.ofRows
private theorem box12077_12_gram50_run0_eq : (box12077_12_gram49_left.bind (run row12077Orientation.signs 13 0x61a7a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8)) = box12077_12_gram50_run0 := by decide +kernel

private theorem box12077_12_gram50_run : box12077_12_gram49_left.bind (run row12077Orientation.signs 13 0x61a7a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8) = box12077_12_gram50_run0 :=
  box12077_12_gram50_run0_eq

def box12077_12_gram50 : Tree 12 := .close 13 0x61a7a19661a4a19461949174917297ba74ba64b9b4a9a9b8a6b8
private theorem box12077_12_gram50_checked : box12077_12_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram50_run (by decide +kernel)

private def box12077_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram49_right.bind (run row12077Orientation.signs 17 0x61a881a761a7a1976197a194619491748173917297ba87ba74bab4a9a9b8a6b876a8))).map Grid.toRows)
private def box12077_12_gram51_run0 : Option (Grid 12) := box12077_12_gram51_run0Rows.map Grid.ofRows
private theorem box12077_12_gram51_run0_eq : (box12077_12_gram49_right.bind (run row12077Orientation.signs 17 0x61a881a761a7a1976197a194619491748173917297ba87ba74bab4a9a9b8a6b876a8)) = box12077_12_gram51_run0 := by decide +kernel

private theorem box12077_12_gram51_run : box12077_12_gram49_right.bind (run row12077Orientation.signs 17 0x61a881a761a7a1976197a194619491748173917297ba87ba74bab4a9a9b8a6b876a8) = box12077_12_gram51_run0 :=
  box12077_12_gram51_run0_eq

def box12077_12_gram51 : Tree 12 := .close 17 0x61a881a761a7a1976197a194619491748173917297ba87ba74bab4a9a9b8a6b876a8
private theorem box12077_12_gram51_checked : box12077_12_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram51_run (by decide +kernel)

def box12077_12_gram49 : Tree 12 := .split 10 0x7295a6b876b875a891a497ba87baa6b9a9b8a9b7 8 10 (-59792940610040) box12077_12_gram50 box12077_12_gram51
private theorem box12077_12_gram49_checked : box12077_12_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram49_run box12077_12_gram49_left_eq box12077_12_gram49_right_eq box12077_12_gram50_checked box12077_12_gram51_checked

private def box12077_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram48_right.bind (run row12077Orientation.signs 30 0x7194917491a7a19491727230213032102197706440317230431043a67064403163a843a67295a6b876b875a8a38791a497ba87ba74baa6b9b4a9a9b8))).map Grid.toRows)
private def box12077_12_gram52_run0 : Option (Grid 12) := box12077_12_gram52_run0Rows.map Grid.ofRows
private theorem box12077_12_gram52_run0_eq : (box12077_12_gram48_right.bind (run row12077Orientation.signs 30 0x7194917491a7a19491727230213032102197706440317230431043a67064403163a843a67295a6b876b875a8a38791a497ba87ba74baa6b9b4a9a9b8)) = box12077_12_gram52_run0 := by decide +kernel

private theorem box12077_12_gram52_run : box12077_12_gram48_right.bind (run row12077Orientation.signs 30 0x7194917491a7a19491727230213032102197706440317230431043a67064403163a843a67295a6b876b875a8a38791a497ba87ba74baa6b9b4a9a9b8) = box12077_12_gram52_run0 :=
  box12077_12_gram52_run0_eq

def box12077_12_gram52 : Tree 12 := .close 30 0x7194917491a7a19491727230213032102197706440317230431043a67064403163a843a67295a6b876b875a8a38791a497ba87ba74baa6b9b4a9a9b8
private theorem box12077_12_gram52_checked : box12077_12_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram52_run (by decide +kernel)

def box12077_12_gram48 : Tree 12 := .split 3 0xa9b797b887ba 10 11 (-197215400650879) box12077_12_gram49 box12077_12_gram52
private theorem box12077_12_gram48_checked : box12077_12_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram48_run box12077_12_gram48_left_eq box12077_12_gram48_right_eq box12077_12_gram49_checked box12077_12_gram52_checked

private def box12077_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram47_right.bind (run row12077Orientation.signs 5 0xa9b797b875a887ba87a5))).map Grid.toRows)
private def box12077_12_gram53_run0 : Option (Grid 12) := box12077_12_gram53_run0Rows.map Grid.ofRows
private theorem box12077_12_gram53_run0_eq : (box12077_12_gram47_right.bind (run row12077Orientation.signs 5 0xa9b797b875a887ba87a5)) = box12077_12_gram53_run0 := by decide +kernel

private theorem box12077_12_gram53_run : box12077_12_gram47_right.bind (run row12077Orientation.signs 5 0xa9b797b875a887ba87a5) = box12077_12_gram53_run0 :=
  box12077_12_gram53_run0_eq

private def box12077_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram53_run0 0 0 10 11 (-197215400650879) false).map Grid.toRows)
private def box12077_12_gram53_left : Option (Grid 12) := box12077_12_gram53_leftRows.map Grid.ofRows
private theorem box12077_12_gram53_left_eq : splitChild? row12077Orientation.signs box12077_12_gram53_run0 0 0 10 11 (-197215400650879) false = box12077_12_gram53_left := by decide +kernel

private def box12077_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram53_run0 0 0 10 11 (-197215400650879) true).map Grid.toRows)
private def box12077_12_gram53_right : Option (Grid 12) := box12077_12_gram53_rightRows.map Grid.ofRows
private theorem box12077_12_gram53_right_eq : splitChild? row12077Orientation.signs box12077_12_gram53_run0 0 0 10 11 (-197215400650879) true = box12077_12_gram53_right := by decide +kernel

private def box12077_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram53_left.bind (run row12077Orientation.signs 23 0x917661949174617461a791a4a194917297ba74bab4a9a9b8b4a774a6a986729597b8a6b876b887baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_12_gram54_run0 : Option (Grid 12) := box12077_12_gram54_run0Rows.map Grid.ofRows
private theorem box12077_12_gram54_run0_eq : (box12077_12_gram53_left.bind (run row12077Orientation.signs 23 0x917661949174617461a791a4a194917297ba74bab4a9a9b8b4a774a6a986729597b8a6b876b887baa6b9a9b8a9b7)) = box12077_12_gram54_run0 := by decide +kernel

private theorem box12077_12_gram54_run : box12077_12_gram53_left.bind (run row12077Orientation.signs 23 0x917661949174617461a791a4a194917297ba74bab4a9a9b8b4a774a6a986729597b8a6b876b887baa6b9a9b8a9b7) = box12077_12_gram54_run0 :=
  box12077_12_gram54_run0_eq

def box12077_12_gram54 : Tree 12 := .close 23 0x917661949174617461a791a4a194917297ba74bab4a9a9b8b4a774a6a986729597b8a6b876b887baa6b9a9b8a9b7
private theorem box12077_12_gram54_checked : box12077_12_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram54_run (by decide +kernel)

private def box12077_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram53_right.bind (run row12077Orientation.signs 16 0x61a76197a194619491749172a6b876a8729591a497ba87ba74baa6b9b4a9a9b8))).map Grid.toRows)
private def box12077_12_gram55_run0 : Option (Grid 12) := box12077_12_gram55_run0Rows.map Grid.ofRows
private theorem box12077_12_gram55_run0_eq : (box12077_12_gram53_right.bind (run row12077Orientation.signs 16 0x61a76197a194619491749172a6b876a8729591a497ba87ba74baa6b9b4a9a9b8)) = box12077_12_gram55_run0 := by decide +kernel

private theorem box12077_12_gram55_run : box12077_12_gram53_right.bind (run row12077Orientation.signs 16 0x61a76197a194619491749172a6b876a8729591a497ba87ba74baa6b9b4a9a9b8) = box12077_12_gram55_run0 :=
  box12077_12_gram55_run0_eq

def box12077_12_gram55 : Tree 12 := .close 16 0x61a76197a194619491749172a6b876a8729591a497ba87ba74baa6b9b4a9a9b8
private theorem box12077_12_gram55_checked : box12077_12_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram55_run (by decide +kernel)

def box12077_12_gram53 : Tree 12 := .split 5 0xa9b797b875a887ba87a5 10 11 (-197215400650879) box12077_12_gram54 box12077_12_gram55
private theorem box12077_12_gram53_checked : box12077_12_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram53_run box12077_12_gram53_left_eq box12077_12_gram53_right_eq box12077_12_gram54_checked box12077_12_gram55_checked

def box12077_12_gram47 : Tree 12 := .split 0 0x0 8 10 (-48724680901513) box12077_12_gram48 box12077_12_gram53
private theorem box12077_12_gram47_checked : box12077_12_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram47_run box12077_12_gram47_left_eq box12077_12_gram47_right_eq box12077_12_gram48_checked box12077_12_gram53_checked

private def box12077_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram46_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_12_gram56_run0 : Option (Grid 12) := box12077_12_gram56_run0Rows.map Grid.ofRows
private theorem box12077_12_gram56_run0_eq : (box12077_12_gram46_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_12_gram56_run0 := by decide +kernel

private theorem box12077_12_gram56_run : box12077_12_gram46_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_12_gram56_run0 :=
  box12077_12_gram56_run0_eq

private def box12077_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram56_run0 0 0 8 10 (-48724680901513) false).map Grid.toRows)
private def box12077_12_gram56_left : Option (Grid 12) := box12077_12_gram56_leftRows.map Grid.ofRows
private theorem box12077_12_gram56_left_eq : splitChild? row12077Orientation.signs box12077_12_gram56_run0 0 0 8 10 (-48724680901513) false = box12077_12_gram56_left := by decide +kernel

private def box12077_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram56_run0 0 0 8 10 (-48724680901513) true).map Grid.toRows)
private def box12077_12_gram56_right : Option (Grid 12) := box12077_12_gram56_rightRows.map Grid.ofRows
private theorem box12077_12_gram56_right_eq : splitChild? row12077Orientation.signs box12077_12_gram56_run0 0 0 8 10 (-48724680901513) true = box12077_12_gram56_right := by decide +kernel

private def box12077_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram56_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_12_gram57_run0 : Option (Grid 12) := box12077_12_gram57_run0Rows.map Grid.ofRows
private theorem box12077_12_gram57_run0_eq : (box12077_12_gram56_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_12_gram57_run0 := by decide +kernel

private theorem box12077_12_gram57_run : box12077_12_gram56_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_12_gram57_run0 :=
  box12077_12_gram57_run0_eq

private def box12077_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram57_run0 0 0 10 11 (-174465102095357) false).map Grid.toRows)
private def box12077_12_gram57_left : Option (Grid 12) := box12077_12_gram57_leftRows.map Grid.ofRows
private theorem box12077_12_gram57_left_eq : splitChild? row12077Orientation.signs box12077_12_gram57_run0 0 0 10 11 (-174465102095357) false = box12077_12_gram57_left := by decide +kernel

private def box12077_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram57_run0 0 0 10 11 (-174465102095357) true).map Grid.toRows)
private def box12077_12_gram57_right : Option (Grid 12) := box12077_12_gram57_rightRows.map Grid.ofRows
private theorem box12077_12_gram57_right_eq : splitChild? row12077Orientation.signs box12077_12_gram57_run0 0 0 10 11 (-174465102095357) true = box12077_12_gram57_right := by decide +kernel

private def box12077_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram57_left.bind (run row12077Orientation.signs 11 0x312021977295917475a891a497ba87ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_12_gram58_run0 : Option (Grid 12) := box12077_12_gram58_run0Rows.map Grid.ofRows
private theorem box12077_12_gram58_run0_eq : (box12077_12_gram57_left.bind (run row12077Orientation.signs 11 0x312021977295917475a891a497ba87ba74bab4a9a9b8)) = box12077_12_gram58_run0 := by decide +kernel

private theorem box12077_12_gram58_run : box12077_12_gram57_left.bind (run row12077Orientation.signs 11 0x312021977295917475a891a497ba87ba74bab4a9a9b8) = box12077_12_gram58_run0 :=
  box12077_12_gram58_run0_eq

def box12077_12_gram58 : Tree 12 := .close 11 0x312021977295917475a891a497ba87ba74bab4a9a9b8
private theorem box12077_12_gram58_checked : box12077_12_gram58.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram58_run (by decide +kernel)

private def box12077_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram57_right.bind (run row12077Orientation.signs 19 0x91a7a19791a4a19471949164a18381636174613074ba76a863a8a38797ba87bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_12_gram59_run0 : Option (Grid 12) := box12077_12_gram59_run0Rows.map Grid.ofRows
private theorem box12077_12_gram59_run0_eq : (box12077_12_gram57_right.bind (run row12077Orientation.signs 19 0x91a7a19791a4a19471949164a18381636174613074ba76a863a8a38797ba87bab4a9a9b8a6b8)) = box12077_12_gram59_run0 := by decide +kernel

private theorem box12077_12_gram59_run : box12077_12_gram57_right.bind (run row12077Orientation.signs 19 0x91a7a19791a4a19471949164a18381636174613074ba76a863a8a38797ba87bab4a9a9b8a6b8) = box12077_12_gram59_run0 :=
  box12077_12_gram59_run0_eq

def box12077_12_gram59 : Tree 12 := .close 19 0x91a7a19791a4a19471949164a18381636174613074ba76a863a8a38797ba87bab4a9a9b8a6b8
private theorem box12077_12_gram59_checked : box12077_12_gram59.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram59_run (by decide +kernel)

def box12077_12_gram57 : Tree 12 := .split 2 0xa6b9a9b8 10 11 (-174465102095357) box12077_12_gram58 box12077_12_gram59
private theorem box12077_12_gram57_checked : box12077_12_gram57.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram57_run box12077_12_gram57_left_eq box12077_12_gram57_right_eq box12077_12_gram58_checked box12077_12_gram59_checked

private def box12077_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram56_right.bind (run row12077Orientation.signs 32 0x80b6b096908680a5908590a460a4a064a0635092603240313260431063a860a8a3b7a0b743a6b096908590a4b084706450929041403150b8b3a863a8a3b7b3a743a6b3a863a8a3b79085b084b3a8a3b7b3a8a3b7b3a8b3a7a38787a691a4403174bab4a9a9b876a860a8b4a684a643a6a98687baa6b8b5a8a085a083))).map Grid.toRows)
private def box12077_12_gram60_run0 : Option (Grid 12) := box12077_12_gram60_run0Rows.map Grid.ofRows
private theorem box12077_12_gram60_run0_eq : (box12077_12_gram56_right.bind (run row12077Orientation.signs 32 0x80b6b096908680a5908590a460a4a064a0635092603240313260431063a860a8a3b7a0b743a6b096908590a4b084706450929041403150b8b3a863a8a3b7b3a743a6b3a863a8a3b79085b084b3a8a3b7b3a8a3b7b3a8b3a7a38787a691a4403174bab4a9a9b876a860a8b4a684a643a6a98687baa6b8b5a8a085a083)) = box12077_12_gram60_run0 := by decide +kernel

private def box12077_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram60_run0.bind (run row12077Orientation.signs 30 0x80b6b096908680a5908590a460a4a064a0635092603240313260431063a860a8a3b7a0b743a6b096908590a4b084706450929041403150b8b3a863a8))).map Grid.toRows)
private def box12077_12_gram60_run32 : Option (Grid 12) := box12077_12_gram60_run32Rows.map Grid.ofRows
private theorem box12077_12_gram60_run32_eq : (box12077_12_gram60_run0.bind (run row12077Orientation.signs 30 0x80b6b096908680a5908590a460a4a064a0635092603240313260431063a860a8a3b7a0b743a6b096908590a4b084706450929041403150b8b3a863a8)) = box12077_12_gram60_run32 := by decide +kernel

private theorem box12077_12_gram60_run : box12077_12_gram56_right.bind (run row12077Orientation.signs 62 0x80b6b096908680a5908590a460a4a064a0635092603240313260431063a860a8a3b7a0b743a6b096908590a4b084706450929041403150b8b3a863a8a3b7b3a743a6b3a863a8a3b79085b084b3a8a3b7b3a8a3b7b3a8b3a7a38787a691a4403174bab4a9a9b876a860a8b4a684a643a6a98687baa6b8b5a8a085a083) = box12077_12_gram60_run32 :=
  run_from_eq row12077Orientation.signs 32 30 0x80b6b096908680a5908590a460a4a064a0635092603240313260431063a860a8a3b7a0b743a6b096908590a4b084706450929041403150b8b3a863a8a3b7b3a743a6b3a863a8a3b79085b084b3a8a3b7b3a8a3b7b3a8b3a7a38787a691a4403174bab4a9a9b876a860a8b4a684a643a6a98687baa6b8b5a8a085a083 box12077_12_gram60_run0_eq (box12077_12_gram60_run32_eq)

def box12077_12_gram60 : Tree 12 := .close 62 0x80b6b096908680a5908590a460a4a064a0635092603240313260431063a860a8a3b7a0b743a6b096908590a4b084706450929041403150b8b3a863a8a3b7b3a743a6b3a863a8a3b79085b084b3a8a3b7b3a8a3b7b3a8b3a7a38787a691a4403174bab4a9a9b876a860a8b4a684a643a6a98687baa6b8b5a8a085a083
private theorem box12077_12_gram60_checked : box12077_12_gram60.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram60_run (by decide +kernel)

def box12077_12_gram56 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-48724680901513) box12077_12_gram57 box12077_12_gram60
private theorem box12077_12_gram56_checked : box12077_12_gram56.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram56_run box12077_12_gram56_left_eq box12077_12_gram56_right_eq box12077_12_gram57_checked box12077_12_gram60_checked

def box12077_12_gram46 : Tree 12 := .split 0 0x0 10 11 (-185840251373118) box12077_12_gram47 box12077_12_gram56
private theorem box12077_12_gram46_checked : box12077_12_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram46_run box12077_12_gram46_left_eq box12077_12_gram46_right_eq box12077_12_gram47_checked box12077_12_gram56_checked

def box12077_12_gram20 : Tree 12 := .split 0 0x0 8 10 (-70861200318567) box12077_12_gram21 box12077_12_gram46
theorem box12077_12_gram20_checked : box12077_12_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram20_run box12077_12_gram20_left_eq box12077_12_gram20_right_eq box12077_12_gram21_checked box12077_12_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
