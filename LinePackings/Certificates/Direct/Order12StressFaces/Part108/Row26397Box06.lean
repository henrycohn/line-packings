module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26397_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box26397_6_start : Option (Grid 12) := box26397_6_startRows.map Grid.ofRows
private theorem box26397_6_start_eq : (some (angleStart row26397Pattern row26397Cuts (206004498580110, 206373934487043))) = box26397_6_start := by decide +kernel

private def box26397_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_start.bind (run row26397Orientation.signs 8 0x321071b895a3a04390435261b0616031))).map Grid.toRows)
private def box26397_6_gram0_run0 : Option (Grid 12) := box26397_6_gram0_run0Rows.map Grid.ofRows
private theorem box26397_6_gram0_run0_eq : (box26397_6_start.bind (run row26397Orientation.signs 8 0x321071b895a3a04390435261b0616031)) = box26397_6_gram0_run0 := by decide +kernel

private theorem box26397_6_gram0_run : box26397_6_start.bind (run row26397Orientation.signs 8 0x321071b895a3a04390435261b0616031) = box26397_6_gram0_run0 :=
  box26397_6_gram0_run0_eq

private def box26397_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram0_run0 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box26397_6_gram0_left : Option (Grid 12) := box26397_6_gram0_leftRows.map Grid.ofRows
private theorem box26397_6_gram0_left_eq : splitChild? row26397Orientation.signs box26397_6_gram0_run0 0 0 4 7 (-113219021286511) false = box26397_6_gram0_left := by decide +kernel

private def box26397_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram0_run0 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box26397_6_gram0_right : Option (Grid 12) := box26397_6_gram0_rightRows.map Grid.ofRows
private theorem box26397_6_gram0_right_eq : splitChild? row26397Orientation.signs box26397_6_gram0_run0 0 0 4 7 (-113219021286511) true = box26397_6_gram0_right := by decide +kernel

private def box26397_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram0_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_6_gram1_run0 : Option (Grid 12) := box26397_6_gram1_run0Rows.map Grid.ofRows
private theorem box26397_6_gram1_run0_eq : (box26397_6_gram0_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_6_gram1_run0 := by decide +kernel

private theorem box26397_6_gram1_run : box26397_6_gram0_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_6_gram1_run0 :=
  box26397_6_gram1_run0_eq

private def box26397_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram1_run0 0 0 2 4 (-107767246188841) false).map Grid.toRows)
private def box26397_6_gram1_left : Option (Grid 12) := box26397_6_gram1_leftRows.map Grid.ofRows
private theorem box26397_6_gram1_left_eq : splitChild? row26397Orientation.signs box26397_6_gram1_run0 0 0 2 4 (-107767246188841) false = box26397_6_gram1_left := by decide +kernel

private def box26397_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram1_run0 0 0 2 4 (-107767246188841) true).map Grid.toRows)
private def box26397_6_gram1_right : Option (Grid 12) := box26397_6_gram1_rightRows.map Grid.ofRows
private theorem box26397_6_gram1_right_eq : splitChild? row26397Orientation.signs box26397_6_gram1_run0 0 0 2 4 (-107767246188841) true = box26397_6_gram1_right := by decide +kernel

private def box26397_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_6_gram2_run0 : Option (Grid 12) := box26397_6_gram2_run0Rows.map Grid.ofRows
private theorem box26397_6_gram2_run0_eq : (box26397_6_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_6_gram2_run0 := by decide +kernel

private theorem box26397_6_gram2_run : box26397_6_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_6_gram2_run0 :=
  box26397_6_gram2_run0_eq

private def box26397_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram2_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box26397_6_gram2_left : Option (Grid 12) := box26397_6_gram2_leftRows.map Grid.ofRows
private theorem box26397_6_gram2_left_eq : splitChild? row26397Orientation.signs box26397_6_gram2_run0 0 0 4 7 (-159796477886777) false = box26397_6_gram2_left := by decide +kernel

private def box26397_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram2_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box26397_6_gram2_right : Option (Grid 12) := box26397_6_gram2_rightRows.map Grid.ofRows
private theorem box26397_6_gram2_right_eq : splitChild? row26397Orientation.signs box26397_6_gram2_run0 0 0 4 7 (-159796477886777) true = box26397_6_gram2_right := by decide +kernel

private def box26397_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_6_gram3_run0 : Option (Grid 12) := box26397_6_gram3_run0Rows.map Grid.ofRows
private theorem box26397_6_gram3_run0_eq : (box26397_6_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_6_gram3_run0 := by decide +kernel

private theorem box26397_6_gram3_run : box26397_6_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_6_gram3_run0 :=
  box26397_6_gram3_run0_eq

def box26397_6_gram3 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_6_gram3_checked : box26397_6_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram3_run (by decide +kernel)

private theorem box26397_6_gram4_run : box26397_6_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram2_right

private def box26397_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram2_right 0 0 2 4 (-144793934760015) false).map Grid.toRows)
private def box26397_6_gram4_left : Option (Grid 12) := box26397_6_gram4_leftRows.map Grid.ofRows
private theorem box26397_6_gram4_left_eq : splitChild? row26397Orientation.signs box26397_6_gram2_right 0 0 2 4 (-144793934760015) false = box26397_6_gram4_left := by decide +kernel

private def box26397_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram2_right 0 0 2 4 (-144793934760015) true).map Grid.toRows)
private def box26397_6_gram4_right : Option (Grid 12) := box26397_6_gram4_rightRows.map Grid.ofRows
private theorem box26397_6_gram4_right_eq : splitChild? row26397Orientation.signs box26397_6_gram2_right 0 0 2 4 (-144793934760015) true = box26397_6_gram4_right := by decide +kernel

private def box26397_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_6_gram5_run0 : Option (Grid 12) := box26397_6_gram5_run0Rows.map Grid.ofRows
private theorem box26397_6_gram5_run0_eq : (box26397_6_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_6_gram5_run0 := by decide +kernel

private theorem box26397_6_gram5_run : box26397_6_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_6_gram5_run0 :=
  box26397_6_gram5_run0_eq

def box26397_6_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_6_gram5_checked : box26397_6_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram5_run (by decide +kernel)

private def box26397_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram4_right.bind (run row26397Orientation.signs 10 0x5432529391326340639460949674927471647642))).map Grid.toRows)
private def box26397_6_gram6_run0 : Option (Grid 12) := box26397_6_gram6_run0Rows.map Grid.ofRows
private theorem box26397_6_gram6_run0_eq : (box26397_6_gram4_right.bind (run row26397Orientation.signs 10 0x5432529391326340639460949674927471647642)) = box26397_6_gram6_run0 := by decide +kernel

private theorem box26397_6_gram6_run : box26397_6_gram4_right.bind (run row26397Orientation.signs 10 0x5432529391326340639460949674927471647642) = box26397_6_gram6_run0 :=
  box26397_6_gram6_run0_eq

private def box26397_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram6_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box26397_6_gram6_left : Option (Grid 12) := box26397_6_gram6_leftRows.map Grid.ofRows
private theorem box26397_6_gram6_left_eq : splitChild? row26397Orientation.signs box26397_6_gram6_run0 0 0 4 7 (-136507749586644) false = box26397_6_gram6_left := by decide +kernel

private def box26397_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram6_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box26397_6_gram6_right : Option (Grid 12) := box26397_6_gram6_rightRows.map Grid.ofRows
private theorem box26397_6_gram6_right_eq : splitChild? row26397Orientation.signs box26397_6_gram6_run0 0 0 4 7 (-136507749586644) true = box26397_6_gram6_right := by decide +kernel

private def box26397_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram6_left.bind (run row26397Orientation.signs 22 0x21b5b184b264b4a8a497ba85b47584758574a793759352939532753275943294a78475849274736476428471))).map Grid.toRows)
private def box26397_6_gram7_run0 : Option (Grid 12) := box26397_6_gram7_run0Rows.map Grid.ofRows
private theorem box26397_6_gram7_run0_eq : (box26397_6_gram6_left.bind (run row26397Orientation.signs 22 0x21b5b184b264b4a8a497ba85b47584758574a793759352939532753275943294a78475849274736476428471)) = box26397_6_gram7_run0 := by decide +kernel

private theorem box26397_6_gram7_run : box26397_6_gram6_left.bind (run row26397Orientation.signs 22 0x21b5b184b264b4a8a497ba85b47584758574a793759352939532753275943294a78475849274736476428471) = box26397_6_gram7_run0 :=
  box26397_6_gram7_run0_eq

def box26397_6_gram7 : Tree 12 := .close 22 0x21b5b184b264b4a8a497ba85b47584758574a793759352939532753275943294a78475849274736476428471
private theorem box26397_6_gram7_checked : box26397_6_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram7_run (by decide +kernel)

private def box26397_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram6_right.bind (run row26397Orientation.signs 27 0xb1657364659365b16340b1656593609265b1904196406340b16571947094758465935293609290429132847163947194967492747642))).map Grid.toRows)
private def box26397_6_gram8_run0 : Option (Grid 12) := box26397_6_gram8_run0Rows.map Grid.ofRows
private theorem box26397_6_gram8_run0_eq : (box26397_6_gram6_right.bind (run row26397Orientation.signs 27 0xb1657364659365b16340b1656593609265b1904196406340b16571947094758465935293609290429132847163947194967492747642)) = box26397_6_gram8_run0 := by decide +kernel

private theorem box26397_6_gram8_run : box26397_6_gram6_right.bind (run row26397Orientation.signs 27 0xb1657364659365b16340b1656593609265b1904196406340b16571947094758465935293609290429132847163947194967492747642) = box26397_6_gram8_run0 :=
  box26397_6_gram8_run0_eq

private def box26397_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram8_run0 0 0 2 4 (-126280590474428) false).map Grid.toRows)
private def box26397_6_gram8_left : Option (Grid 12) := box26397_6_gram8_leftRows.map Grid.ofRows
private theorem box26397_6_gram8_left_eq : splitChild? row26397Orientation.signs box26397_6_gram8_run0 0 0 2 4 (-126280590474428) false = box26397_6_gram8_left := by decide +kernel

private def box26397_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram8_run0 0 0 2 4 (-126280590474428) true).map Grid.toRows)
private def box26397_6_gram8_right : Option (Grid 12) := box26397_6_gram8_rightRows.map Grid.ofRows
private theorem box26397_6_gram8_right_eq : splitChild? row26397Orientation.signs box26397_6_gram8_run0 0 0 2 4 (-126280590474428) true = box26397_6_gram8_right := by decide +kernel

private def box26397_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram8_left.bind (run row26397Orientation.signs 28 0xb294b264b492b962b462b261b951b251954091405410b176b175759421945094927491745293764290427532543271327321924032402140))).map Grid.toRows)
private def box26397_6_gram9_run0 : Option (Grid 12) := box26397_6_gram9_run0Rows.map Grid.ofRows
private theorem box26397_6_gram9_run0_eq : (box26397_6_gram8_left.bind (run row26397Orientation.signs 28 0xb294b264b492b962b462b261b951b251954091405410b176b175759421945094927491745293764290427532543271327321924032402140)) = box26397_6_gram9_run0 := by decide +kernel

private theorem box26397_6_gram9_run : box26397_6_gram8_left.bind (run row26397Orientation.signs 28 0xb294b264b492b962b462b261b951b251954091405410b176b175759421945094927491745293764290427532543271327321924032402140) = box26397_6_gram9_run0 :=
  box26397_6_gram9_run0_eq

def box26397_6_gram9 : Tree 12 := .close 28 0xb294b264b492b962b462b261b951b251954091405410b176b175759421945094927491745293764290427532543271327321924032402140
private theorem box26397_6_gram9_checked : box26397_6_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram9_run (by decide +kernel)

private def box26397_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram8_right.bind (run row26397Orientation.signs 32 0xa39793a673a6a796a396a6b5a793a6936593ba739640634065b77364a793759360429532753265b163406140a697b387759432949674927473646072764270425432))).map Grid.toRows)
private def box26397_6_gram10_run0 : Option (Grid 12) := box26397_6_gram10_run0Rows.map Grid.ofRows
private theorem box26397_6_gram10_run0_eq : (box26397_6_gram8_right.bind (run row26397Orientation.signs 32 0xa39793a673a6a796a396a6b5a793a6936593ba739640634065b77364a793759360429532753265b163406140a697b387759432949674927473646072764270425432)) = box26397_6_gram10_run0 := by decide +kernel

private def box26397_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram10_run0.bind (run row26397Orientation.signs 1 0xa397))).map Grid.toRows)
private def box26397_6_gram10_run32 : Option (Grid 12) := box26397_6_gram10_run32Rows.map Grid.ofRows
private theorem box26397_6_gram10_run32_eq : (box26397_6_gram10_run0.bind (run row26397Orientation.signs 1 0xa397)) = box26397_6_gram10_run32 := by decide +kernel

private theorem box26397_6_gram10_run : box26397_6_gram8_right.bind (run row26397Orientation.signs 33 0xa39793a673a6a796a396a6b5a793a6936593ba739640634065b77364a793759360429532753265b163406140a697b387759432949674927473646072764270425432) = box26397_6_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 1 0xa39793a673a6a796a396a6b5a793a6936593ba739640634065b77364a793759360429532753265b163406140a697b387759432949674927473646072764270425432 box26397_6_gram10_run0_eq (box26397_6_gram10_run32_eq)

def box26397_6_gram10 : Tree 12 := .close 33 0xa39793a673a6a796a396a6b5a793a6936593ba739640634065b77364a793759360429532753265b163406140a697b387759432949674927473646072764270425432
private theorem box26397_6_gram10_checked : box26397_6_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram10_run (by decide +kernel)

def box26397_6_gram8 : Tree 12 := .split 27 0xb1657364659365b16340b1656593609265b1904196406340b16571947094758465935293609290429132847163947194967492747642 2 4 (-126280590474428) box26397_6_gram9 box26397_6_gram10
private theorem box26397_6_gram8_checked : box26397_6_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram8_run box26397_6_gram8_left_eq box26397_6_gram8_right_eq box26397_6_gram9_checked box26397_6_gram10_checked

def box26397_6_gram6 : Tree 12 := .split 10 0x5432529391326340639460949674927471647642 4 7 (-136507749586644) box26397_6_gram7 box26397_6_gram8
private theorem box26397_6_gram6_checked : box26397_6_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram6_run box26397_6_gram6_left_eq box26397_6_gram6_right_eq box26397_6_gram7_checked box26397_6_gram8_checked

def box26397_6_gram4 : Tree 12 := .split 0 0x0 2 4 (-144793934760015) box26397_6_gram5 box26397_6_gram6
private theorem box26397_6_gram4_checked : box26397_6_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram4_run box26397_6_gram4_left_eq box26397_6_gram4_right_eq box26397_6_gram5_checked box26397_6_gram6_checked

def box26397_6_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-159796477886777) box26397_6_gram3 box26397_6_gram4
private theorem box26397_6_gram2_checked : box26397_6_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram2_run box26397_6_gram2_left_eq box26397_6_gram2_right_eq box26397_6_gram3_checked box26397_6_gram4_checked

private theorem box26397_6_gram11_run : box26397_6_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram1_right

private def box26397_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram1_right 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box26397_6_gram11_left : Option (Grid 12) := box26397_6_gram11_leftRows.map Grid.ofRows
private theorem box26397_6_gram11_left_eq : splitChild? row26397Orientation.signs box26397_6_gram1_right 0 0 4 7 (-159796477886777) false = box26397_6_gram11_left := by decide +kernel

private def box26397_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram1_right 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box26397_6_gram11_right : Option (Grid 12) := box26397_6_gram11_rightRows.map Grid.ofRows
private theorem box26397_6_gram11_right_eq : splitChild? row26397Orientation.signs box26397_6_gram1_right 0 0 4 7 (-159796477886777) true = box26397_6_gram11_right := by decide +kernel

private def box26397_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_6_gram12_run0 : Option (Grid 12) := box26397_6_gram12_run0Rows.map Grid.ofRows
private theorem box26397_6_gram12_run0_eq : (box26397_6_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_6_gram12_run0 := by decide +kernel

private theorem box26397_6_gram12_run : box26397_6_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_6_gram12_run0 :=
  box26397_6_gram12_run0_eq

def box26397_6_gram12 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_6_gram12_checked : box26397_6_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram12_run (by decide +kernel)

private theorem box26397_6_gram13_run : box26397_6_gram11_right.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram11_right :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram11_right

private def box26397_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram11_right 0 0 2 4 (-63915677137410) false).map Grid.toRows)
private def box26397_6_gram13_left : Option (Grid 12) := box26397_6_gram13_leftRows.map Grid.ofRows
private theorem box26397_6_gram13_left_eq : splitChild? row26397Orientation.signs box26397_6_gram11_right 0 0 2 4 (-63915677137410) false = box26397_6_gram13_left := by decide +kernel

private def box26397_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram11_right 0 0 2 4 (-63915677137410) true).map Grid.toRows)
private def box26397_6_gram13_right : Option (Grid 12) := box26397_6_gram13_rightRows.map Grid.ofRows
private theorem box26397_6_gram13_right_eq : splitChild? row26397Orientation.signs box26397_6_gram11_right 0 0 2 4 (-63915677137410) true = box26397_6_gram13_right := by decide +kernel

private def box26397_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram13_left.bind (run row26397Orientation.signs 1 0x3240))).map Grid.toRows)
private def box26397_6_gram14_run0 : Option (Grid 12) := box26397_6_gram14_run0Rows.map Grid.ofRows
private theorem box26397_6_gram14_run0_eq : (box26397_6_gram13_left.bind (run row26397Orientation.signs 1 0x3240)) = box26397_6_gram14_run0 := by decide +kernel

private theorem box26397_6_gram14_run : box26397_6_gram13_left.bind (run row26397Orientation.signs 1 0x3240) = box26397_6_gram14_run0 :=
  box26397_6_gram14_run0_eq

private def box26397_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram14_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box26397_6_gram14_left : Option (Grid 12) := box26397_6_gram14_leftRows.map Grid.ofRows
private theorem box26397_6_gram14_left_eq : splitChild? row26397Orientation.signs box26397_6_gram14_run0 0 0 4 7 (-136507749586644) false = box26397_6_gram14_left := by decide +kernel

private def box26397_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram14_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box26397_6_gram14_right : Option (Grid 12) := box26397_6_gram14_rightRows.map Grid.ofRows
private theorem box26397_6_gram14_right_eq : splitChild? row26397Orientation.signs box26397_6_gram14_run0 0 0 4 7 (-136507749586644) true = box26397_6_gram14_right := by decide +kernel

private def box26397_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram14_left.bind (run row26397Orientation.signs 32 0xb1a7a1b5b1a5ba8585a4718454a3a4b854b7a1b7b497a497a1b5b9a5ba85b975b4758475b175b165719471848574a793759395737532736432649164634061406310529360727042759470947584904254a9a4978497a784967492747642))).map Grid.toRows)
private def box26397_6_gram15_run0 : Option (Grid 12) := box26397_6_gram15_run0Rows.map Grid.ofRows
private theorem box26397_6_gram15_run0_eq : (box26397_6_gram14_left.bind (run row26397Orientation.signs 32 0xb1a7a1b5b1a5ba8585a4718454a3a4b854b7a1b7b497a497a1b5b9a5ba85b975b4758475b175b165719471848574a793759395737532736432649164634061406310529360727042759470947584904254a9a4978497a784967492747642)) = box26397_6_gram15_run0 := by decide +kernel

private def box26397_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram15_run0.bind (run row26397Orientation.signs 15 0xb1a7a1b5b1a5ba8585a4718454a3a4b854b7a1b7b497a497a1b5b9a5ba85))).map Grid.toRows)
private def box26397_6_gram15_run32 : Option (Grid 12) := box26397_6_gram15_run32Rows.map Grid.ofRows
private theorem box26397_6_gram15_run32_eq : (box26397_6_gram15_run0.bind (run row26397Orientation.signs 15 0xb1a7a1b5b1a5ba8585a4718454a3a4b854b7a1b7b497a497a1b5b9a5ba85)) = box26397_6_gram15_run32 := by decide +kernel

private theorem box26397_6_gram15_run : box26397_6_gram14_left.bind (run row26397Orientation.signs 47 0xb1a7a1b5b1a5ba8585a4718454a3a4b854b7a1b7b497a497a1b5b9a5ba85b975b4758475b175b165719471848574a793759395737532736432649164634061406310529360727042759470947584904254a9a4978497a784967492747642) = box26397_6_gram15_run32 :=
  run_from_eq row26397Orientation.signs 32 15 0xb1a7a1b5b1a5ba8585a4718454a3a4b854b7a1b7b497a497a1b5b9a5ba85b975b4758475b175b165719471848574a793759395737532736432649164634061406310529360727042759470947584904254a9a4978497a784967492747642 box26397_6_gram15_run0_eq (box26397_6_gram15_run32_eq)

def box26397_6_gram15 : Tree 12 := .close 47 0xb1a7a1b5b1a5ba8585a4718454a3a4b854b7a1b7b497a497a1b5b9a5ba85b975b4758475b175b165719471848574a793759395737532736432649164634061406310529360727042759470947584904254a9a4978497a784967492747642
private theorem box26397_6_gram15_checked : box26397_6_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram15_run (by decide +kernel)

private def box26397_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram14_right.bind (run row26397Orientation.signs 10 0x2160709491647064529360929042967492747642))).map Grid.toRows)
private def box26397_6_gram16_run0 : Option (Grid 12) := box26397_6_gram16_run0Rows.map Grid.ofRows
private theorem box26397_6_gram16_run0_eq : (box26397_6_gram14_right.bind (run row26397Orientation.signs 10 0x2160709491647064529360929042967492747642)) = box26397_6_gram16_run0 := by decide +kernel

private theorem box26397_6_gram16_run : box26397_6_gram14_right.bind (run row26397Orientation.signs 10 0x2160709491647064529360929042967492747642) = box26397_6_gram16_run0 :=
  box26397_6_gram16_run0_eq

private def box26397_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram16_run0 0 0 2 4 (-85841461663126) false).map Grid.toRows)
private def box26397_6_gram16_left : Option (Grid 12) := box26397_6_gram16_leftRows.map Grid.ofRows
private theorem box26397_6_gram16_left_eq : splitChild? row26397Orientation.signs box26397_6_gram16_run0 0 0 2 4 (-85841461663126) false = box26397_6_gram16_left := by decide +kernel

private def box26397_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram16_run0 0 0 2 4 (-85841461663126) true).map Grid.toRows)
private def box26397_6_gram16_right : Option (Grid 12) := box26397_6_gram16_rightRows.map Grid.ofRows
private theorem box26397_6_gram16_right_eq : splitChild? row26397Orientation.signs box26397_6_gram16_run0 0 0 2 4 (-85841461663126) true = box26397_6_gram16_right := by decide +kernel

private def box26397_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram16_left.bind (run row26397Orientation.signs 32 0x21b6b296b19696b5b9a5b97492a36593b283ba73a753a25395327532913265b1b960b46063403240614021402130b387b1652194b9647364326491646593a29352936042b4713260716063407140b165639496749274b0746072764290427042))).map Grid.toRows)
private def box26397_6_gram17_run0 : Option (Grid 12) := box26397_6_gram17_run0Rows.map Grid.ofRows
private theorem box26397_6_gram17_run0_eq : (box26397_6_gram16_left.bind (run row26397Orientation.signs 32 0x21b6b296b19696b5b9a5b97492a36593b283ba73a753a25395327532913265b1b960b46063403240614021402130b387b1652194b9647364326491646593a29352936042b4713260716063407140b165639496749274b0746072764290427042)) = box26397_6_gram17_run0 := by decide +kernel

private def box26397_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram17_run0.bind (run row26397Orientation.signs 16 0x21b6b296b19696b5b9a5b97492a36593b283ba73a753a25395327532913265b1))).map Grid.toRows)
private def box26397_6_gram17_run32 : Option (Grid 12) := box26397_6_gram17_run32Rows.map Grid.ofRows
private theorem box26397_6_gram17_run32_eq : (box26397_6_gram17_run0.bind (run row26397Orientation.signs 16 0x21b6b296b19696b5b9a5b97492a36593b283ba73a753a25395327532913265b1)) = box26397_6_gram17_run32 := by decide +kernel

private theorem box26397_6_gram17_run : box26397_6_gram16_left.bind (run row26397Orientation.signs 48 0x21b6b296b19696b5b9a5b97492a36593b283ba73a753a25395327532913265b1b960b46063403240614021402130b387b1652194b9647364326491646593a29352936042b4713260716063407140b165639496749274b0746072764290427042) = box26397_6_gram17_run32 :=
  run_from_eq row26397Orientation.signs 32 16 0x21b6b296b19696b5b9a5b97492a36593b283ba73a753a25395327532913265b1b960b46063403240614021402130b387b1652194b9647364326491646593a29352936042b4713260716063407140b165639496749274b0746072764290427042 box26397_6_gram17_run0_eq (box26397_6_gram17_run32_eq)

def box26397_6_gram17 : Tree 12 := .close 48 0x21b6b296b19696b5b9a5b97492a36593b283ba73a753a25395327532913265b1b960b46063403240614021402130b387b1652194b9647364326491646593a29352936042b4713260716063407140b165639496749274b0746072764290427042
private theorem box26397_6_gram17_checked : box26397_6_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram17_run (by decide +kernel)

private def box26397_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram16_right.bind (run row26397Orientation.signs 14 0x3295927495a352939342953242315321324021402130321021949274))).map Grid.toRows)
private def box26397_6_gram18_run0 : Option (Grid 12) := box26397_6_gram18_run0Rows.map Grid.ofRows
private theorem box26397_6_gram18_run0_eq : (box26397_6_gram16_right.bind (run row26397Orientation.signs 14 0x3295927495a352939342953242315321324021402130321021949274)) = box26397_6_gram18_run0 := by decide +kernel

private theorem box26397_6_gram18_run : box26397_6_gram16_right.bind (run row26397Orientation.signs 14 0x3295927495a352939342953242315321324021402130321021949274) = box26397_6_gram18_run0 :=
  box26397_6_gram18_run0_eq

def box26397_6_gram18 : Tree 12 := .close 14 0x3295927495a352939342953242315321324021402130321021949274
private theorem box26397_6_gram18_checked : box26397_6_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram18_run (by decide +kernel)

def box26397_6_gram16 : Tree 12 := .split 10 0x2160709491647064529360929042967492747642 2 4 (-85841461663126) box26397_6_gram17 box26397_6_gram18
private theorem box26397_6_gram16_checked : box26397_6_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram16_run box26397_6_gram16_left_eq box26397_6_gram16_right_eq box26397_6_gram17_checked box26397_6_gram18_checked

def box26397_6_gram14 : Tree 12 := .split 1 0x3240 4 7 (-136507749586644) box26397_6_gram15 box26397_6_gram16
private theorem box26397_6_gram14_checked : box26397_6_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram14_run box26397_6_gram14_left_eq box26397_6_gram14_right_eq box26397_6_gram15_checked box26397_6_gram16_checked

private def box26397_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram13_right.bind (run row26397Orientation.signs 9 0x321090622160964091409042927470627642))).map Grid.toRows)
private def box26397_6_gram19_run0 : Option (Grid 12) := box26397_6_gram19_run0Rows.map Grid.ofRows
private theorem box26397_6_gram19_run0_eq : (box26397_6_gram13_right.bind (run row26397Orientation.signs 9 0x321090622160964091409042927470627642)) = box26397_6_gram19_run0 := by decide +kernel

private theorem box26397_6_gram19_run : box26397_6_gram13_right.bind (run row26397Orientation.signs 9 0x321090622160964091409042927470627642) = box26397_6_gram19_run0 :=
  box26397_6_gram19_run0_eq

private def box26397_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram19_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box26397_6_gram19_left : Option (Grid 12) := box26397_6_gram19_leftRows.map Grid.ofRows
private theorem box26397_6_gram19_left_eq : splitChild? row26397Orientation.signs box26397_6_gram19_run0 0 0 4 7 (-136507749586644) false = box26397_6_gram19_left := by decide +kernel

private def box26397_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram19_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box26397_6_gram19_right : Option (Grid 12) := box26397_6_gram19_rightRows.map Grid.ofRows
private theorem box26397_6_gram19_right_eq : splitChild? row26397Orientation.signs box26397_6_gram19_run0 0 0 4 7 (-136507749586644) true = box26397_6_gram19_right := by decide +kernel

private def box26397_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram19_left.bind (run row26397Orientation.signs 13 0x4072706276427042742070946094967490747043907270627642))).map Grid.toRows)
private def box26397_6_gram20_run0 : Option (Grid 12) := box26397_6_gram20_run0Rows.map Grid.ofRows
private theorem box26397_6_gram20_run0_eq : (box26397_6_gram19_left.bind (run row26397Orientation.signs 13 0x4072706276427042742070946094967490747043907270627642)) = box26397_6_gram20_run0 := by decide +kernel

private theorem box26397_6_gram20_run : box26397_6_gram19_left.bind (run row26397Orientation.signs 13 0x4072706276427042742070946094967490747043907270627642) = box26397_6_gram20_run0 :=
  box26397_6_gram20_run0_eq

def box26397_6_gram20 : Tree 12 := .close 13 0x4072706276427042742070946094967490747043907270627642
private theorem box26397_6_gram20_checked : box26397_6_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram20_run (by decide +kernel)

private def box26397_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram19_right.bind (run row26397Orientation.signs 11 0x74204210219470949062913232902160609496749274))).map Grid.toRows)
private def box26397_6_gram21_run0 : Option (Grid 12) := box26397_6_gram21_run0Rows.map Grid.ofRows
private theorem box26397_6_gram21_run0_eq : (box26397_6_gram19_right.bind (run row26397Orientation.signs 11 0x74204210219470949062913232902160609496749274)) = box26397_6_gram21_run0 := by decide +kernel

private theorem box26397_6_gram21_run : box26397_6_gram19_right.bind (run row26397Orientation.signs 11 0x74204210219470949062913232902160609496749274) = box26397_6_gram21_run0 :=
  box26397_6_gram21_run0_eq

def box26397_6_gram21 : Tree 12 := .close 11 0x74204210219470949062913232902160609496749274
private theorem box26397_6_gram21_checked : box26397_6_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram21_run (by decide +kernel)

def box26397_6_gram19 : Tree 12 := .split 9 0x321090622160964091409042927470627642 4 7 (-136507749586644) box26397_6_gram20 box26397_6_gram21
private theorem box26397_6_gram19_checked : box26397_6_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram19_run box26397_6_gram19_left_eq box26397_6_gram19_right_eq box26397_6_gram20_checked box26397_6_gram21_checked

def box26397_6_gram13 : Tree 12 := .split 0 0x0 2 4 (-63915677137410) box26397_6_gram14 box26397_6_gram19
private theorem box26397_6_gram13_checked : box26397_6_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram13_run box26397_6_gram13_left_eq box26397_6_gram13_right_eq box26397_6_gram14_checked box26397_6_gram19_checked

def box26397_6_gram11 : Tree 12 := .split 0 0x0 4 7 (-159796477886777) box26397_6_gram12 box26397_6_gram13
private theorem box26397_6_gram11_checked : box26397_6_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram11_run box26397_6_gram11_left_eq box26397_6_gram11_right_eq box26397_6_gram12_checked box26397_6_gram13_checked

def box26397_6_gram1 : Tree 12 := .split 1 0xa784 2 4 (-107767246188841) box26397_6_gram2 box26397_6_gram11
private theorem box26397_6_gram1_checked : box26397_6_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram1_run box26397_6_gram1_left_eq box26397_6_gram1_right_eq box26397_6_gram2_checked box26397_6_gram11_checked

private theorem box26397_6_gram22_run : box26397_6_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram0_right

private def box26397_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram0_right 0 0 2 4 (-107767246188841) false).map Grid.toRows)
private def box26397_6_gram22_left : Option (Grid 12) := box26397_6_gram22_leftRows.map Grid.ofRows
private theorem box26397_6_gram22_left_eq : splitChild? row26397Orientation.signs box26397_6_gram0_right 0 0 2 4 (-107767246188841) false = box26397_6_gram22_left := by decide +kernel

private def box26397_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram0_right 0 0 2 4 (-107767246188841) true).map Grid.toRows)
private def box26397_6_gram22_right : Option (Grid 12) := box26397_6_gram22_rightRows.map Grid.ofRows
private theorem box26397_6_gram22_right_eq : splitChild? row26397Orientation.signs box26397_6_gram0_right 0 0 2 4 (-107767246188841) true = box26397_6_gram22_right := by decide +kernel

private def box26397_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram22_left.bind (run row26397Orientation.signs 1 0x2140))).map Grid.toRows)
private def box26397_6_gram23_run0 : Option (Grid 12) := box26397_6_gram23_run0Rows.map Grid.ofRows
private theorem box26397_6_gram23_run0_eq : (box26397_6_gram22_left.bind (run row26397Orientation.signs 1 0x2140)) = box26397_6_gram23_run0 := by decide +kernel

private theorem box26397_6_gram23_run : box26397_6_gram22_left.bind (run row26397Orientation.signs 1 0x2140) = box26397_6_gram23_run0 :=
  box26397_6_gram23_run0_eq

private def box26397_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram23_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box26397_6_gram23_left : Option (Grid 12) := box26397_6_gram23_leftRows.map Grid.ofRows
private theorem box26397_6_gram23_left_eq : splitChild? row26397Orientation.signs box26397_6_gram23_run0 0 0 4 7 (-66641564686245) false = box26397_6_gram23_left := by decide +kernel

private def box26397_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram23_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box26397_6_gram23_right : Option (Grid 12) := box26397_6_gram23_rightRows.map Grid.ofRows
private theorem box26397_6_gram23_right_eq : splitChild? row26397Orientation.signs box26397_6_gram23_run0 0 0 4 7 (-66641564686245) true = box26397_6_gram23_right := by decide +kernel

private theorem box26397_6_gram24_run : box26397_6_gram23_left.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram23_left :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram23_left

private def box26397_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram23_left 0 0 2 4 (-144793934760015) false).map Grid.toRows)
private def box26397_6_gram24_left : Option (Grid 12) := box26397_6_gram24_leftRows.map Grid.ofRows
private theorem box26397_6_gram24_left_eq : splitChild? row26397Orientation.signs box26397_6_gram23_left 0 0 2 4 (-144793934760015) false = box26397_6_gram24_left := by decide +kernel

private def box26397_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram23_left 0 0 2 4 (-144793934760015) true).map Grid.toRows)
private def box26397_6_gram24_right : Option (Grid 12) := box26397_6_gram24_rightRows.map Grid.ofRows
private theorem box26397_6_gram24_right_eq : splitChild? row26397Orientation.signs box26397_6_gram23_left 0 0 2 4 (-144793934760015) true = box26397_6_gram24_right := by decide +kernel

private def box26397_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram24_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_6_gram25_run0 : Option (Grid 12) := box26397_6_gram25_run0Rows.map Grid.ofRows
private theorem box26397_6_gram25_run0_eq : (box26397_6_gram24_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_6_gram25_run0 := by decide +kernel

private theorem box26397_6_gram25_run : box26397_6_gram24_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_6_gram25_run0 :=
  box26397_6_gram25_run0_eq

def box26397_6_gram25 : Tree 12 := .close 1 0x4120
private theorem box26397_6_gram25_checked : box26397_6_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram25_run (by decide +kernel)

private theorem box26397_6_gram26_run : box26397_6_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram24_right

private def box26397_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram24_right 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box26397_6_gram26_left : Option (Grid 12) := box26397_6_gram26_leftRows.map Grid.ofRows
private theorem box26397_6_gram26_left_eq : splitChild? row26397Orientation.signs box26397_6_gram24_right 0 0 4 7 (-89930292986378) false = box26397_6_gram26_left := by decide +kernel

private def box26397_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram24_right 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box26397_6_gram26_right : Option (Grid 12) := box26397_6_gram26_rightRows.map Grid.ofRows
private theorem box26397_6_gram26_right_eq : splitChild? row26397Orientation.signs box26397_6_gram24_right 0 0 4 7 (-89930292986378) true = box26397_6_gram26_right := by decide +kernel

private def box26397_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram26_left.bind (run row26397Orientation.signs 6 0x91646340a297967492747642))).map Grid.toRows)
private def box26397_6_gram27_run0 : Option (Grid 12) := box26397_6_gram27_run0Rows.map Grid.ofRows
private theorem box26397_6_gram27_run0_eq : (box26397_6_gram26_left.bind (run row26397Orientation.signs 6 0x91646340a297967492747642)) = box26397_6_gram27_run0 := by decide +kernel

private theorem box26397_6_gram27_run : box26397_6_gram26_left.bind (run row26397Orientation.signs 6 0x91646340a297967492747642) = box26397_6_gram27_run0 :=
  box26397_6_gram27_run0_eq

private def box26397_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram27_run0 0 0 2 4 (-126280590474428) false).map Grid.toRows)
private def box26397_6_gram27_left : Option (Grid 12) := box26397_6_gram27_leftRows.map Grid.ofRows
private theorem box26397_6_gram27_left_eq : splitChild? row26397Orientation.signs box26397_6_gram27_run0 0 0 2 4 (-126280590474428) false = box26397_6_gram27_left := by decide +kernel

private def box26397_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram27_run0 0 0 2 4 (-126280590474428) true).map Grid.toRows)
private def box26397_6_gram27_right : Option (Grid 12) := box26397_6_gram27_rightRows.map Grid.ofRows
private theorem box26397_6_gram27_right_eq : splitChild? row26397Orientation.signs box26397_6_gram27_run0 0 0 2 4 (-126280590474428) true = box26397_6_gram27_right := by decide +kernel

private def box26397_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram27_left.bind (run row26397Orientation.signs 15 0x61b5b1766593713273216340639471946094967473647164764232402140))).map Grid.toRows)
private def box26397_6_gram28_run0 : Option (Grid 12) := box26397_6_gram28_run0Rows.map Grid.ofRows
private theorem box26397_6_gram28_run0_eq : (box26397_6_gram27_left.bind (run row26397Orientation.signs 15 0x61b5b1766593713273216340639471946094967473647164764232402140)) = box26397_6_gram28_run0 := by decide +kernel

private theorem box26397_6_gram28_run : box26397_6_gram27_left.bind (run row26397Orientation.signs 15 0x61b5b1766593713273216340639471946094967473647164764232402140) = box26397_6_gram28_run0 :=
  box26397_6_gram28_run0_eq

def box26397_6_gram28 : Tree 12 := .close 15 0x61b5b1766593713273216340639471946094967473647164764232402140
private theorem box26397_6_gram28_checked : box26397_6_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram28_run (by decide +kernel)

private def box26397_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram27_right.bind (run row26397Orientation.signs 32 0xb497b796b9a5ba74b974b964a7329532a490964032403210b47690747364a253a04270426042a432b47160216340214071203210b165719421947094a2935293904291323210639421946094967492747642))).map Grid.toRows)
private def box26397_6_gram29_run0 : Option (Grid 12) := box26397_6_gram29_run0Rows.map Grid.ofRows
private theorem box26397_6_gram29_run0_eq : (box26397_6_gram27_right.bind (run row26397Orientation.signs 32 0xb497b796b9a5ba74b974b964a7329532a490964032403210b47690747364a253a04270426042a432b47160216340214071203210b165719421947094a2935293904291323210639421946094967492747642)) = box26397_6_gram29_run0 := by decide +kernel

private def box26397_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram29_run0.bind (run row26397Orientation.signs 9 0xb497b796b9a5ba74b974b964a7329532a490))).map Grid.toRows)
private def box26397_6_gram29_run32 : Option (Grid 12) := box26397_6_gram29_run32Rows.map Grid.ofRows
private theorem box26397_6_gram29_run32_eq : (box26397_6_gram29_run0.bind (run row26397Orientation.signs 9 0xb497b796b9a5ba74b974b964a7329532a490)) = box26397_6_gram29_run32 := by decide +kernel

private theorem box26397_6_gram29_run : box26397_6_gram27_right.bind (run row26397Orientation.signs 41 0xb497b796b9a5ba74b974b964a7329532a490964032403210b47690747364a253a04270426042a432b47160216340214071203210b165719421947094a2935293904291323210639421946094967492747642) = box26397_6_gram29_run32 :=
  run_from_eq row26397Orientation.signs 32 9 0xb497b796b9a5ba74b974b964a7329532a490964032403210b47690747364a253a04270426042a432b47160216340214071203210b165719421947094a2935293904291323210639421946094967492747642 box26397_6_gram29_run0_eq (box26397_6_gram29_run32_eq)

def box26397_6_gram29 : Tree 12 := .close 41 0xb497b796b9a5ba74b974b964a7329532a490964032403210b47690747364a253a04270426042a432b47160216340214071203210b165719421947094a2935293904291323210639421946094967492747642
private theorem box26397_6_gram29_checked : box26397_6_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram29_run (by decide +kernel)

def box26397_6_gram27 : Tree 12 := .split 6 0x91646340a297967492747642 2 4 (-126280590474428) box26397_6_gram28 box26397_6_gram29
private theorem box26397_6_gram27_checked : box26397_6_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram27_run box26397_6_gram27_left_eq box26397_6_gram27_right_eq box26397_6_gram28_checked box26397_6_gram29_checked

private def box26397_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram26_right.bind (run row26397Orientation.signs 3 0x906496747642))).map Grid.toRows)
private def box26397_6_gram30_run0 : Option (Grid 12) := box26397_6_gram30_run0Rows.map Grid.ofRows
private theorem box26397_6_gram30_run0_eq : (box26397_6_gram26_right.bind (run row26397Orientation.signs 3 0x906496747642)) = box26397_6_gram30_run0 := by decide +kernel

private theorem box26397_6_gram30_run : box26397_6_gram26_right.bind (run row26397Orientation.signs 3 0x906496747642) = box26397_6_gram30_run0 :=
  box26397_6_gram30_run0_eq

private def box26397_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram30_run0 0 0 2 4 (-126280590474428) false).map Grid.toRows)
private def box26397_6_gram30_left : Option (Grid 12) := box26397_6_gram30_leftRows.map Grid.ofRows
private theorem box26397_6_gram30_left_eq : splitChild? row26397Orientation.signs box26397_6_gram30_run0 0 0 2 4 (-126280590474428) false = box26397_6_gram30_left := by decide +kernel

private def box26397_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram30_run0 0 0 2 4 (-126280590474428) true).map Grid.toRows)
private def box26397_6_gram30_right : Option (Grid 12) := box26397_6_gram30_rightRows.map Grid.ofRows
private theorem box26397_6_gram30_right_eq : splitChild? row26397Orientation.signs box26397_6_gram30_run0 0 0 2 4 (-126280590474428) true = box26397_6_gram30_right := by decide +kernel

private def box26397_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram30_left.bind (run row26397Orientation.signs 18 0x61b5b17661b5b17665937132713071947364913263406394609496747642704232402140))).map Grid.toRows)
private def box26397_6_gram31_run0 : Option (Grid 12) := box26397_6_gram31_run0Rows.map Grid.ofRows
private theorem box26397_6_gram31_run0_eq : (box26397_6_gram30_left.bind (run row26397Orientation.signs 18 0x61b5b17661b5b17665937132713071947364913263406394609496747642704232402140)) = box26397_6_gram31_run0 := by decide +kernel

private theorem box26397_6_gram31_run : box26397_6_gram30_left.bind (run row26397Orientation.signs 18 0x61b5b17661b5b17665937132713071947364913263406394609496747642704232402140) = box26397_6_gram31_run0 :=
  box26397_6_gram31_run0_eq

def box26397_6_gram31 : Tree 12 := .close 18 0x61b5b17661b5b17665937132713071947364913263406394609496747642704232402140
private theorem box26397_6_gram31_checked : box26397_6_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram31_run (by decide +kernel)

private def box26397_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram30_right.bind (run row26397Orientation.signs 18 0xb964b476b4717130b1657194709473649164659390726340709663946094967492747642))).map Grid.toRows)
private def box26397_6_gram32_run0 : Option (Grid 12) := box26397_6_gram32_run0Rows.map Grid.ofRows
private theorem box26397_6_gram32_run0_eq : (box26397_6_gram30_right.bind (run row26397Orientation.signs 18 0xb964b476b4717130b1657194709473649164659390726340709663946094967492747642)) = box26397_6_gram32_run0 := by decide +kernel

private theorem box26397_6_gram32_run : box26397_6_gram30_right.bind (run row26397Orientation.signs 18 0xb964b476b4717130b1657194709473649164659390726340709663946094967492747642) = box26397_6_gram32_run0 :=
  box26397_6_gram32_run0_eq

private def box26397_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram32_run0 0 0 4 7 (-78285928836312) false).map Grid.toRows)
private def box26397_6_gram32_left : Option (Grid 12) := box26397_6_gram32_leftRows.map Grid.ofRows
private theorem box26397_6_gram32_left_eq : splitChild? row26397Orientation.signs box26397_6_gram32_run0 0 0 4 7 (-78285928836312) false = box26397_6_gram32_left := by decide +kernel

private def box26397_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram32_run0 0 0 4 7 (-78285928836312) true).map Grid.toRows)
private def box26397_6_gram32_right : Option (Grid 12) := box26397_6_gram32_rightRows.map Grid.ofRows
private theorem box26397_6_gram32_right_eq : splitChild? row26397Orientation.signs box26397_6_gram32_run0 0 0 4 7 (-78285928836312) true = box26397_6_gram32_right := by decide +kernel

private def box26397_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram32_left.bind (run row26397Orientation.signs 16 0x61b5b194b95195419140b1769074659390729042713070949674927473647642))).map Grid.toRows)
private def box26397_6_gram33_run0 : Option (Grid 12) := box26397_6_gram33_run0Rows.map Grid.ofRows
private theorem box26397_6_gram33_run0_eq : (box26397_6_gram32_left.bind (run row26397Orientation.signs 16 0x61b5b194b95195419140b1769074659390729042713070949674927473647642)) = box26397_6_gram33_run0 := by decide +kernel

private theorem box26397_6_gram33_run : box26397_6_gram32_left.bind (run row26397Orientation.signs 16 0x61b5b194b95195419140b1769074659390729042713070949674927473647642) = box26397_6_gram33_run0 :=
  box26397_6_gram33_run0_eq

def box26397_6_gram33 : Tree 12 := .close 16 0x61b5b194b95195419140b1769074659390729042713070949674927473647642
private theorem box26397_6_gram33_checked : box26397_6_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram33_run (by decide +kernel)

private def box26397_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram32_right.bind (run row26397Orientation.signs 16 0x61b5b194b9519541b14091409130b176b0749074b04390727130927473647642))).map Grid.toRows)
private def box26397_6_gram34_run0 : Option (Grid 12) := box26397_6_gram34_run0Rows.map Grid.ofRows
private theorem box26397_6_gram34_run0_eq : (box26397_6_gram32_right.bind (run row26397Orientation.signs 16 0x61b5b194b9519541b14091409130b176b0749074b04390727130927473647642)) = box26397_6_gram34_run0 := by decide +kernel

private theorem box26397_6_gram34_run : box26397_6_gram32_right.bind (run row26397Orientation.signs 16 0x61b5b194b9519541b14091409130b176b0749074b04390727130927473647642) = box26397_6_gram34_run0 :=
  box26397_6_gram34_run0_eq

def box26397_6_gram34 : Tree 12 := .close 16 0x61b5b194b9519541b14091409130b176b0749074b04390727130927473647642
private theorem box26397_6_gram34_checked : box26397_6_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram34_run (by decide +kernel)

def box26397_6_gram32 : Tree 12 := .split 18 0xb964b476b4717130b1657194709473649164659390726340709663946094967492747642 4 7 (-78285928836312) box26397_6_gram33 box26397_6_gram34
private theorem box26397_6_gram32_checked : box26397_6_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram32_run box26397_6_gram32_left_eq box26397_6_gram32_right_eq box26397_6_gram33_checked box26397_6_gram34_checked

def box26397_6_gram30 : Tree 12 := .split 3 0x906496747642 2 4 (-126280590474428) box26397_6_gram31 box26397_6_gram32
private theorem box26397_6_gram30_checked : box26397_6_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram30_run box26397_6_gram30_left_eq box26397_6_gram30_right_eq box26397_6_gram31_checked box26397_6_gram32_checked

def box26397_6_gram26 : Tree 12 := .split 0 0x0 4 7 (-89930292986378) box26397_6_gram27 box26397_6_gram30
private theorem box26397_6_gram26_checked : box26397_6_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram26_run box26397_6_gram26_left_eq box26397_6_gram26_right_eq box26397_6_gram27_checked box26397_6_gram30_checked

def box26397_6_gram24 : Tree 12 := .split 0 0x0 2 4 (-144793934760015) box26397_6_gram25 box26397_6_gram26
private theorem box26397_6_gram24_checked : box26397_6_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram24_run box26397_6_gram24_left_eq box26397_6_gram24_right_eq box26397_6_gram25_checked box26397_6_gram26_checked

private theorem box26397_6_gram35_run : box26397_6_gram23_right.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram23_right :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram23_right

private def box26397_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram23_right 0 0 2 4 (-144793934760015) false).map Grid.toRows)
private def box26397_6_gram35_left : Option (Grid 12) := box26397_6_gram35_leftRows.map Grid.ofRows
private theorem box26397_6_gram35_left_eq : splitChild? row26397Orientation.signs box26397_6_gram23_right 0 0 2 4 (-144793934760015) false = box26397_6_gram35_left := by decide +kernel

private def box26397_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram23_right 0 0 2 4 (-144793934760015) true).map Grid.toRows)
private def box26397_6_gram35_right : Option (Grid 12) := box26397_6_gram35_rightRows.map Grid.ofRows
private theorem box26397_6_gram35_right_eq : splitChild? row26397Orientation.signs box26397_6_gram23_right 0 0 2 4 (-144793934760015) true = box26397_6_gram35_right := by decide +kernel

private def box26397_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram35_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_6_gram36_run0 : Option (Grid 12) := box26397_6_gram36_run0Rows.map Grid.ofRows
private theorem box26397_6_gram36_run0_eq : (box26397_6_gram35_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_6_gram36_run0 := by decide +kernel

private theorem box26397_6_gram36_run : box26397_6_gram35_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_6_gram36_run0 :=
  box26397_6_gram36_run0_eq

def box26397_6_gram36 : Tree 12 := .close 1 0x4120
private theorem box26397_6_gram36_checked : box26397_6_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram36_run (by decide +kernel)

private theorem box26397_6_gram37_run : box26397_6_gram35_right.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram35_right :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram35_right

private def box26397_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram35_right 0 0 4 7 (-43352836386112) false).map Grid.toRows)
private def box26397_6_gram37_left : Option (Grid 12) := box26397_6_gram37_leftRows.map Grid.ofRows
private theorem box26397_6_gram37_left_eq : splitChild? row26397Orientation.signs box26397_6_gram35_right 0 0 4 7 (-43352836386112) false = box26397_6_gram37_left := by decide +kernel

private def box26397_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram35_right 0 0 4 7 (-43352836386112) true).map Grid.toRows)
private def box26397_6_gram37_right : Option (Grid 12) := box26397_6_gram37_rightRows.map Grid.ofRows
private theorem box26397_6_gram37_right_eq : splitChild? row26397Orientation.signs box26397_6_gram35_right 0 0 4 7 (-43352836386112) true = box26397_6_gram37_right := by decide +kernel

private theorem box26397_6_gram38_run : box26397_6_gram37_left.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram37_left :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram37_left

private def box26397_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram37_left 0 0 2 4 (-126280590474428) false).map Grid.toRows)
private def box26397_6_gram38_left : Option (Grid 12) := box26397_6_gram38_leftRows.map Grid.ofRows
private theorem box26397_6_gram38_left_eq : splitChild? row26397Orientation.signs box26397_6_gram37_left 0 0 2 4 (-126280590474428) false = box26397_6_gram38_left := by decide +kernel

private def box26397_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram37_left 0 0 2 4 (-126280590474428) true).map Grid.toRows)
private def box26397_6_gram38_right : Option (Grid 12) := box26397_6_gram38_rightRows.map Grid.ofRows
private theorem box26397_6_gram38_right_eq : splitChild? row26397Orientation.signs box26397_6_gram37_left 0 0 2 4 (-126280590474428) true = box26397_6_gram38_right := by decide +kernel

private def box26397_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram38_left.bind (run row26397Orientation.signs 32 0xb9a3ba93ba53b953b3529532b2615261ba51b951a1b561b5916452a36593ba32a13265b1b2616341a29761b5b165a7b3659365b1b340b14063b4b974b274b074b9647364a2935293b0436340b476b16563949674927460747642604232402140))).map Grid.toRows)
private def box26397_6_gram39_run0 : Option (Grid 12) := box26397_6_gram39_run0Rows.map Grid.ofRows
private theorem box26397_6_gram39_run0_eq : (box26397_6_gram38_left.bind (run row26397Orientation.signs 32 0xb9a3ba93ba53b953b3529532b2615261ba51b951a1b561b5916452a36593ba32a13265b1b2616341a29761b5b165a7b3659365b1b340b14063b4b974b274b074b9647364a2935293b0436340b476b16563949674927460747642604232402140)) = box26397_6_gram39_run0 := by decide +kernel

private def box26397_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram39_run0.bind (run row26397Orientation.signs 16 0xb9a3ba93ba53b953b3529532b2615261ba51b951a1b561b5916452a36593ba32))).map Grid.toRows)
private def box26397_6_gram39_run32 : Option (Grid 12) := box26397_6_gram39_run32Rows.map Grid.ofRows
private theorem box26397_6_gram39_run32_eq : (box26397_6_gram39_run0.bind (run row26397Orientation.signs 16 0xb9a3ba93ba53b953b3529532b2615261ba51b951a1b561b5916452a36593ba32)) = box26397_6_gram39_run32 := by decide +kernel

private theorem box26397_6_gram39_run : box26397_6_gram38_left.bind (run row26397Orientation.signs 48 0xb9a3ba93ba53b953b3529532b2615261ba51b951a1b561b5916452a36593ba32a13265b1b2616341a29761b5b165a7b3659365b1b340b14063b4b974b274b074b9647364a2935293b0436340b476b16563949674927460747642604232402140) = box26397_6_gram39_run32 :=
  run_from_eq row26397Orientation.signs 32 16 0xb9a3ba93ba53b953b3529532b2615261ba51b951a1b561b5916452a36593ba32a13265b1b2616341a29761b5b165a7b3659365b1b340b14063b4b974b274b074b9647364a2935293b0436340b476b16563949674927460747642604232402140 box26397_6_gram39_run0_eq (box26397_6_gram39_run32_eq)

def box26397_6_gram39 : Tree 12 := .close 48 0xb9a3ba93ba53b953b3529532b2615261ba51b951a1b561b5916452a36593ba32a13265b1b2616341a29761b5b165a7b3659365b1b340b14063b4b974b274b074b9647364a2935293b0436340b476b16563949674927460747642604232402140
private theorem box26397_6_gram39_checked : box26397_6_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram39_run (by decide +kernel)

private def box26397_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram38_right.bind (run row26397Orientation.signs 8 0xb143b340b074b964b043b47696747642))).map Grid.toRows)
private def box26397_6_gram40_run0 : Option (Grid 12) := box26397_6_gram40_run0Rows.map Grid.ofRows
private theorem box26397_6_gram40_run0_eq : (box26397_6_gram38_right.bind (run row26397Orientation.signs 8 0xb143b340b074b964b043b47696747642)) = box26397_6_gram40_run0 := by decide +kernel

private theorem box26397_6_gram40_run : box26397_6_gram38_right.bind (run row26397Orientation.signs 8 0xb143b340b074b964b043b47696747642) = box26397_6_gram40_run0 :=
  box26397_6_gram40_run0_eq

private def box26397_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram40_run0 0 0 4 7 (-54997200536179) false).map Grid.toRows)
private def box26397_6_gram40_left : Option (Grid 12) := box26397_6_gram40_leftRows.map Grid.ofRows
private theorem box26397_6_gram40_left_eq : splitChild? row26397Orientation.signs box26397_6_gram40_run0 0 0 4 7 (-54997200536179) false = box26397_6_gram40_left := by decide +kernel

private def box26397_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram40_run0 0 0 4 7 (-54997200536179) true).map Grid.toRows)
private def box26397_6_gram40_right : Option (Grid 12) := box26397_6_gram40_rightRows.map Grid.ofRows
private theorem box26397_6_gram40_right_eq : splitChild? row26397Orientation.signs box26397_6_gram40_run0 0 0 4 7 (-54997200536179) true = box26397_6_gram40_right := by decide +kernel

private def box26397_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram40_left.bind (run row26397Orientation.signs 10 0x61b565936340b140b47663946094967460747642))).map Grid.toRows)
private def box26397_6_gram41_run0 : Option (Grid 12) := box26397_6_gram41_run0Rows.map Grid.ofRows
private theorem box26397_6_gram41_run0_eq : (box26397_6_gram40_left.bind (run row26397Orientation.signs 10 0x61b565936340b140b47663946094967460747642)) = box26397_6_gram41_run0 := by decide +kernel

private theorem box26397_6_gram41_run : box26397_6_gram40_left.bind (run row26397Orientation.signs 10 0x61b565936340b140b47663946094967460747642) = box26397_6_gram41_run0 :=
  box26397_6_gram41_run0_eq

def box26397_6_gram41 : Tree 12 := .close 10 0x61b565936340b140b47663946094967460747642
private theorem box26397_6_gram41_checked : box26397_6_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram41_run (by decide +kernel)

private def box26397_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram40_right.bind (run row26397Orientation.signs 10 0xb9a3ba93ba83ba53b340b476b395b974b0747642))).map Grid.toRows)
private def box26397_6_gram42_run0 : Option (Grid 12) := box26397_6_gram42_run0Rows.map Grid.ofRows
private theorem box26397_6_gram42_run0_eq : (box26397_6_gram40_right.bind (run row26397Orientation.signs 10 0xb9a3ba93ba83ba53b340b476b395b974b0747642)) = box26397_6_gram42_run0 := by decide +kernel

private theorem box26397_6_gram42_run : box26397_6_gram40_right.bind (run row26397Orientation.signs 10 0xb9a3ba93ba83ba53b340b476b395b974b0747642) = box26397_6_gram42_run0 :=
  box26397_6_gram42_run0_eq

def box26397_6_gram42 : Tree 12 := .close 10 0xb9a3ba93ba83ba53b340b476b395b974b0747642
private theorem box26397_6_gram42_checked : box26397_6_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram42_run (by decide +kernel)

def box26397_6_gram40 : Tree 12 := .split 8 0xb143b340b074b964b043b47696747642 4 7 (-54997200536179) box26397_6_gram41 box26397_6_gram42
private theorem box26397_6_gram40_checked : box26397_6_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram40_run box26397_6_gram40_left_eq box26397_6_gram40_right_eq box26397_6_gram41_checked box26397_6_gram42_checked

def box26397_6_gram38 : Tree 12 := .split 0 0x0 2 4 (-126280590474428) box26397_6_gram39 box26397_6_gram40
private theorem box26397_6_gram38_checked : box26397_6_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram38_run box26397_6_gram38_left_eq box26397_6_gram38_right_eq box26397_6_gram39_checked box26397_6_gram40_checked

private def box26397_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram37_right.bind (run row26397Orientation.signs 6 0xb974b074b043b47692747642))).map Grid.toRows)
private def box26397_6_gram43_run0 : Option (Grid 12) := box26397_6_gram43_run0Rows.map Grid.ofRows
private theorem box26397_6_gram43_run0_eq : (box26397_6_gram37_right.bind (run row26397Orientation.signs 6 0xb974b074b043b47692747642)) = box26397_6_gram43_run0 := by decide +kernel

private theorem box26397_6_gram43_run : box26397_6_gram37_right.bind (run row26397Orientation.signs 6 0xb974b074b043b47692747642) = box26397_6_gram43_run0 :=
  box26397_6_gram43_run0_eq

private def box26397_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram43_run0 0 0 2 4 (-126280590474428) false).map Grid.toRows)
private def box26397_6_gram43_left : Option (Grid 12) := box26397_6_gram43_leftRows.map Grid.ofRows
private theorem box26397_6_gram43_left_eq : splitChild? row26397Orientation.signs box26397_6_gram43_run0 0 0 2 4 (-126280590474428) false = box26397_6_gram43_left := by decide +kernel

private def box26397_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram43_run0 0 0 2 4 (-126280590474428) true).map Grid.toRows)
private def box26397_6_gram43_right : Option (Grid 12) := box26397_6_gram43_rightRows.map Grid.ofRows
private theorem box26397_6_gram43_right_eq : splitChild? row26397Orientation.signs box26397_6_gram43_run0 0 0 2 4 (-126280590474428) true = box26397_6_gram43_right := by decide +kernel

private def box26397_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram43_left.bind (run row26397Orientation.signs 26 0xb3a993b6b9a5b39593b495b3b9a3ba93ba53b940b34063b4b974b074ba83b04390729642b3406340b47692746074764270426042))).map Grid.toRows)
private def box26397_6_gram44_run0 : Option (Grid 12) := box26397_6_gram44_run0Rows.map Grid.ofRows
private theorem box26397_6_gram44_run0_eq : (box26397_6_gram43_left.bind (run row26397Orientation.signs 26 0xb3a993b6b9a5b39593b495b3b9a3ba93ba53b940b34063b4b974b074ba83b04390729642b3406340b47692746074764270426042)) = box26397_6_gram44_run0 := by decide +kernel

private theorem box26397_6_gram44_run : box26397_6_gram43_left.bind (run row26397Orientation.signs 26 0xb3a993b6b9a5b39593b495b3b9a3ba93ba53b940b34063b4b974b074ba83b04390729642b3406340b47692746074764270426042) = box26397_6_gram44_run0 :=
  box26397_6_gram44_run0_eq

def box26397_6_gram44 : Tree 12 := .close 26 0xb3a993b6b9a5b39593b495b3b9a3ba93ba53b940b34063b4b974b074ba83b04390729642b3406340b47692746074764270426042
private theorem box26397_6_gram44_checked : box26397_6_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram44_run (by decide +kernel)

private def box26397_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram43_right.bind (run row26397Orientation.signs 13 0xb953954154b0b940b34091409130b476b0745093907276427042))).map Grid.toRows)
private def box26397_6_gram45_run0 : Option (Grid 12) := box26397_6_gram45_run0Rows.map Grid.ofRows
private theorem box26397_6_gram45_run0_eq : (box26397_6_gram43_right.bind (run row26397Orientation.signs 13 0xb953954154b0b940b34091409130b476b0745093907276427042)) = box26397_6_gram45_run0 := by decide +kernel

private theorem box26397_6_gram45_run : box26397_6_gram43_right.bind (run row26397Orientation.signs 13 0xb953954154b0b940b34091409130b476b0745093907276427042) = box26397_6_gram45_run0 :=
  box26397_6_gram45_run0_eq

def box26397_6_gram45 : Tree 12 := .close 13 0xb953954154b0b940b34091409130b476b0745093907276427042
private theorem box26397_6_gram45_checked : box26397_6_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram45_run (by decide +kernel)

def box26397_6_gram43 : Tree 12 := .split 6 0xb974b074b043b47692747642 2 4 (-126280590474428) box26397_6_gram44 box26397_6_gram45
private theorem box26397_6_gram43_checked : box26397_6_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram43_run box26397_6_gram43_left_eq box26397_6_gram43_right_eq box26397_6_gram44_checked box26397_6_gram45_checked

def box26397_6_gram37 : Tree 12 := .split 0 0x0 4 7 (-43352836386112) box26397_6_gram38 box26397_6_gram43
private theorem box26397_6_gram37_checked : box26397_6_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram37_run box26397_6_gram37_left_eq box26397_6_gram37_right_eq box26397_6_gram38_checked box26397_6_gram43_checked

def box26397_6_gram35 : Tree 12 := .split 0 0x0 2 4 (-144793934760015) box26397_6_gram36 box26397_6_gram37
private theorem box26397_6_gram35_checked : box26397_6_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram35_run box26397_6_gram35_left_eq box26397_6_gram35_right_eq box26397_6_gram36_checked box26397_6_gram37_checked

def box26397_6_gram23 : Tree 12 := .split 1 0x2140 4 7 (-66641564686245) box26397_6_gram24 box26397_6_gram35
private theorem box26397_6_gram23_checked : box26397_6_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram23_run box26397_6_gram23_left_eq box26397_6_gram23_right_eq box26397_6_gram24_checked box26397_6_gram35_checked

private theorem box26397_6_gram46_run : box26397_6_gram22_right.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram22_right :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram22_right

private def box26397_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram22_right 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box26397_6_gram46_left : Option (Grid 12) := box26397_6_gram46_leftRows.map Grid.ofRows
private theorem box26397_6_gram46_left_eq : splitChild? row26397Orientation.signs box26397_6_gram22_right 0 0 4 7 (-66641564686245) false = box26397_6_gram46_left := by decide +kernel

private def box26397_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram22_right 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box26397_6_gram46_right : Option (Grid 12) := box26397_6_gram46_rightRows.map Grid.ofRows
private theorem box26397_6_gram46_right_eq : splitChild? row26397Orientation.signs box26397_6_gram22_right 0 0 4 7 (-66641564686245) true = box26397_6_gram46_right := by decide +kernel

private theorem box26397_6_gram47_run : box26397_6_gram46_left.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram46_left :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram46_left

private def box26397_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram46_left 0 0 2 4 (-63915677137410) false).map Grid.toRows)
private def box26397_6_gram47_left : Option (Grid 12) := box26397_6_gram47_leftRows.map Grid.ofRows
private theorem box26397_6_gram47_left_eq : splitChild? row26397Orientation.signs box26397_6_gram46_left 0 0 2 4 (-63915677137410) false = box26397_6_gram47_left := by decide +kernel

private def box26397_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram46_left 0 0 2 4 (-63915677137410) true).map Grid.toRows)
private def box26397_6_gram47_right : Option (Grid 12) := box26397_6_gram47_rightRows.map Grid.ofRows
private theorem box26397_6_gram47_right_eq : splitChild? row26397Orientation.signs box26397_6_gram46_left 0 0 2 4 (-63915677137410) true = box26397_6_gram47_right := by decide +kernel

private theorem box26397_6_gram48_run : box26397_6_gram47_left.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram47_left :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram47_left

private def box26397_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram47_left 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box26397_6_gram48_left : Option (Grid 12) := box26397_6_gram48_leftRows.map Grid.ofRows
private theorem box26397_6_gram48_left_eq : splitChild? row26397Orientation.signs box26397_6_gram47_left 0 0 4 7 (-89930292986378) false = box26397_6_gram48_left := by decide +kernel

private def box26397_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram47_left 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box26397_6_gram48_right : Option (Grid 12) := box26397_6_gram48_rightRows.map Grid.ofRows
private theorem box26397_6_gram48_right_eq : splitChild? row26397Orientation.signs box26397_6_gram47_left 0 0 4 7 (-89930292986378) true = box26397_6_gram48_right := by decide +kernel

private def box26397_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram48_left.bind (run row26397Orientation.signs 5 0x21609164967492747642))).map Grid.toRows)
private def box26397_6_gram49_run0 : Option (Grid 12) := box26397_6_gram49_run0Rows.map Grid.ofRows
private theorem box26397_6_gram49_run0_eq : (box26397_6_gram48_left.bind (run row26397Orientation.signs 5 0x21609164967492747642)) = box26397_6_gram49_run0 := by decide +kernel

private theorem box26397_6_gram49_run : box26397_6_gram48_left.bind (run row26397Orientation.signs 5 0x21609164967492747642) = box26397_6_gram49_run0 :=
  box26397_6_gram49_run0_eq

private def box26397_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram49_run0 0 0 2 4 (-85841461663126) false).map Grid.toRows)
private def box26397_6_gram49_left : Option (Grid 12) := box26397_6_gram49_leftRows.map Grid.ofRows
private theorem box26397_6_gram49_left_eq : splitChild? row26397Orientation.signs box26397_6_gram49_run0 0 0 2 4 (-85841461663126) false = box26397_6_gram49_left := by decide +kernel

private def box26397_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram49_run0 0 0 2 4 (-85841461663126) true).map Grid.toRows)
private def box26397_6_gram49_right : Option (Grid 12) := box26397_6_gram49_rightRows.map Grid.ofRows
private theorem box26397_6_gram49_right_eq : splitChild? row26397Orientation.signs box26397_6_gram49_run0 0 0 2 4 (-85841461663126) true = box26397_6_gram49_right := by decide +kernel

private def box26397_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram49_left.bind (run row26397Orientation.signs 32 0xb9a595a3b962ba4293429532a432b261b251423153219640614021303210b476b175759492a3a2935293a25360429532753254917581b471734032409140714021402130712032102194927490749164a29352936072904270427420321021947094967492747064609276429042))).map Grid.toRows)
private def box26397_6_gram50_run0 : Option (Grid 12) := box26397_6_gram50_run0Rows.map Grid.ofRows
private theorem box26397_6_gram50_run0_eq : (box26397_6_gram49_left.bind (run row26397Orientation.signs 32 0xb9a595a3b962ba4293429532a432b261b251423153219640614021303210b476b175759492a3a2935293a25360429532753254917581b471734032409140714021402130712032102194927490749164a29352936072904270427420321021947094967492747064609276429042)) = box26397_6_gram50_run0 := by decide +kernel

private def box26397_6_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram50_run0.bind (run row26397Orientation.signs 23 0xb9a595a3b962ba4293429532a432b261b251423153219640614021303210b476b175759492a3a2935293a2536042))).map Grid.toRows)
private def box26397_6_gram50_run32 : Option (Grid 12) := box26397_6_gram50_run32Rows.map Grid.ofRows
private theorem box26397_6_gram50_run32_eq : (box26397_6_gram50_run0.bind (run row26397Orientation.signs 23 0xb9a595a3b962ba4293429532a432b261b251423153219640614021303210b476b175759492a3a2935293a2536042)) = box26397_6_gram50_run32 := by decide +kernel

private theorem box26397_6_gram50_run : box26397_6_gram49_left.bind (run row26397Orientation.signs 55 0xb9a595a3b962ba4293429532a432b261b251423153219640614021303210b476b175759492a3a2935293a25360429532753254917581b471734032409140714021402130712032102194927490749164a29352936072904270427420321021947094967492747064609276429042) = box26397_6_gram50_run32 :=
  run_from_eq row26397Orientation.signs 32 23 0xb9a595a3b962ba4293429532a432b261b251423153219640614021303210b476b175759492a3a2935293a25360429532753254917581b471734032409140714021402130712032102194927490749164a29352936072904270427420321021947094967492747064609276429042 box26397_6_gram50_run0_eq (box26397_6_gram50_run32_eq)

def box26397_6_gram50 : Tree 12 := .close 55 0xb9a595a3b962ba4293429532a432b261b251423153219640614021303210b476b175759492a3a2935293a25360429532753254917581b471734032409140714021402130712032102194927490749164a29352936072904270427420321021947094967492747064609276429042
private theorem box26397_6_gram50_checked : box26397_6_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram50_run (by decide +kernel)

private def box26397_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram49_right.bind (run row26397Orientation.signs 13 0x4072704242313240214021303210219492747064609276429042))).map Grid.toRows)
private def box26397_6_gram51_run0 : Option (Grid 12) := box26397_6_gram51_run0Rows.map Grid.ofRows
private theorem box26397_6_gram51_run0_eq : (box26397_6_gram49_right.bind (run row26397Orientation.signs 13 0x4072704242313240214021303210219492747064609276429042)) = box26397_6_gram51_run0 := by decide +kernel

private theorem box26397_6_gram51_run : box26397_6_gram49_right.bind (run row26397Orientation.signs 13 0x4072704242313240214021303210219492747064609276429042) = box26397_6_gram51_run0 :=
  box26397_6_gram51_run0_eq

def box26397_6_gram51 : Tree 12 := .close 13 0x4072704242313240214021303210219492747064609276429042
private theorem box26397_6_gram51_checked : box26397_6_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram51_run (by decide +kernel)

def box26397_6_gram49 : Tree 12 := .split 5 0x21609164967492747642 2 4 (-85841461663126) box26397_6_gram50 box26397_6_gram51
private theorem box26397_6_gram49_checked : box26397_6_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram49_run box26397_6_gram49_left_eq box26397_6_gram49_right_eq box26397_6_gram50_checked box26397_6_gram51_checked

private def box26397_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram48_right.bind (run row26397Orientation.signs 4 0x6094967492747642))).map Grid.toRows)
private def box26397_6_gram52_run0 : Option (Grid 12) := box26397_6_gram52_run0Rows.map Grid.ofRows
private theorem box26397_6_gram52_run0_eq : (box26397_6_gram48_right.bind (run row26397Orientation.signs 4 0x6094967492747642)) = box26397_6_gram52_run0 := by decide +kernel

private theorem box26397_6_gram52_run : box26397_6_gram48_right.bind (run row26397Orientation.signs 4 0x6094967492747642) = box26397_6_gram52_run0 :=
  box26397_6_gram52_run0_eq

private def box26397_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram52_run0 0 0 2 4 (-85841461663126) false).map Grid.toRows)
private def box26397_6_gram52_left : Option (Grid 12) := box26397_6_gram52_leftRows.map Grid.ofRows
private theorem box26397_6_gram52_left_eq : splitChild? row26397Orientation.signs box26397_6_gram52_run0 0 0 2 4 (-85841461663126) false = box26397_6_gram52_left := by decide +kernel

private def box26397_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram52_run0 0 0 2 4 (-85841461663126) true).map Grid.toRows)
private def box26397_6_gram52_right : Option (Grid 12) := box26397_6_gram52_rightRows.map Grid.ofRows
private theorem box26397_6_gram52_right_eq : splitChild? row26397Orientation.signs box26397_6_gram52_run0 0 0 2 4 (-85841461663126) true = box26397_6_gram52_right := by decide +kernel

private def box26397_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram52_left.bind (run row26397Orientation.signs 6 0x742070646092904292747642))).map Grid.toRows)
private def box26397_6_gram53_run0 : Option (Grid 12) := box26397_6_gram53_run0Rows.map Grid.ofRows
private theorem box26397_6_gram53_run0_eq : (box26397_6_gram52_left.bind (run row26397Orientation.signs 6 0x742070646092904292747642)) = box26397_6_gram53_run0 := by decide +kernel

private theorem box26397_6_gram53_run : box26397_6_gram52_left.bind (run row26397Orientation.signs 6 0x742070646092904292747642) = box26397_6_gram53_run0 :=
  box26397_6_gram53_run0_eq

def box26397_6_gram53 : Tree 12 := .close 6 0x742070646092904292747642
private theorem box26397_6_gram53_checked : box26397_6_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram53_run (by decide +kernel)

private def box26397_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram52_right.bind (run row26397Orientation.signs 4 0x9072706290427042))).map Grid.toRows)
private def box26397_6_gram54_run0 : Option (Grid 12) := box26397_6_gram54_run0Rows.map Grid.ofRows
private theorem box26397_6_gram54_run0_eq : (box26397_6_gram52_right.bind (run row26397Orientation.signs 4 0x9072706290427042)) = box26397_6_gram54_run0 := by decide +kernel

private theorem box26397_6_gram54_run : box26397_6_gram52_right.bind (run row26397Orientation.signs 4 0x9072706290427042) = box26397_6_gram54_run0 :=
  box26397_6_gram54_run0_eq

def box26397_6_gram54 : Tree 12 := .close 4 0x9072706290427042
private theorem box26397_6_gram54_checked : box26397_6_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram54_run (by decide +kernel)

def box26397_6_gram52 : Tree 12 := .split 4 0x6094967492747642 2 4 (-85841461663126) box26397_6_gram53 box26397_6_gram54
private theorem box26397_6_gram52_checked : box26397_6_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram52_run box26397_6_gram52_left_eq box26397_6_gram52_right_eq box26397_6_gram53_checked box26397_6_gram54_checked

def box26397_6_gram48 : Tree 12 := .split 0 0x0 4 7 (-89930292986378) box26397_6_gram49 box26397_6_gram52
private theorem box26397_6_gram48_checked : box26397_6_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram47_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram48_run box26397_6_gram48_left_eq box26397_6_gram48_right_eq box26397_6_gram49_checked box26397_6_gram52_checked

private def box26397_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram47_right.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_6_gram55_run0 : Option (Grid 12) := box26397_6_gram55_run0Rows.map Grid.ofRows
private theorem box26397_6_gram55_run0_eq : (box26397_6_gram47_right.bind (run row26397Orientation.signs 1 0x9274)) = box26397_6_gram55_run0 := by decide +kernel

private theorem box26397_6_gram55_run : box26397_6_gram47_right.bind (run row26397Orientation.signs 1 0x9274) = box26397_6_gram55_run0 :=
  box26397_6_gram55_run0_eq

private def box26397_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram55_run0 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box26397_6_gram55_left : Option (Grid 12) := box26397_6_gram55_leftRows.map Grid.ofRows
private theorem box26397_6_gram55_left_eq : splitChild? row26397Orientation.signs box26397_6_gram55_run0 0 0 4 7 (-89930292986378) false = box26397_6_gram55_left := by decide +kernel

private def box26397_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram55_run0 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box26397_6_gram55_right : Option (Grid 12) := box26397_6_gram55_rightRows.map Grid.ofRows
private theorem box26397_6_gram55_right_eq : splitChild? row26397Orientation.signs box26397_6_gram55_run0 0 0 4 7 (-89930292986378) true = box26397_6_gram55_right := by decide +kernel

private def box26397_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram55_left.bind (run row26397Orientation.signs 12 0x214021302194913232902160914090629042967492747642))).map Grid.toRows)
private def box26397_6_gram56_run0 : Option (Grid 12) := box26397_6_gram56_run0Rows.map Grid.ofRows
private theorem box26397_6_gram56_run0_eq : (box26397_6_gram55_left.bind (run row26397Orientation.signs 12 0x214021302194913232902160914090629042967492747642)) = box26397_6_gram56_run0 := by decide +kernel

private theorem box26397_6_gram56_run : box26397_6_gram55_left.bind (run row26397Orientation.signs 12 0x214021302194913232902160914090629042967492747642) = box26397_6_gram56_run0 :=
  box26397_6_gram56_run0_eq

def box26397_6_gram56 : Tree 12 := .close 12 0x214021302194913232902160914090629042967492747642
private theorem box26397_6_gram56_checked : box26397_6_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram55_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram56_run (by decide +kernel)

private def box26397_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram55_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_6_gram57_run0 : Option (Grid 12) := box26397_6_gram57_run0Rows.map Grid.ofRows
private theorem box26397_6_gram57_run0_eq : (box26397_6_gram55_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_6_gram57_run0 := by decide +kernel

private theorem box26397_6_gram57_run : box26397_6_gram55_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_6_gram57_run0 :=
  box26397_6_gram57_run0_eq

def box26397_6_gram57 : Tree 12 := .close 3 0x907490727042
private theorem box26397_6_gram57_checked : box26397_6_gram57.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram57_run (by decide +kernel)

def box26397_6_gram55 : Tree 12 := .split 1 0x9274 4 7 (-89930292986378) box26397_6_gram56 box26397_6_gram57
private theorem box26397_6_gram55_checked : box26397_6_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram47_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram55_run box26397_6_gram55_left_eq box26397_6_gram55_right_eq box26397_6_gram56_checked box26397_6_gram57_checked

def box26397_6_gram47 : Tree 12 := .split 0 0x0 2 4 (-63915677137410) box26397_6_gram48 box26397_6_gram55
private theorem box26397_6_gram47_checked : box26397_6_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram47_run box26397_6_gram47_left_eq box26397_6_gram47_right_eq box26397_6_gram48_checked box26397_6_gram55_checked

private theorem box26397_6_gram58_run : box26397_6_gram46_right.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram46_right :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram46_right

private def box26397_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram46_right 0 0 2 4 (-63915677137410) false).map Grid.toRows)
private def box26397_6_gram58_left : Option (Grid 12) := box26397_6_gram58_leftRows.map Grid.ofRows
private theorem box26397_6_gram58_left_eq : splitChild? row26397Orientation.signs box26397_6_gram46_right 0 0 2 4 (-63915677137410) false = box26397_6_gram58_left := by decide +kernel

private def box26397_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram46_right 0 0 2 4 (-63915677137410) true).map Grid.toRows)
private def box26397_6_gram58_right : Option (Grid 12) := box26397_6_gram58_rightRows.map Grid.ofRows
private theorem box26397_6_gram58_right_eq : splitChild? row26397Orientation.signs box26397_6_gram46_right 0 0 2 4 (-63915677137410) true = box26397_6_gram58_right := by decide +kernel

private theorem box26397_6_gram59_run : box26397_6_gram58_left.bind (run row26397Orientation.signs 0 0x0) = box26397_6_gram58_left :=
  run_from_zero row26397Orientation.signs 0 box26397_6_gram58_left

private def box26397_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram58_left 0 0 4 7 (-43352836386112) false).map Grid.toRows)
private def box26397_6_gram59_left : Option (Grid 12) := box26397_6_gram59_leftRows.map Grid.ofRows
private theorem box26397_6_gram59_left_eq : splitChild? row26397Orientation.signs box26397_6_gram58_left 0 0 4 7 (-43352836386112) false = box26397_6_gram59_left := by decide +kernel

private def box26397_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram58_left 0 0 4 7 (-43352836386112) true).map Grid.toRows)
private def box26397_6_gram59_right : Option (Grid 12) := box26397_6_gram59_rightRows.map Grid.ofRows
private theorem box26397_6_gram59_right_eq : splitChild? row26397Orientation.signs box26397_6_gram58_left 0 0 4 7 (-43352836386112) true = box26397_6_gram59_right := by decide +kernel

private def box26397_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram59_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_6_gram60_run0 : Option (Grid 12) := box26397_6_gram60_run0Rows.map Grid.ofRows
private theorem box26397_6_gram60_run0_eq : (box26397_6_gram59_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_6_gram60_run0 := by decide +kernel

private theorem box26397_6_gram60_run : box26397_6_gram59_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_6_gram60_run0 :=
  box26397_6_gram60_run0_eq

private def box26397_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram60_run0 0 0 2 4 (-85841461663126) false).map Grid.toRows)
private def box26397_6_gram60_left : Option (Grid 12) := box26397_6_gram60_leftRows.map Grid.ofRows
private theorem box26397_6_gram60_left_eq : splitChild? row26397Orientation.signs box26397_6_gram60_run0 0 0 2 4 (-85841461663126) false = box26397_6_gram60_left := by decide +kernel

private def box26397_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_6_gram60_run0 0 0 2 4 (-85841461663126) true).map Grid.toRows)
private def box26397_6_gram60_right : Option (Grid 12) := box26397_6_gram60_rightRows.map Grid.ofRows
private theorem box26397_6_gram60_right_eq : splitChild? row26397Orientation.signs box26397_6_gram60_run0 0 0 2 4 (-85841461663126) true = box26397_6_gram60_right := by decide +kernel

private def box26397_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram60_left.bind (run row26397Orientation.signs 4 0x7094907490727042))).map Grid.toRows)
private def box26397_6_gram61_run0 : Option (Grid 12) := box26397_6_gram61_run0Rows.map Grid.ofRows
private theorem box26397_6_gram61_run0_eq : (box26397_6_gram60_left.bind (run row26397Orientation.signs 4 0x7094907490727042)) = box26397_6_gram61_run0 := by decide +kernel

private theorem box26397_6_gram61_run : box26397_6_gram60_left.bind (run row26397Orientation.signs 4 0x7094907490727042) = box26397_6_gram61_run0 :=
  box26397_6_gram61_run0_eq

def box26397_6_gram61 : Tree 12 := .close 4 0x7094907490727042
private theorem box26397_6_gram61_checked : box26397_6_gram61.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box26397_6_gram61_run (by decide +kernel)

private def box26397_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram60_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_6_gram62_run0 : Option (Grid 12) := box26397_6_gram62_run0Rows.map Grid.ofRows
private theorem box26397_6_gram62_run0_eq : (box26397_6_gram60_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_6_gram62_run0 := by decide +kernel

private theorem box26397_6_gram62_run : box26397_6_gram60_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_6_gram62_run0 :=
  box26397_6_gram62_run0_eq

def box26397_6_gram62 : Tree 12 := .close 3 0x907490727042
private theorem box26397_6_gram62_checked : box26397_6_gram62.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram62_run (by decide +kernel)

def box26397_6_gram60 : Tree 12 := .split 1 0x9274 2 4 (-85841461663126) box26397_6_gram61 box26397_6_gram62
private theorem box26397_6_gram60_checked : box26397_6_gram60.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram60_run box26397_6_gram60_left_eq box26397_6_gram60_right_eq box26397_6_gram61_checked box26397_6_gram62_checked

private def box26397_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram59_right.bind (run row26397Orientation.signs 25 0xb1a7ba87b187a187a1b5b174a7b3ba83ba53b781b34071b8b174b074b043b476b47171b8b176762171407130734076427042))).map Grid.toRows)
private def box26397_6_gram63_run0 : Option (Grid 12) := box26397_6_gram63_run0Rows.map Grid.ofRows
private theorem box26397_6_gram63_run0_eq : (box26397_6_gram59_right.bind (run row26397Orientation.signs 25 0xb1a7ba87b187a187a1b5b174a7b3ba83ba53b781b34071b8b174b074b043b476b47171b8b176762171407130734076427042)) = box26397_6_gram63_run0 := by decide +kernel

private theorem box26397_6_gram63_run : box26397_6_gram59_right.bind (run row26397Orientation.signs 25 0xb1a7ba87b187a187a1b5b174a7b3ba83ba53b781b34071b8b174b074b043b476b47171b8b176762171407130734076427042) = box26397_6_gram63_run0 :=
  box26397_6_gram63_run0_eq

def box26397_6_gram63 : Tree 12 := .close 25 0xb1a7ba87b187a187a1b5b174a7b3ba83ba53b781b34071b8b174b074b043b476b47171b8b176762171407130734076427042
private theorem box26397_6_gram63_checked : box26397_6_gram63.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram63_run (by decide +kernel)

def box26397_6_gram59 : Tree 12 := .split 0 0x0 4 7 (-43352836386112) box26397_6_gram60 box26397_6_gram63
private theorem box26397_6_gram59_checked : box26397_6_gram59.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box26397_6_gram59_run box26397_6_gram59_left_eq box26397_6_gram59_right_eq box26397_6_gram60_checked box26397_6_gram63_checked

private def box26397_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_6_gram58_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042))).map Grid.toRows)
private def box26397_6_gram64_run0 : Option (Grid 12) := box26397_6_gram64_run0Rows.map Grid.ofRows
private theorem box26397_6_gram64_run0_eq : (box26397_6_gram58_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042)) = box26397_6_gram64_run0 := by decide +kernel

private theorem box26397_6_gram64_run : box26397_6_gram58_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042) = box26397_6_gram64_run0 :=
  box26397_6_gram64_run0_eq

def box26397_6_gram64 : Tree 12 := .close 9 0x324042303210217432707140713073207042
private theorem box26397_6_gram64_checked : box26397_6_gram64.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box26397_6_gram64_run (by decide +kernel)

def box26397_6_gram58 : Tree 12 := .split 0 0x0 2 4 (-63915677137410) box26397_6_gram59 box26397_6_gram64
private theorem box26397_6_gram58_checked : box26397_6_gram58.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram46_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram58_run box26397_6_gram58_left_eq box26397_6_gram58_right_eq box26397_6_gram59_checked box26397_6_gram64_checked

def box26397_6_gram46 : Tree 12 := .split 0 0x0 4 7 (-66641564686245) box26397_6_gram47 box26397_6_gram58
private theorem box26397_6_gram46_checked : box26397_6_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram46_run box26397_6_gram46_left_eq box26397_6_gram46_right_eq box26397_6_gram47_checked box26397_6_gram58_checked

def box26397_6_gram22 : Tree 12 := .split 0 0x0 2 4 (-107767246188841) box26397_6_gram23 box26397_6_gram46
private theorem box26397_6_gram22_checked : box26397_6_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_6_gram22_run box26397_6_gram22_left_eq box26397_6_gram22_right_eq box26397_6_gram23_checked box26397_6_gram46_checked

def box26397_6_gram0 : Tree 12 := .split 8 0x321071b895a3a04390435261b0616031 4 7 (-113219021286511) box26397_6_gram1 box26397_6_gram22
private theorem box26397_6_gram0_checked : box26397_6_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_6_start = true :=
  Tree.checkToFrom_split_eq box26397_6_gram0_run box26397_6_gram0_left_eq box26397_6_gram0_right_eq box26397_6_gram1_checked box26397_6_gram22_checked

def box26397_6 : CoherenceTree 12 := .box box26397_6_gram0

theorem box26397_6_checked : box26397_6.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box26397_6_gram0)
    box26397_6_start_eq box26397_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
