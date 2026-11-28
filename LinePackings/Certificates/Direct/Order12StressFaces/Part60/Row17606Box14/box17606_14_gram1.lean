module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box14.Bounds

/-! # Gram checks for row 17606 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_14_gram1_run : box17606_14_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_14_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_14_gram0_left

private def box17606_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram0_left 0 0 1 5 (121023470286590) false).map Grid.toRows)
private def box17606_14_gram1_left : Option (Grid 12) := box17606_14_gram1_leftRows.map Grid.ofRows
private theorem box17606_14_gram1_left_eq : splitChild? row17606Orientation.signs box17606_14_gram0_left 0 0 1 5 (121023470286590) false = box17606_14_gram1_left := by decide +kernel

private def box17606_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram0_left 0 0 1 5 (121023470286590) true).map Grid.toRows)
private def box17606_14_gram1_right : Option (Grid 12) := box17606_14_gram1_rightRows.map Grid.ofRows
private theorem box17606_14_gram1_right_eq : splitChild? row17606Orientation.signs box17606_14_gram0_left 0 0 1 5 (121023470286590) true = box17606_14_gram1_right := by decide +kernel

private theorem box17606_14_gram2_run : box17606_14_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_14_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_14_gram1_left

private def box17606_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram1_left 0 0 0 5 (76870494558632) false).map Grid.toRows)
private def box17606_14_gram2_left : Option (Grid 12) := box17606_14_gram2_leftRows.map Grid.ofRows
private theorem box17606_14_gram2_left_eq : splitChild? row17606Orientation.signs box17606_14_gram1_left 0 0 0 5 (76870494558632) false = box17606_14_gram2_left := by decide +kernel

private def box17606_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram1_left 0 0 0 5 (76870494558632) true).map Grid.toRows)
private def box17606_14_gram2_right : Option (Grid 12) := box17606_14_gram2_rightRows.map Grid.ofRows
private theorem box17606_14_gram2_right_eq : splitChild? row17606Orientation.signs box17606_14_gram1_left 0 0 0 5 (76870494558632) true = box17606_14_gram2_right := by decide +kernel

private def box17606_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram2_left.bind (run row17606Orientation.signs 12 0x712051202130321021303210213032102130321070522150))).map Grid.toRows)
private def box17606_14_gram3_run0 : Option (Grid 12) := box17606_14_gram3_run0Rows.map Grid.ofRows
private theorem box17606_14_gram3_run0_eq : (box17606_14_gram2_left.bind (run row17606Orientation.signs 12 0x712051202130321021303210213032102130321070522150)) = box17606_14_gram3_run0 := by decide +kernel

private theorem box17606_14_gram3_run : box17606_14_gram2_left.bind (run row17606Orientation.signs 12 0x712051202130321021303210213032102130321070522150) = box17606_14_gram3_run0 :=
  box17606_14_gram3_run0_eq

private def box17606_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram3_run0 0 0 1 5 (70926165415848) false).map Grid.toRows)
private def box17606_14_gram3_left : Option (Grid 12) := box17606_14_gram3_leftRows.map Grid.ofRows
private theorem box17606_14_gram3_left_eq : splitChild? row17606Orientation.signs box17606_14_gram3_run0 0 0 1 5 (70926165415848) false = box17606_14_gram3_left := by decide +kernel

private def box17606_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram3_run0 0 0 1 5 (70926165415848) true).map Grid.toRows)
private def box17606_14_gram3_right : Option (Grid 12) := box17606_14_gram3_rightRows.map Grid.ofRows
private theorem box17606_14_gram3_right_eq : splitChild? row17606Orientation.signs box17606_14_gram3_run0 0 0 1 5 (70926165415848) true = box17606_14_gram3_right := by decide +kernel

private def box17606_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram3_left.bind (run row17606Orientation.signs 15 0x98539581985185909560985395a0a0518051a075a15485b1857171505310))).map Grid.toRows)
private def box17606_14_gram4_run0 : Option (Grid 12) := box17606_14_gram4_run0Rows.map Grid.ofRows
private theorem box17606_14_gram4_run0_eq : (box17606_14_gram3_left.bind (run row17606Orientation.signs 15 0x98539581985185909560985395a0a0518051a075a15485b1857171505310)) = box17606_14_gram4_run0 := by decide +kernel

private theorem box17606_14_gram4_run : box17606_14_gram3_left.bind (run row17606Orientation.signs 15 0x98539581985185909560985395a0a0518051a075a15485b1857171505310) = box17606_14_gram4_run0 :=
  box17606_14_gram4_run0_eq

def box17606_14_gram4 : Tree 12 := .close 15 0x98539581985185909560985395a0a0518051a075a15485b1857171505310
private theorem box17606_14_gram4_checked : box17606_14_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram4_run (by decide +kernel)

private def box17606_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram3_right.bind (run row17606Orientation.signs 32 0x865286b185b182b1b251823185909560b650815061502150954021305120b6103210509640b58065b154869395835183b083985386536352615260528132803285b182b1b251b05182318521b321532150219460213053203210b154b05440512150))).map Grid.toRows)
private def box17606_14_gram5_run0 : Option (Grid 12) := box17606_14_gram5_run0Rows.map Grid.ofRows
private theorem box17606_14_gram5_run0_eq : (box17606_14_gram3_right.bind (run row17606Orientation.signs 32 0x865286b185b182b1b251823185909560b650815061502150954021305120b6103210509640b58065b154869395835183b083985386536352615260528132803285b182b1b251b05182318521b321532150219460213053203210b154b05440512150)) = box17606_14_gram5_run0 := by decide +kernel

private def box17606_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram5_run0.bind (run row17606Orientation.signs 17 0x865286b185b182b1b251823185909560b650815061502150954021305120b6103210))).map Grid.toRows)
private def box17606_14_gram5_run32 : Option (Grid 12) := box17606_14_gram5_run32Rows.map Grid.ofRows
private theorem box17606_14_gram5_run32_eq : (box17606_14_gram5_run0.bind (run row17606Orientation.signs 17 0x865286b185b182b1b251823185909560b650815061502150954021305120b6103210)) = box17606_14_gram5_run32 := by decide +kernel

private theorem box17606_14_gram5_run : box17606_14_gram3_right.bind (run row17606Orientation.signs 49 0x865286b185b182b1b251823185909560b650815061502150954021305120b6103210509640b58065b154869395835183b083985386536352615260528132803285b182b1b251b05182318521b321532150219460213053203210b154b05440512150) = box17606_14_gram5_run32 :=
  run_from_eq row17606Orientation.signs 32 17 0x865286b185b182b1b251823185909560b650815061502150954021305120b6103210509640b58065b154869395835183b083985386536352615260528132803285b182b1b251b05182318521b321532150219460213053203210b154b05440512150 box17606_14_gram5_run0_eq (box17606_14_gram5_run32_eq)

def box17606_14_gram5 : Tree 12 := .close 49 0x865286b185b182b1b251823185909560b650815061502150954021305120b6103210509640b58065b154869395835183b083985386536352615260528132803285b182b1b251b05182318521b321532150219460213053203210b154b05440512150
private theorem box17606_14_gram5_checked : box17606_14_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram5_run (by decide +kernel)

def box17606_14_gram3 : Tree 12 := .split 12 0x712051202130321021303210213032102130321070522150 1 5 (70926165415848) box17606_14_gram4 box17606_14_gram5
private theorem box17606_14_gram3_checked : box17606_14_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram3_run box17606_14_gram3_left_eq box17606_14_gram3_right_eq box17606_14_gram4_checked box17606_14_gram5_checked

private def box17606_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram2_right.bind (run row17606Orientation.signs 4 0x4031437560525310))).map Grid.toRows)
private def box17606_14_gram6_run0 : Option (Grid 12) := box17606_14_gram6_run0Rows.map Grid.ofRows
private theorem box17606_14_gram6_run0_eq : (box17606_14_gram2_right.bind (run row17606Orientation.signs 4 0x4031437560525310)) = box17606_14_gram6_run0 := by decide +kernel

private theorem box17606_14_gram6_run : box17606_14_gram2_right.bind (run row17606Orientation.signs 4 0x4031437560525310) = box17606_14_gram6_run0 :=
  box17606_14_gram6_run0_eq

private def box17606_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram6_run0 0 0 1 5 (76870494558632) false).map Grid.toRows)
private def box17606_14_gram6_left : Option (Grid 12) := box17606_14_gram6_leftRows.map Grid.ofRows
private theorem box17606_14_gram6_left_eq : splitChild? row17606Orientation.signs box17606_14_gram6_run0 0 0 1 5 (76870494558632) false = box17606_14_gram6_left := by decide +kernel

private def box17606_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram6_run0 0 0 1 5 (76870494558632) true).map Grid.toRows)
private def box17606_14_gram6_right : Option (Grid 12) := box17606_14_gram6_rightRows.map Grid.ofRows
private theorem box17606_14_gram6_right_eq : splitChild? row17606Orientation.signs box17606_14_gram6_run0 0 0 1 5 (76870494558632) true = box17606_14_gram6_right := by decide +kernel

private def box17606_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram6_left.bind (run row17606Orientation.signs 30 0x9185859351939583985385b15341852153909560915021505140431085939043605282b1534150414031956094602150954043104031946043104051))).map Grid.toRows)
private def box17606_14_gram7_run0 : Option (Grid 12) := box17606_14_gram7_run0Rows.map Grid.ofRows
private theorem box17606_14_gram7_run0_eq : (box17606_14_gram6_left.bind (run row17606Orientation.signs 30 0x9185859351939583985385b15341852153909560915021505140431085939043605282b1534150414031956094602150954043104031946043104051)) = box17606_14_gram7_run0 := by decide +kernel

private theorem box17606_14_gram7_run : box17606_14_gram6_left.bind (run row17606Orientation.signs 30 0x9185859351939583985385b15341852153909560915021505140431085939043605282b1534150414031956094602150954043104031946043104051) = box17606_14_gram7_run0 :=
  box17606_14_gram7_run0_eq

def box17606_14_gram7 : Tree 12 := .close 30 0x9185859351939583985385b15341852153909560915021505140431085939043605282b1534150414031956094602150954043104031946043104051
private theorem box17606_14_gram7_checked : box17606_14_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram7_run (by decide +kernel)

private def box17606_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram6_right.bind (run row17606Orientation.signs 3 0x82b1b1542150))).map Grid.toRows)
private def box17606_14_gram8_run0 : Option (Grid 12) := box17606_14_gram8_run0Rows.map Grid.ofRows
private theorem box17606_14_gram8_run0_eq : (box17606_14_gram6_right.bind (run row17606Orientation.signs 3 0x82b1b1542150)) = box17606_14_gram8_run0 := by decide +kernel

private theorem box17606_14_gram8_run : box17606_14_gram6_right.bind (run row17606Orientation.signs 3 0x82b1b1542150) = box17606_14_gram8_run0 :=
  box17606_14_gram8_run0_eq

private def box17606_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram8_run0 0 0 0 5 (98946982422611) false).map Grid.toRows)
private def box17606_14_gram8_left : Option (Grid 12) := box17606_14_gram8_leftRows.map Grid.ofRows
private theorem box17606_14_gram8_left_eq : splitChild? row17606Orientation.signs box17606_14_gram8_run0 0 0 0 5 (98946982422611) false = box17606_14_gram8_left := by decide +kernel

private def box17606_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram8_run0 0 0 0 5 (98946982422611) true).map Grid.toRows)
private def box17606_14_gram8_right : Option (Grid 12) := box17606_14_gram8_rightRows.map Grid.ofRows
private theorem box17606_14_gram8_right_eq : splitChild? row17606Orientation.signs box17606_14_gram8_run0 0 0 0 5 (98946982422611) true = box17606_14_gram8_right := by decide +kernel

private def box17606_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram8_left.bind (run row17606Orientation.signs 12 0x908585938093985385b18521956021303210605221505310))).map Grid.toRows)
private def box17606_14_gram9_run0 : Option (Grid 12) := box17606_14_gram9_run0Rows.map Grid.ofRows
private theorem box17606_14_gram9_run0_eq : (box17606_14_gram8_left.bind (run row17606Orientation.signs 12 0x908585938093985385b18521956021303210605221505310)) = box17606_14_gram9_run0 := by decide +kernel

private theorem box17606_14_gram9_run : box17606_14_gram8_left.bind (run row17606Orientation.signs 12 0x908585938093985385b18521956021303210605221505310) = box17606_14_gram9_run0 :=
  box17606_14_gram9_run0_eq

def box17606_14_gram9 : Tree 12 := .close 12 0x908585938093985385b18521956021303210605221505310
private theorem box17606_14_gram9_checked : box17606_14_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram9_run (by decide +kernel)

private def box17606_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram8_right.bind (run row17606Orientation.signs 13 0x90659581985395609183985395629260605285b1852121505310))).map Grid.toRows)
private def box17606_14_gram10_run0 : Option (Grid 12) := box17606_14_gram10_run0Rows.map Grid.ofRows
private theorem box17606_14_gram10_run0_eq : (box17606_14_gram8_right.bind (run row17606Orientation.signs 13 0x90659581985395609183985395629260605285b1852121505310)) = box17606_14_gram10_run0 := by decide +kernel

private theorem box17606_14_gram10_run : box17606_14_gram8_right.bind (run row17606Orientation.signs 13 0x90659581985395609183985395629260605285b1852121505310) = box17606_14_gram10_run0 :=
  box17606_14_gram10_run0_eq

def box17606_14_gram10 : Tree 12 := .close 13 0x90659581985395609183985395629260605285b1852121505310
private theorem box17606_14_gram10_checked : box17606_14_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram10_run (by decide +kernel)

def box17606_14_gram8 : Tree 12 := .split 3 0x82b1b1542150 0 5 (98946982422611) box17606_14_gram9 box17606_14_gram10
private theorem box17606_14_gram8_checked : box17606_14_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box17606_14_gram8_run box17606_14_gram8_left_eq box17606_14_gram8_right_eq box17606_14_gram9_checked box17606_14_gram10_checked

def box17606_14_gram6 : Tree 12 := .split 4 0x4031437560525310 1 5 (76870494558632) box17606_14_gram7 box17606_14_gram8
private theorem box17606_14_gram6_checked : box17606_14_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box17606_14_gram6_run box17606_14_gram6_left_eq box17606_14_gram6_right_eq box17606_14_gram7_checked box17606_14_gram8_checked

def box17606_14_gram2 : Tree 12 := .split 0 0x0 0 5 (76870494558632) box17606_14_gram3 box17606_14_gram6
private theorem box17606_14_gram2_checked : box17606_14_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram2_run box17606_14_gram2_left_eq box17606_14_gram2_right_eq box17606_14_gram3_checked box17606_14_gram6_checked

private def box17606_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram1_right.bind (run row17606Orientation.signs 11 0xb15482b1213051203210213032102130321021502130))).map Grid.toRows)
private def box17606_14_gram11_run0 : Option (Grid 12) := box17606_14_gram11_run0Rows.map Grid.ofRows
private theorem box17606_14_gram11_run0_eq : (box17606_14_gram1_right.bind (run row17606Orientation.signs 11 0xb15482b1213051203210213032102130321021502130)) = box17606_14_gram11_run0 := by decide +kernel

private theorem box17606_14_gram11_run : box17606_14_gram1_right.bind (run row17606Orientation.signs 11 0xb15482b1213051203210213032102130321021502130) = box17606_14_gram11_run0 :=
  box17606_14_gram11_run0_eq

private def box17606_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram11_run0 0 0 0 5 (85070642804127) false).map Grid.toRows)
private def box17606_14_gram11_left : Option (Grid 12) := box17606_14_gram11_leftRows.map Grid.ofRows
private theorem box17606_14_gram11_left_eq : splitChild? row17606Orientation.signs box17606_14_gram11_run0 0 0 0 5 (85070642804127) false = box17606_14_gram11_left := by decide +kernel

private def box17606_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram11_run0 0 0 0 5 (85070642804127) true).map Grid.toRows)
private def box17606_14_gram11_right : Option (Grid 12) := box17606_14_gram11_rightRows.map Grid.ofRows
private theorem box17606_14_gram11_right_eq : splitChild? row17606Orientation.signs box17606_14_gram11_run0 0 0 0 5 (85070642804127) true = box17606_14_gram11_right := by decide +kernel

private def box17606_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram11_left.bind (run row17606Orientation.signs 13 0xb054b083b342b2514251805140518521b3215021215051203210))).map Grid.toRows)
private def box17606_14_gram12_run0 : Option (Grid 12) := box17606_14_gram12_run0Rows.map Grid.ofRows
private theorem box17606_14_gram12_run0_eq : (box17606_14_gram11_left.bind (run row17606Orientation.signs 13 0xb054b083b342b2514251805140518521b3215021215051203210)) = box17606_14_gram12_run0 := by decide +kernel

private theorem box17606_14_gram12_run : box17606_14_gram11_left.bind (run row17606Orientation.signs 13 0xb054b083b342b2514251805140518521b3215021215051203210) = box17606_14_gram12_run0 :=
  box17606_14_gram12_run0_eq

def box17606_14_gram12 : Tree 12 := .close 13 0xb054b083b342b2514251805140518521b3215021215051203210
private theorem box17606_14_gram12_checked : box17606_14_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram12_run (by decide +kernel)

private def box17606_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram11_right.bind (run row17606Orientation.signs 18 0xb154512021305320321082b1213032109560954021303210946021303210605240512150))).map Grid.toRows)
private def box17606_14_gram13_run0 : Option (Grid 12) := box17606_14_gram13_run0Rows.map Grid.ofRows
private theorem box17606_14_gram13_run0_eq : (box17606_14_gram11_right.bind (run row17606Orientation.signs 18 0xb154512021305320321082b1213032109560954021303210946021303210605240512150)) = box17606_14_gram13_run0 := by decide +kernel

private theorem box17606_14_gram13_run : box17606_14_gram11_right.bind (run row17606Orientation.signs 18 0xb154512021305320321082b1213032109560954021303210946021303210605240512150) = box17606_14_gram13_run0 :=
  box17606_14_gram13_run0_eq

private def box17606_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram13_run0 0 0 1 5 (144385171640708) false).map Grid.toRows)
private def box17606_14_gram13_left : Option (Grid 12) := box17606_14_gram13_leftRows.map Grid.ofRows
private theorem box17606_14_gram13_left_eq : splitChild? row17606Orientation.signs box17606_14_gram13_run0 0 0 1 5 (144385171640708) false = box17606_14_gram13_left := by decide +kernel

private def box17606_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram13_run0 0 0 1 5 (144385171640708) true).map Grid.toRows)
private def box17606_14_gram13_right : Option (Grid 12) := box17606_14_gram13_rightRows.map Grid.ofRows
private theorem box17606_14_gram13_right_eq : splitChild? row17606Orientation.signs box17606_14_gram13_run0 0 0 1 5 (144385171640708) true = box17606_14_gram13_right := by decide +kernel

private def box17606_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram13_left.bind (run row17606Orientation.signs 9 0x81b5859081308095b154985385b185215310))).map Grid.toRows)
private def box17606_14_gram14_run0 : Option (Grid 12) := box17606_14_gram14_run0Rows.map Grid.ofRows
private theorem box17606_14_gram14_run0_eq : (box17606_14_gram13_left.bind (run row17606Orientation.signs 9 0x81b5859081308095b154985385b185215310)) = box17606_14_gram14_run0 := by decide +kernel

private theorem box17606_14_gram14_run : box17606_14_gram13_left.bind (run row17606Orientation.signs 9 0x81b5859081308095b154985385b185215310) = box17606_14_gram14_run0 :=
  box17606_14_gram14_run0_eq

def box17606_14_gram14 : Tree 12 := .close 9 0x81b5859081308095b154985385b185215310
private theorem box17606_14_gram14_checked : box17606_14_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram14_run (by decide +kernel)

private def box17606_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram13_right.bind (run row17606Orientation.signs 32 0x8421428021508240813021308420321050984098958694b584b5809582659853425386b185b182b1b981b68142514051862153215021869085909560215081302130532032108095b1548693b9839183985363526152605285b18521b321502121505310))).map Grid.toRows)
private def box17606_14_gram15_run0 : Option (Grid 12) := box17606_14_gram15_run0Rows.map Grid.ofRows
private theorem box17606_14_gram15_run0_eq : (box17606_14_gram13_right.bind (run row17606Orientation.signs 32 0x8421428021508240813021308420321050984098958694b584b5809582659853425386b185b182b1b981b68142514051862153215021869085909560215081302130532032108095b1548693b9839183985363526152605285b18521b321502121505310)) = box17606_14_gram15_run0 := by decide +kernel

private def box17606_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram15_run0.bind (run row17606Orientation.signs 18 0x8421428021508240813021308420321050984098958694b584b5809582659853425386b1))).map Grid.toRows)
private def box17606_14_gram15_run32 : Option (Grid 12) := box17606_14_gram15_run32Rows.map Grid.ofRows
private theorem box17606_14_gram15_run32_eq : (box17606_14_gram15_run0.bind (run row17606Orientation.signs 18 0x8421428021508240813021308420321050984098958694b584b5809582659853425386b1)) = box17606_14_gram15_run32 := by decide +kernel

private theorem box17606_14_gram15_run : box17606_14_gram13_right.bind (run row17606Orientation.signs 50 0x8421428021508240813021308420321050984098958694b584b5809582659853425386b185b182b1b981b68142514051862153215021869085909560215081302130532032108095b1548693b9839183985363526152605285b18521b321502121505310) = box17606_14_gram15_run32 :=
  run_from_eq row17606Orientation.signs 32 18 0x8421428021508240813021308420321050984098958694b584b5809582659853425386b185b182b1b981b68142514051862153215021869085909560215081302130532032108095b1548693b9839183985363526152605285b18521b321502121505310 box17606_14_gram15_run0_eq (box17606_14_gram15_run32_eq)

def box17606_14_gram15 : Tree 12 := .close 50 0x8421428021508240813021308420321050984098958694b584b5809582659853425386b185b182b1b981b68142514051862153215021869085909560215081302130532032108095b1548693b9839183985363526152605285b18521b321502121505310
private theorem box17606_14_gram15_checked : box17606_14_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram15_run (by decide +kernel)

def box17606_14_gram13 : Tree 12 := .split 18 0xb154512021305320321082b1213032109560954021303210946021303210605240512150 1 5 (144385171640708) box17606_14_gram14 box17606_14_gram15
private theorem box17606_14_gram13_checked : box17606_14_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box17606_14_gram13_run box17606_14_gram13_left_eq box17606_14_gram13_right_eq box17606_14_gram14_checked box17606_14_gram15_checked

def box17606_14_gram11 : Tree 12 := .split 11 0xb15482b1213051203210213032102130321021502130 0 5 (85070642804127) box17606_14_gram12 box17606_14_gram13
private theorem box17606_14_gram11_checked : box17606_14_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_14_gram11_run box17606_14_gram11_left_eq box17606_14_gram11_right_eq box17606_14_gram12_checked box17606_14_gram13_checked

def box17606_14_gram1 : Tree 12 := .split 0 0x0 1 5 (121023470286590) box17606_14_gram2 box17606_14_gram11
theorem box17606_14_gram1_checked : box17606_14_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram1_run box17606_14_gram1_left_eq box17606_14_gram1_right_eq box17606_14_gram2_checked box17606_14_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
