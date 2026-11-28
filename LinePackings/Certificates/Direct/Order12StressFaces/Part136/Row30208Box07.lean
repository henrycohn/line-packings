module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30208 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30208_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30208Pattern row30208Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30208_7_start : Option (Grid 12) := box30208_7_startRows.map Grid.ofRows
private theorem box30208_7_start_eq : (some (angleStart row30208Pattern row30208Cuts (206373934487043, 206743370393976))) = box30208_7_start := by decide +kernel

private def box30208_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_start.bind (run row30208Orientation.signs 32 0x82b571b5b2a582a5612071ba85b7ba876087a1b5a6837683b073807393b187ba85ba75ba21ba75a885b7a3b7ba87a38771a587ba75baa1b575a8b3a885b7a3b7ba8787ba75a8b3a8a9b785b7ba87619487b3))).map Grid.toRows)
private def box30208_7_gram0_run0 : Option (Grid 12) := box30208_7_gram0_run0Rows.map Grid.ofRows
private theorem box30208_7_gram0_run0_eq : (box30208_7_start.bind (run row30208Orientation.signs 32 0x82b571b5b2a582a5612071ba85b7ba876087a1b5a6837683b073807393b187ba85ba75ba21ba75a885b7a3b7ba87a38771a587ba75baa1b575a8b3a885b7a3b7ba8787ba75a8b3a8a9b785b7ba87619487b3)) = box30208_7_gram0_run0 := by decide +kernel

private def box30208_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_gram0_run0.bind (run row30208Orientation.signs 9 0x82b571b5b2a582a5612071ba85b7ba876087))).map Grid.toRows)
private def box30208_7_gram0_run32 : Option (Grid 12) := box30208_7_gram0_run32Rows.map Grid.ofRows
private theorem box30208_7_gram0_run32_eq : (box30208_7_gram0_run0.bind (run row30208Orientation.signs 9 0x82b571b5b2a582a5612071ba85b7ba876087)) = box30208_7_gram0_run32 := by decide +kernel

private theorem box30208_7_gram0_run : box30208_7_start.bind (run row30208Orientation.signs 41 0x82b571b5b2a582a5612071ba85b7ba876087a1b5a6837683b073807393b187ba85ba75ba21ba75a885b7a3b7ba87a38771a587ba75baa1b575a8b3a885b7a3b7ba8787ba75a8b3a8a9b785b7ba87619487b3) = box30208_7_gram0_run32 :=
  run_from_eq row30208Orientation.signs 32 9 0x82b571b5b2a582a5612071ba85b7ba876087a1b5a6837683b073807393b187ba85ba75ba21ba75a885b7a3b7ba87a38771a587ba75baa1b575a8b3a885b7a3b7ba8787ba75a8b3a8a9b785b7ba87619487b3 box30208_7_gram0_run0_eq (box30208_7_gram0_run32_eq)

private def box30208_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_7_gram0_run32 0 0 8 9 (121347812823664) false).map Grid.toRows)
private def box30208_7_gram0_left : Option (Grid 12) := box30208_7_gram0_leftRows.map Grid.ofRows
private theorem box30208_7_gram0_left_eq : splitChild? row30208Orientation.signs box30208_7_gram0_run32 0 0 8 9 (121347812823664) false = box30208_7_gram0_left := by decide +kernel

private def box30208_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_7_gram0_run32 0 0 8 9 (121347812823664) true).map Grid.toRows)
private def box30208_7_gram0_right : Option (Grid 12) := box30208_7_gram0_rightRows.map Grid.ofRows
private theorem box30208_7_gram0_right_eq : splitChild? row30208Orientation.signs box30208_7_gram0_run32 0 0 8 9 (121347812823664) true = box30208_7_gram0_right := by decide +kernel

private def box30208_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_gram0_left.bind (run row30208Orientation.signs 18 0x718071baa186718661a4612021bab2a892a882a6a186b498a69798ba81b9a9b88194a984))).map Grid.toRows)
private def box30208_7_gram1_run0 : Option (Grid 12) := box30208_7_gram1_run0Rows.map Grid.ofRows
private theorem box30208_7_gram1_run0_eq : (box30208_7_gram0_left.bind (run row30208Orientation.signs 18 0x718071baa186718661a4612021bab2a892a882a6a186b498a69798ba81b9a9b88194a984)) = box30208_7_gram1_run0 := by decide +kernel

private theorem box30208_7_gram1_run : box30208_7_gram0_left.bind (run row30208Orientation.signs 18 0x718071baa186718661a4612021bab2a892a882a6a186b498a69798ba81b9a9b88194a984) = box30208_7_gram1_run0 :=
  box30208_7_gram1_run0_eq

private def box30208_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_7_gram1_run0 0 0 3 9 (-97149689671430) false).map Grid.toRows)
private def box30208_7_gram1_left : Option (Grid 12) := box30208_7_gram1_leftRows.map Grid.ofRows
private theorem box30208_7_gram1_left_eq : splitChild? row30208Orientation.signs box30208_7_gram1_run0 0 0 3 9 (-97149689671430) false = box30208_7_gram1_left := by decide +kernel

private def box30208_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_7_gram1_run0 0 0 3 9 (-97149689671430) true).map Grid.toRows)
private def box30208_7_gram1_right : Option (Grid 12) := box30208_7_gram1_rightRows.map Grid.ofRows
private theorem box30208_7_gram1_right_eq : splitChild? row30208Orientation.signs box30208_7_gram1_run0 0 0 3 9 (-97149689671430) true = box30208_7_gram1_right := by decide +kernel

private def box30208_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_gram1_left.bind (run row30208Orientation.signs 15 0xba94b493a963b3a2ba62a6b1b691b6716130312032baa39731973296b391))).map Grid.toRows)
private def box30208_7_gram2_run0 : Option (Grid 12) := box30208_7_gram2_run0Rows.map Grid.ofRows
private theorem box30208_7_gram2_run0_eq : (box30208_7_gram1_left.bind (run row30208Orientation.signs 15 0xba94b493a963b3a2ba62a6b1b691b6716130312032baa39731973296b391)) = box30208_7_gram2_run0 := by decide +kernel

private theorem box30208_7_gram2_run : box30208_7_gram1_left.bind (run row30208Orientation.signs 15 0xba94b493a963b3a2ba62a6b1b691b6716130312032baa39731973296b391) = box30208_7_gram2_run0 :=
  box30208_7_gram2_run0_eq

def box30208_7_gram2 : Tree 12 := .close 15 0xba94b493a963b3a2ba62a6b1b691b6716130312032baa39731973296b391
private theorem box30208_7_gram2_checked : box30208_7_gram2.checkToFrom row30208Orientation.signs (fun _ => false) box30208_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box30208_7_gram2_run (by decide +kernel)

private def box30208_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_gram1_right.bind (run row30208Orientation.signs 32 0x10a550a2a0626021502121706120721071ba60a821b7a0b7a19772967251a041712071bab2a892a821b7a197619782a6b07240b1b071712072a821b7a69772967693))).map Grid.toRows)
private def box30208_7_gram3_run0 : Option (Grid 12) := box30208_7_gram3_run0Rows.map Grid.ofRows
private theorem box30208_7_gram3_run0_eq : (box30208_7_gram1_right.bind (run row30208Orientation.signs 32 0x10a550a2a0626021502121706120721071ba60a821b7a0b7a19772967251a041712071bab2a892a821b7a197619782a6b07240b1b071712072a821b7a69772967693)) = box30208_7_gram3_run0 := by decide +kernel

private def box30208_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_gram3_run0.bind (run row30208Orientation.signs 1 0x10a5))).map Grid.toRows)
private def box30208_7_gram3_run32 : Option (Grid 12) := box30208_7_gram3_run32Rows.map Grid.ofRows
private theorem box30208_7_gram3_run32_eq : (box30208_7_gram3_run0.bind (run row30208Orientation.signs 1 0x10a5)) = box30208_7_gram3_run32 := by decide +kernel

private theorem box30208_7_gram3_run : box30208_7_gram1_right.bind (run row30208Orientation.signs 33 0x10a550a2a0626021502121706120721071ba60a821b7a0b7a19772967251a041712071bab2a892a821b7a197619782a6b07240b1b071712072a821b7a69772967693) = box30208_7_gram3_run32 :=
  run_from_eq row30208Orientation.signs 32 1 0x10a550a2a0626021502121706120721071ba60a821b7a0b7a19772967251a041712071bab2a892a821b7a197619782a6b07240b1b071712072a821b7a69772967693 box30208_7_gram3_run0_eq (box30208_7_gram3_run32_eq)

def box30208_7_gram3 : Tree 12 := .close 33 0x10a550a2a0626021502121706120721071ba60a821b7a0b7a19772967251a041712071bab2a892a821b7a197619782a6b07240b1b071712072a821b7a69772967693
private theorem box30208_7_gram3_checked : box30208_7_gram3.checkToFrom row30208Orientation.signs (fun _ => false) box30208_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box30208_7_gram3_run (by decide +kernel)

def box30208_7_gram1 : Tree 12 := .split 18 0x718071baa186718661a4612021bab2a892a882a6a186b498a69798ba81b9a9b88194a984 3 9 (-97149689671430) box30208_7_gram2 box30208_7_gram3
private theorem box30208_7_gram1_checked : box30208_7_gram1.checkToFrom row30208Orientation.signs (fun _ => false) box30208_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30208_7_gram1_run box30208_7_gram1_left_eq box30208_7_gram1_right_eq box30208_7_gram2_checked box30208_7_gram3_checked

private def box30208_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_gram0_right.bind (run row30208Orientation.signs 9 0x7296928682a661a4a6877698a697a9879386))).map Grid.toRows)
private def box30208_7_gram4_run0 : Option (Grid 12) := box30208_7_gram4_run0Rows.map Grid.ofRows
private theorem box30208_7_gram4_run0_eq : (box30208_7_gram0_right.bind (run row30208Orientation.signs 9 0x7296928682a661a4a6877698a697a9879386)) = box30208_7_gram4_run0 := by decide +kernel

private theorem box30208_7_gram4_run : box30208_7_gram0_right.bind (run row30208Orientation.signs 9 0x7296928682a661a4a6877698a697a9879386) = box30208_7_gram4_run0 :=
  box30208_7_gram4_run0_eq

private def box30208_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_7_gram4_run0 0 0 3 9 (-74560027969534) false).map Grid.toRows)
private def box30208_7_gram4_left : Option (Grid 12) := box30208_7_gram4_leftRows.map Grid.ofRows
private theorem box30208_7_gram4_left_eq : splitChild? row30208Orientation.signs box30208_7_gram4_run0 0 0 3 9 (-74560027969534) false = box30208_7_gram4_left := by decide +kernel

private def box30208_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_7_gram4_run0 0 0 3 9 (-74560027969534) true).map Grid.toRows)
private def box30208_7_gram4_right : Option (Grid 12) := box30208_7_gram4_rightRows.map Grid.ofRows
private theorem box30208_7_gram4_right_eq : splitChild? row30208Orientation.signs box30208_7_gram4_run0 0 0 3 9 (-74560027969534) true = box30208_7_gram4_right := by decide +kernel

private def box30208_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_gram4_left.bind (run row30208Orientation.signs 4 0x61206032a3973296))).map Grid.toRows)
private def box30208_7_gram5_run0 : Option (Grid 12) := box30208_7_gram5_run0Rows.map Grid.ofRows
private theorem box30208_7_gram5_run0_eq : (box30208_7_gram4_left.bind (run row30208Orientation.signs 4 0x61206032a3973296)) = box30208_7_gram5_run0 := by decide +kernel

private theorem box30208_7_gram5_run : box30208_7_gram4_left.bind (run row30208Orientation.signs 4 0x61206032a3973296) = box30208_7_gram5_run0 :=
  box30208_7_gram5_run0_eq

private def box30208_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_7_gram5_run0 0 0 8 9 (159709665241770) false).map Grid.toRows)
private def box30208_7_gram5_left : Option (Grid 12) := box30208_7_gram5_leftRows.map Grid.ofRows
private theorem box30208_7_gram5_left_eq : splitChild? row30208Orientation.signs box30208_7_gram5_run0 0 0 8 9 (159709665241770) false = box30208_7_gram5_left := by decide +kernel

private def box30208_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_7_gram5_run0 0 0 8 9 (159709665241770) true).map Grid.toRows)
private def box30208_7_gram5_right : Option (Grid 12) := box30208_7_gram5_rightRows.map Grid.ofRows
private theorem box30208_7_gram5_right_eq : splitChild? row30208Orientation.signs box30208_7_gram5_run0 0 0 8 9 (159709665241770) true = box30208_7_gram5_right := by decide +kernel

private def box30208_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_gram5_left.bind (run row30208Orientation.signs 31 0x31a881a7a3977196319691a461a4a894a1648164a963a641613031b7319761a4a6b1b6917120612071ba21b7a697a1976197729676917120a9b872a8a894))).map Grid.toRows)
private def box30208_7_gram6_run0 : Option (Grid 12) := box30208_7_gram6_run0Rows.map Grid.ofRows
private theorem box30208_7_gram6_run0_eq : (box30208_7_gram5_left.bind (run row30208Orientation.signs 31 0x31a881a7a3977196319691a461a4a894a1648164a963a641613031b7319761a4a6b1b6917120612071ba21b7a697a1976197729676917120a9b872a8a894)) = box30208_7_gram6_run0 := by decide +kernel

private theorem box30208_7_gram6_run : box30208_7_gram5_left.bind (run row30208Orientation.signs 31 0x31a881a7a3977196319691a461a4a894a1648164a963a641613031b7319761a4a6b1b6917120612071ba21b7a697a1976197729676917120a9b872a8a894) = box30208_7_gram6_run0 :=
  box30208_7_gram6_run0_eq

def box30208_7_gram6 : Tree 12 := .close 31 0x31a881a7a3977196319691a461a4a894a1648164a963a641613031b7319761a4a6b1b6917120612071ba21b7a697a1976197729676917120a9b872a8a894
private theorem box30208_7_gram6_checked : box30208_7_gram6.checkToFrom row30208Orientation.signs (fun _ => false) box30208_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30208_7_gram6_run (by decide +kernel)

private def box30208_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_gram5_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_7_gram7_run0 : Option (Grid 12) := box30208_7_gram7_run0Rows.map Grid.ofRows
private theorem box30208_7_gram7_run0_eq : (box30208_7_gram5_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_7_gram7_run0 := by decide +kernel

private theorem box30208_7_gram7_run : box30208_7_gram5_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_7_gram7_run0 :=
  box30208_7_gram7_run0_eq

def box30208_7_gram7 : Tree 12 := .close 1 0x9083
private theorem box30208_7_gram7_checked : box30208_7_gram7.checkToFrom row30208Orientation.signs (fun _ => false) box30208_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30208_7_gram7_run (by decide +kernel)

def box30208_7_gram5 : Tree 12 := .split 4 0x61206032a3973296 8 9 (159709665241770) box30208_7_gram6 box30208_7_gram7
private theorem box30208_7_gram5_checked : box30208_7_gram5.checkToFrom row30208Orientation.signs (fun _ => false) box30208_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box30208_7_gram5_run box30208_7_gram5_left_eq box30208_7_gram5_right_eq box30208_7_gram6_checked box30208_7_gram7_checked

private def box30208_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_gram4_right.bind (run row30208Orientation.signs 32 0xa062a0525071752160215021217072307120721071ba21b7b2a7a69732a67296329692869376a1647693a06375a1ba71a0717251a6417120612071baa197608782a67296937661a47693a6b1b691725171206120b6a872a821b7a69760877296937661a4a6937693))).map Grid.toRows)
private def box30208_7_gram8_run0 : Option (Grid 12) := box30208_7_gram8_run0Rows.map Grid.ofRows
private theorem box30208_7_gram8_run0_eq : (box30208_7_gram4_right.bind (run row30208Orientation.signs 32 0xa062a0525071752160215021217072307120721071ba21b7b2a7a69732a67296329692869376a1647693a06375a1ba71a0717251a6417120612071baa197608782a67296937661a47693a6b1b691725171206120b6a872a821b7a69760877296937661a4a6937693)) = box30208_7_gram8_run0 := by decide +kernel

private def box30208_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_7_gram8_run0.bind (run row30208Orientation.signs 20 0xa062a0525071752160215021217072307120721071ba21b7b2a7a69732a67296329692869376a164))).map Grid.toRows)
private def box30208_7_gram8_run32 : Option (Grid 12) := box30208_7_gram8_run32Rows.map Grid.ofRows
private theorem box30208_7_gram8_run32_eq : (box30208_7_gram8_run0.bind (run row30208Orientation.signs 20 0xa062a0525071752160215021217072307120721071ba21b7b2a7a69732a67296329692869376a164)) = box30208_7_gram8_run32 := by decide +kernel

private theorem box30208_7_gram8_run : box30208_7_gram4_right.bind (run row30208Orientation.signs 52 0xa062a0525071752160215021217072307120721071ba21b7b2a7a69732a67296329692869376a1647693a06375a1ba71a0717251a6417120612071baa197608782a67296937661a47693a6b1b691725171206120b6a872a821b7a69760877296937661a4a6937693) = box30208_7_gram8_run32 :=
  run_from_eq row30208Orientation.signs 32 20 0xa062a0525071752160215021217072307120721071ba21b7b2a7a69732a67296329692869376a1647693a06375a1ba71a0717251a6417120612071baa197608782a67296937661a47693a6b1b691725171206120b6a872a821b7a69760877296937661a4a6937693 box30208_7_gram8_run0_eq (box30208_7_gram8_run32_eq)

def box30208_7_gram8 : Tree 12 := .close 52 0xa062a0525071752160215021217072307120721071ba21b7b2a7a69732a67296329692869376a1647693a06375a1ba71a0717251a6417120612071baa197608782a67296937661a47693a6b1b691725171206120b6a872a821b7a69760877296937661a4a6937693
private theorem box30208_7_gram8_checked : box30208_7_gram8.checkToFrom row30208Orientation.signs (fun _ => false) box30208_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box30208_7_gram8_run (by decide +kernel)

def box30208_7_gram4 : Tree 12 := .split 9 0x7296928682a661a4a6877698a697a9879386 3 9 (-74560027969534) box30208_7_gram5 box30208_7_gram8
private theorem box30208_7_gram4_checked : box30208_7_gram4.checkToFrom row30208Orientation.signs (fun _ => false) box30208_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30208_7_gram4_run box30208_7_gram4_left_eq box30208_7_gram4_right_eq box30208_7_gram5_checked box30208_7_gram8_checked

def box30208_7_gram0 : Tree 12 := .split 41 0x82b571b5b2a582a5612071ba85b7ba876087a1b5a6837683b073807393b187ba85ba75ba21ba75a885b7a3b7ba87a38771a587ba75baa1b575a8b3a885b7a3b7ba8787ba75a8b3a8a9b785b7ba87619487b3 8 9 (121347812823664) box30208_7_gram1 box30208_7_gram4
private theorem box30208_7_gram0_checked : box30208_7_gram0.checkToFrom row30208Orientation.signs (fun _ => false) box30208_7_start = true :=
  Tree.checkToFrom_split_eq box30208_7_gram0_run box30208_7_gram0_left_eq box30208_7_gram0_right_eq box30208_7_gram1_checked box30208_7_gram4_checked

def box30208_7 : CoherenceTree 12 := .box box30208_7_gram0

theorem box30208_7_checked : box30208_7.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30208Pattern) (s := row30208Orientation.signs) (cuts := row30208Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30208_7_gram0)
    box30208_7_start_eq box30208_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
