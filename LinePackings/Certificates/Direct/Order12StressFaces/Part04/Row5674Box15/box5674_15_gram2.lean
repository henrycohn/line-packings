module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.Bounds

/-! # Gram checks for row 5674 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_15_gram2_run : box5674_15_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram1_left

private def box5674_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram1_left 0 0 3 9 (-130443187753286) false).map Grid.toRows)
private def box5674_15_gram2_left : Option (Grid 12) := box5674_15_gram2_leftRows.map Grid.ofRows
private theorem box5674_15_gram2_left_eq : splitChild? row5674Orientation.signs box5674_15_gram1_left 0 0 3 9 (-130443187753286) false = box5674_15_gram2_left := by decide +kernel

private def box5674_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram1_left 0 0 3 9 (-130443187753286) true).map Grid.toRows)
private def box5674_15_gram2_right : Option (Grid 12) := box5674_15_gram2_rightRows.map Grid.ofRows
private theorem box5674_15_gram2_right_eq : splitChild? row5674Orientation.signs box5674_15_gram1_left 0 0 3 9 (-130443187753286) true = box5674_15_gram2_right := by decide +kernel

private theorem box5674_15_gram3_run : box5674_15_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram2_left

private def box5674_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram2_left 0 0 7 9 (-164743236225480) false).map Grid.toRows)
private def box5674_15_gram3_left : Option (Grid 12) := box5674_15_gram3_leftRows.map Grid.ofRows
private theorem box5674_15_gram3_left_eq : splitChild? row5674Orientation.signs box5674_15_gram2_left 0 0 7 9 (-164743236225480) false = box5674_15_gram3_left := by decide +kernel

private def box5674_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram2_left 0 0 7 9 (-164743236225480) true).map Grid.toRows)
private def box5674_15_gram3_right : Option (Grid 12) := box5674_15_gram3_rightRows.map Grid.ofRows
private theorem box5674_15_gram3_right_eq : splitChild? row5674Orientation.signs box5674_15_gram2_left 0 0 7 9 (-164743236225480) true = box5674_15_gram3_right := by decide +kernel

private def box5674_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram3_left.bind (run row5674Orientation.signs 1 0x7394))).map Grid.toRows)
private def box5674_15_gram4_run0 : Option (Grid 12) := box5674_15_gram4_run0Rows.map Grid.ofRows
private theorem box5674_15_gram4_run0_eq : (box5674_15_gram3_left.bind (run row5674Orientation.signs 1 0x7394)) = box5674_15_gram4_run0 := by decide +kernel

private theorem box5674_15_gram4_run : box5674_15_gram3_left.bind (run row5674Orientation.signs 1 0x7394) = box5674_15_gram4_run0 :=
  box5674_15_gram4_run0_eq

def box5674_15_gram4 : Tree 12 := .close 1 0x7394
private theorem box5674_15_gram4_checked : box5674_15_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram4_run (by decide +kernel)

private def box5674_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram3_right.bind (run row5674Orientation.signs 1 0x7263))).map Grid.toRows)
private def box5674_15_gram5_run0 : Option (Grid 12) := box5674_15_gram5_run0Rows.map Grid.ofRows
private theorem box5674_15_gram5_run0_eq : (box5674_15_gram3_right.bind (run row5674Orientation.signs 1 0x7263)) = box5674_15_gram5_run0 := by decide +kernel

private theorem box5674_15_gram5_run : box5674_15_gram3_right.bind (run row5674Orientation.signs 1 0x7263) = box5674_15_gram5_run0 :=
  box5674_15_gram5_run0_eq

private def box5674_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram5_run0 0 0 1 9 (69752964774495) false).map Grid.toRows)
private def box5674_15_gram5_left : Option (Grid 12) := box5674_15_gram5_leftRows.map Grid.ofRows
private theorem box5674_15_gram5_left_eq : splitChild? row5674Orientation.signs box5674_15_gram5_run0 0 0 1 9 (69752964774495) false = box5674_15_gram5_left := by decide +kernel

private def box5674_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram5_run0 0 0 1 9 (69752964774495) true).map Grid.toRows)
private def box5674_15_gram5_right : Option (Grid 12) := box5674_15_gram5_rightRows.map Grid.ofRows
private theorem box5674_15_gram5_right_eq : splitChild? row5674Orientation.signs box5674_15_gram5_run0 0 0 1 9 (69752964774495) true = box5674_15_gram5_right := by decide +kernel

private theorem box5674_15_gram6_run : box5674_15_gram5_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram5_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram5_left

private def box5674_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram5_left 0 0 3 9 (-170071022701363) false).map Grid.toRows)
private def box5674_15_gram6_left : Option (Grid 12) := box5674_15_gram6_leftRows.map Grid.ofRows
private theorem box5674_15_gram6_left_eq : splitChild? row5674Orientation.signs box5674_15_gram5_left 0 0 3 9 (-170071022701363) false = box5674_15_gram6_left := by decide +kernel

private def box5674_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram5_left 0 0 3 9 (-170071022701363) true).map Grid.toRows)
private def box5674_15_gram6_right : Option (Grid 12) := box5674_15_gram6_rightRows.map Grid.ofRows
private theorem box5674_15_gram6_right_eq : splitChild? row5674Orientation.signs box5674_15_gram5_left 0 0 3 9 (-170071022701363) true = box5674_15_gram6_right := by decide +kernel

private def box5674_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram6_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_15_gram7_run0 : Option (Grid 12) := box5674_15_gram7_run0Rows.map Grid.ofRows
private theorem box5674_15_gram7_run0_eq : (box5674_15_gram6_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_15_gram7_run0 := by decide +kernel

private theorem box5674_15_gram7_run : box5674_15_gram6_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_15_gram7_run0 :=
  box5674_15_gram7_run0_eq

def box5674_15_gram7 : Tree 12 := .close 1 0x9031
private theorem box5674_15_gram7_checked : box5674_15_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram7_run (by decide +kernel)

private def box5674_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram6_right.bind (run row5674Orientation.signs 8 0xb396b932b396b932b396b932b396b932b2939063))).map Grid.toRows)
private def box5674_15_gram8_run0 : Option (Grid 12) := box5674_15_gram8_run0Rows.map Grid.ofRows
private theorem box5674_15_gram8_run0_eq : (box5674_15_gram6_right.bind (run row5674Orientation.signs 8 0xb396b932b396b932b396b932b396b932b2939063)) = box5674_15_gram8_run0 := by decide +kernel

private def box5674_15_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram8_run0.bind (run row5674Orientation.signs 2 0xb396b932))).map Grid.toRows)
private def box5674_15_gram8_run8 : Option (Grid 12) := box5674_15_gram8_run8Rows.map Grid.ofRows
private theorem box5674_15_gram8_run8_eq : (box5674_15_gram8_run0.bind (run row5674Orientation.signs 2 0xb396b932)) = box5674_15_gram8_run8 := by decide +kernel

private theorem box5674_15_gram8_run : box5674_15_gram6_right.bind (run row5674Orientation.signs 10 0xb396b932b396b932b396b932b396b932b2939063) = box5674_15_gram8_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xb396b932b396b932b396b932b396b932b2939063 box5674_15_gram8_run0_eq (box5674_15_gram8_run8_eq)

private def box5674_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram8_run8 0 0 7 9 (-142265425513501) false).map Grid.toRows)
private def box5674_15_gram8_left : Option (Grid 12) := box5674_15_gram8_leftRows.map Grid.ofRows
private theorem box5674_15_gram8_left_eq : splitChild? row5674Orientation.signs box5674_15_gram8_run8 0 0 7 9 (-142265425513501) false = box5674_15_gram8_left := by decide +kernel

private def box5674_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram8_run8 0 0 7 9 (-142265425513501) true).map Grid.toRows)
private def box5674_15_gram8_right : Option (Grid 12) := box5674_15_gram8_rightRows.map Grid.ofRows
private theorem box5674_15_gram8_right_eq : splitChild? row5674Orientation.signs box5674_15_gram8_run8 0 0 7 9 (-142265425513501) true = box5674_15_gram8_right := by decide +kernel

private def box5674_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram8_left.bind (run row5674Orientation.signs 6 0xa06398a783a7a897a697a397))).map Grid.toRows)
private def box5674_15_gram9_run0 : Option (Grid 12) := box5674_15_gram9_run0Rows.map Grid.ofRows
private theorem box5674_15_gram9_run0_eq : (box5674_15_gram8_left.bind (run row5674Orientation.signs 6 0xa06398a783a7a897a697a397)) = box5674_15_gram9_run0 := by decide +kernel

private theorem box5674_15_gram9_run : box5674_15_gram8_left.bind (run row5674Orientation.signs 6 0xa06398a783a7a897a697a397) = box5674_15_gram9_run0 :=
  box5674_15_gram9_run0_eq

private def box5674_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram9_run0 0 0 1 9 (49814668364048) false).map Grid.toRows)
private def box5674_15_gram9_left : Option (Grid 12) := box5674_15_gram9_leftRows.map Grid.ofRows
private theorem box5674_15_gram9_left_eq : splitChild? row5674Orientation.signs box5674_15_gram9_run0 0 0 1 9 (49814668364048) false = box5674_15_gram9_left := by decide +kernel

private def box5674_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram9_run0 0 0 1 9 (49814668364048) true).map Grid.toRows)
private def box5674_15_gram9_right : Option (Grid 12) := box5674_15_gram9_rightRows.map Grid.ofRows
private theorem box5674_15_gram9_right_eq : splitChild? row5674Orientation.signs box5674_15_gram9_run0 0 0 1 9 (49814668364048) true = box5674_15_gram9_right := by decide +kernel

private def box5674_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram9_left.bind (run row5674Orientation.signs 6 0x809180414031819443914091))).map Grid.toRows)
private def box5674_15_gram10_run0 : Option (Grid 12) := box5674_15_gram10_run0Rows.map Grid.ofRows
private theorem box5674_15_gram10_run0_eq : (box5674_15_gram9_left.bind (run row5674Orientation.signs 6 0x809180414031819443914091)) = box5674_15_gram10_run0 := by decide +kernel

private theorem box5674_15_gram10_run : box5674_15_gram9_left.bind (run row5674Orientation.signs 6 0x809180414031819443914091) = box5674_15_gram10_run0 :=
  box5674_15_gram10_run0_eq

private def box5674_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram10_run0 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5674_15_gram10_left : Option (Grid 12) := box5674_15_gram10_leftRows.map Grid.ofRows
private theorem box5674_15_gram10_left_eq : splitChild? row5674Orientation.signs box5674_15_gram10_run0 0 0 3 9 (-150257105227325) false = box5674_15_gram10_left := by decide +kernel

private def box5674_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram10_run0 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5674_15_gram10_right : Option (Grid 12) := box5674_15_gram10_rightRows.map Grid.ofRows
private theorem box5674_15_gram10_right_eq : splitChild? row5674Orientation.signs box5674_15_gram10_run0 0 0 3 9 (-150257105227325) true = box5674_15_gram10_right := by decide +kernel

private def box5674_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram10_left.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430b396b062b932b291b184b430b0a6b396b062b93260323210a6934091326140312190a397a097b293a193906343919031))).map Grid.toRows)
private def box5674_15_gram11_run0 : Option (Grid 12) := box5674_15_gram11_run0Rows.map Grid.ofRows
private theorem box5674_15_gram11_run0_eq : (box5674_15_gram10_left.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430b396b062b932b291b184b430b0a6b396b062b93260323210a6934091326140312190a397a097b293a193906343919031)) = box5674_15_gram11_run0 := by decide +kernel

private def box5674_15_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram11_run0.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430b396b062b932b291b184b430b0a6b396b062b93260323210a693409132614031))).map Grid.toRows)
private def box5674_15_gram11_run8 : Option (Grid 12) := box5674_15_gram11_run8Rows.map Grid.ofRows
private theorem box5674_15_gram11_run8_eq : (box5674_15_gram11_run0.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430b396b062b932b291b184b430b0a6b396b062b93260323210a693409132614031)) = box5674_15_gram11_run8 := by decide +kernel

private def box5674_15_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram11_run8.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430b396b062b932b291b184b430b0a6b396))).map Grid.toRows)
private def box5674_15_gram11_run16 : Option (Grid 12) := box5674_15_gram11_run16Rows.map Grid.ofRows
private theorem box5674_15_gram11_run16_eq : (box5674_15_gram11_run8.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430b396b062b932b291b184b430b0a6b396)) = box5674_15_gram11_run16 := by decide +kernel

private def box5674_15_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram11_run16.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430))).map Grid.toRows)
private def box5674_15_gram11_run24 : Option (Grid 12) := box5674_15_gram11_run24Rows.map Grid.ofRows
private theorem box5674_15_gram11_run24_eq : (box5674_15_gram11_run16.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430)) = box5674_15_gram11_run24 := by decide +kernel

private def box5674_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram11_run24.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b430))).map Grid.toRows)
private def box5674_15_gram11_run32 : Option (Grid 12) := box5674_15_gram11_run32Rows.map Grid.ofRows
private theorem box5674_15_gram11_run32_eq : (box5674_15_gram11_run24.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b430)) = box5674_15_gram11_run32 := by decide +kernel

private def box5674_15_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram11_run32.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b92121303210))).map Grid.toRows)
private def box5674_15_gram11_run40 : Option (Grid 12) := box5674_15_gram11_run40Rows.map Grid.ofRows
private theorem box5674_15_gram11_run40_eq : (box5674_15_gram11_run32.bind (run row5674Orientation.signs 8 0xba32ba91a291b261b231b92121303210)) = box5674_15_gram11_run40 := by decide +kernel

private theorem box5674_15_gram11_run : box5674_15_gram10_left.bind (run row5674Orientation.signs 48 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430b396b062b932b291b184b430b0a6b396b062b93260323210a6934091326140312190a397a097b293a193906343919031) = box5674_15_gram11_run40 :=
  run_from_eq row5674Orientation.signs 8 40 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430b396b062b932b291b184b430b0a6b396b062b93260323210a6934091326140312190a397a097b293a193906343919031 box5674_15_gram11_run0_eq (run_from_eq row5674Orientation.signs 8 32 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430b396b062b932b291b184b430b0a6b396b062b93260323210a693409132614031 box5674_15_gram11_run8_eq (run_from_eq row5674Orientation.signs 8 24 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430b396b062b932b291b184b430b0a6b396 box5674_15_gram11_run16_eq (run_from_eq row5674Orientation.signs 8 16 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430 box5674_15_gram11_run24_eq (run_from_eq row5674Orientation.signs 8 8 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b430 box5674_15_gram11_run32_eq (box5674_15_gram11_run40_eq)))))

def box5674_15_gram11 : Tree 12 := .close 48 0xba32ba91a291b261b231b9212130321021b6a295b184a1b3b430b031b184b43095b8b396b162b062b932b291b184b430b396b062b932b291b184b430b0a6b396b062b93260323210a6934091326140312190a397a097b293a193906343919031
private theorem box5674_15_gram11_checked : box5674_15_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram11_run (by decide +kernel)

private def box5674_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram10_right.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b2a3ba93b93292619870213095b8a397b3963296a295b293a2939063b93280319870))).map Grid.toRows)
private def box5674_15_gram12_run0 : Option (Grid 12) := box5674_15_gram12_run0Rows.map Grid.ofRows
private theorem box5674_15_gram12_run0_eq : (box5674_15_gram10_right.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b2a3ba93b93292619870213095b8a397b3963296a295b293a2939063b93280319870)) = box5674_15_gram12_run0 := by decide +kernel

private def box5674_15_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram12_run0.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b2a3ba93b93292619870213095b8a397b396))).map Grid.toRows)
private def box5674_15_gram12_run8 : Option (Grid 12) := box5674_15_gram12_run8Rows.map Grid.ofRows
private theorem box5674_15_gram12_run8_eq : (box5674_15_gram12_run0.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b2a3ba93b93292619870213095b8a397b396)) = box5674_15_gram12_run8 := by decide +kernel

private def box5674_15_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram12_run8.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b2a3))).map Grid.toRows)
private def box5674_15_gram12_run16 : Option (Grid 12) := box5674_15_gram12_run16Rows.map Grid.ofRows
private theorem box5674_15_gram12_run16_eq : (box5674_15_gram12_run8.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b2a3)) = box5674_15_gram12_run16 := by decide +kernel

private def box5674_15_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram12_run16.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b9329261))).map Grid.toRows)
private def box5674_15_gram12_run24 : Option (Grid 12) := box5674_15_gram12_run24Rows.map Grid.ofRows
private theorem box5674_15_gram12_run24_eq : (box5674_15_gram12_run16.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b9329261)) = box5674_15_gram12_run24 := by decide +kernel

private def box5674_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram12_run24.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210))).map Grid.toRows)
private def box5674_15_gram12_run32 : Option (Grid 12) := box5674_15_gram12_run32Rows.map Grid.ofRows
private theorem box5674_15_gram12_run32_eq : (box5674_15_gram12_run24.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210)) = box5674_15_gram12_run32 := by decide +kernel

private def box5674_15_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram12_run32.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295))).map Grid.toRows)
private def box5674_15_gram12_run40 : Option (Grid 12) := box5674_15_gram12_run40Rows.map Grid.ofRows
private theorem box5674_15_gram12_run40_eq : (box5674_15_gram12_run32.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295)) = box5674_15_gram12_run40 := by decide +kernel

private def box5674_15_gram12_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram12_run40.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2))).map Grid.toRows)
private def box5674_15_gram12_run48 : Option (Grid 12) := box5674_15_gram12_run48Rows.map Grid.ofRows
private theorem box5674_15_gram12_run48_eq : (box5674_15_gram12_run40.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2)) = box5674_15_gram12_run48 := by decide +kernel

private def box5674_15_gram12_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram12_run48.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2))).map Grid.toRows)
private def box5674_15_gram12_run56 : Option (Grid 12) := box5674_15_gram12_run56Rows.map Grid.ofRows
private theorem box5674_15_gram12_run56_eq : (box5674_15_gram12_run48.bind (run row5674Orientation.signs 8 0x321021b63296b2a592a5b184a2b3b2a3b3a2)) = box5674_15_gram12_run56 := by decide +kernel

private def box5674_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram12_run56.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_15_gram12_run64 : Option (Grid 12) := box5674_15_gram12_run64Rows.map Grid.ofRows
private theorem box5674_15_gram12_run64_eq : (box5674_15_gram12_run56.bind (run row5674Orientation.signs 1 0x3210)) = box5674_15_gram12_run64 := by decide +kernel

private theorem box5674_15_gram12_run : box5674_15_gram10_right.bind (run row5674Orientation.signs 65 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b2a3ba93b93292619870213095b8a397b3963296a295b293a2939063b93280319870) = box5674_15_gram12_run64 :=
  run_from_eq row5674Orientation.signs 8 57 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b2a3ba93b93292619870213095b8a397b3963296a295b293a2939063b93280319870 box5674_15_gram12_run0_eq (run_from_eq row5674Orientation.signs 8 49 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b2a3ba93b93292619870213095b8a397b396 box5674_15_gram12_run8_eq (run_from_eq row5674Orientation.signs 8 41 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b2a3 box5674_15_gram12_run16_eq (run_from_eq row5674Orientation.signs 8 33 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b9329261 box5674_15_gram12_run24_eq (run_from_eq row5674Orientation.signs 8 25 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210 box5674_15_gram12_run32_eq (run_from_eq row5674Orientation.signs 8 17 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295 box5674_15_gram12_run40_eq (run_from_eq row5674Orientation.signs 8 9 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2 box5674_15_gram12_run48_eq (run_from_eq row5674Orientation.signs 8 1 0x321021b63296b2a592a5b184a2b3b2a3b3a2 box5674_15_gram12_run56_eq (box5674_15_gram12_run64_eq))))))))

def box5674_15_gram12 : Tree 12 := .close 65 0x321021b63296b2a592a5b184a2b3b2a3b3a2ba32b4303210a295a2b3b2a3ba9395a2b3a2b062b9326032213032103296a295a2b3b2a3ba9395a2b932926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b2a3ba93b93292619870213095b8a397b3963296a295b293a2939063b93280319870
private theorem box5674_15_gram12_checked : box5674_15_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram12_run (by decide +kernel)

def box5674_15_gram10 : Tree 12 := .split 6 0x809180414031819443914091 3 9 (-150257105227325) box5674_15_gram11 box5674_15_gram12
private theorem box5674_15_gram10_checked : box5674_15_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram10_run box5674_15_gram10_left_eq box5674_15_gram10_right_eq box5674_15_gram11_checked box5674_15_gram12_checked

private def box5674_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram9_right.bind (run row5674Orientation.signs 7 0xa29595b898708041403180434391))).map Grid.toRows)
private def box5674_15_gram13_run0 : Option (Grid 12) := box5674_15_gram13_run0Rows.map Grid.ofRows
private theorem box5674_15_gram13_run0_eq : (box5674_15_gram9_right.bind (run row5674Orientation.signs 7 0xa29595b898708041403180434391)) = box5674_15_gram13_run0 := by decide +kernel

private theorem box5674_15_gram13_run : box5674_15_gram9_right.bind (run row5674Orientation.signs 7 0xa29595b898708041403180434391) = box5674_15_gram13_run0 :=
  box5674_15_gram13_run0_eq

private def box5674_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram13_run0 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5674_15_gram13_left : Option (Grid 12) := box5674_15_gram13_leftRows.map Grid.ofRows
private theorem box5674_15_gram13_left_eq : splitChild? row5674Orientation.signs box5674_15_gram13_run0 0 0 3 9 (-150257105227325) false = box5674_15_gram13_left := by decide +kernel

private def box5674_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram13_run0 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5674_15_gram13_right : Option (Grid 12) := box5674_15_gram13_rightRows.map Grid.ofRows
private theorem box5674_15_gram13_right_eq : splitChild? row5674Orientation.signs box5674_15_gram13_run0 0 0 3 9 (-150257105227325) true = box5674_15_gram13_right := by decide +kernel

private def box5674_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram13_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_15_gram14_run0 : Option (Grid 12) := box5674_15_gram14_run0Rows.map Grid.ofRows
private theorem box5674_15_gram14_run0_eq : (box5674_15_gram13_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_15_gram14_run0 := by decide +kernel

private theorem box5674_15_gram14_run : box5674_15_gram13_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_15_gram14_run0 :=
  box5674_15_gram14_run0_eq

def box5674_15_gram14 : Tree 12 := .close 1 0x9031
private theorem box5674_15_gram14_checked : box5674_15_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram14_run (by decide +kernel)

private def box5674_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram13_right.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a2938043b932213095b883a7a397b3963296b293b932))).map Grid.toRows)
private def box5674_15_gram15_run0 : Option (Grid 12) := box5674_15_gram15_run0Rows.map Grid.ofRows
private theorem box5674_15_gram15_run0_eq : (box5674_15_gram13_right.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a2938043b932213095b883a7a397b3963296b293b932)) = box5674_15_gram15_run0 := by decide +kernel

private def box5674_15_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram15_run0.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a2938043b932))).map Grid.toRows)
private def box5674_15_gram15_run8 : Option (Grid 12) := box5674_15_gram15_run8Rows.map Grid.ofRows
private theorem box5674_15_gram15_run8_eq : (box5674_15_gram15_run0.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a2938043b932)) = box5674_15_gram15_run8 := by decide +kernel

private def box5674_15_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram15_run8.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210))).map Grid.toRows)
private def box5674_15_gram15_run16 : Option (Grid 12) := box5674_15_gram15_run16Rows.map Grid.ofRows
private theorem box5674_15_gram15_run16_eq : (box5674_15_gram15_run8.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210)) = box5674_15_gram15_run16 := by decide +kernel

private def box5674_15_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram15_run16.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3))).map Grid.toRows)
private def box5674_15_gram15_run24 : Option (Grid 12) := box5674_15_gram15_run24Rows.map Grid.ofRows
private theorem box5674_15_gram15_run24_eq : (box5674_15_gram15_run16.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3)) = box5674_15_gram15_run24 := by decide +kernel

private def box5674_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram15_run24.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062))).map Grid.toRows)
private def box5674_15_gram15_run32 : Option (Grid 12) := box5674_15_gram15_run32Rows.map Grid.ofRows
private theorem box5674_15_gram15_run32_eq : (box5674_15_gram15_run24.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062)) = box5674_15_gram15_run32 := by decide +kernel

private def box5674_15_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram15_run32.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a295))).map Grid.toRows)
private def box5674_15_gram15_run40 : Option (Grid 12) := box5674_15_gram15_run40Rows.map Grid.ofRows
private theorem box5674_15_gram15_run40_eq : (box5674_15_gram15_run32.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a295)) = box5674_15_gram15_run40 := by decide +kernel

private def box5674_15_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram15_run40.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062))).map Grid.toRows)
private def box5674_15_gram15_run48 : Option (Grid 12) := box5674_15_gram15_run48Rows.map Grid.ofRows
private theorem box5674_15_gram15_run48_eq : (box5674_15_gram15_run40.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062)) = box5674_15_gram15_run48 := by decide +kernel

private def box5674_15_gram15_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram15_run48.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184))).map Grid.toRows)
private def box5674_15_gram15_run56 : Option (Grid 12) := box5674_15_gram15_run56Rows.map Grid.ofRows
private theorem box5674_15_gram15_run56_eq : (box5674_15_gram15_run48.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184)) = box5674_15_gram15_run56 := by decide +kernel

private def box5674_15_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram15_run56.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062))).map Grid.toRows)
private def box5674_15_gram15_run64 : Option (Grid 12) := box5674_15_gram15_run64Rows.map Grid.ofRows
private theorem box5674_15_gram15_run64_eq : (box5674_15_gram15_run56.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062)) = box5674_15_gram15_run64 := by decide +kernel

private def box5674_15_gram15_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram15_run64.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295))).map Grid.toRows)
private def box5674_15_gram15_run72 : Option (Grid 12) := box5674_15_gram15_run72Rows.map Grid.ofRows
private theorem box5674_15_gram15_run72_eq : (box5674_15_gram15_run64.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295)) = box5674_15_gram15_run72 := by decide +kernel

private def box5674_15_gram15_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram15_run72.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2))).map Grid.toRows)
private def box5674_15_gram15_run80 : Option (Grid 12) := box5674_15_gram15_run80Rows.map Grid.ofRows
private theorem box5674_15_gram15_run80_eq : (box5674_15_gram15_run72.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a37293a3b295a2b3a2)) = box5674_15_gram15_run80 := by decide +kernel

private def box5674_15_gram15_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram15_run80.bind (run row5674Orientation.signs 1 0x72a9))).map Grid.toRows)
private def box5674_15_gram15_run88 : Option (Grid 12) := box5674_15_gram15_run88Rows.map Grid.ofRows
private theorem box5674_15_gram15_run88_eq : (box5674_15_gram15_run80.bind (run row5674Orientation.signs 1 0x72a9)) = box5674_15_gram15_run88 := by decide +kernel

private theorem box5674_15_gram15_run : box5674_15_gram13_right.bind (run row5674Orientation.signs 89 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a2938043b932213095b883a7a397b3963296b293b932) = box5674_15_gram15_run88 :=
  run_from_eq row5674Orientation.signs 8 81 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a2938043b932213095b883a7a397b3963296b293b932 box5674_15_gram15_run0_eq (run_from_eq row5674Orientation.signs 8 73 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a2938043b932 box5674_15_gram15_run8_eq (run_from_eq row5674Orientation.signs 8 65 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210 box5674_15_gram15_run16_eq (run_from_eq row5674Orientation.signs 8 57 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3 box5674_15_gram15_run24_eq (run_from_eq row5674Orientation.signs 8 49 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062 box5674_15_gram15_run32_eq (run_from_eq row5674Orientation.signs 8 41 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a295 box5674_15_gram15_run40_eq (run_from_eq row5674Orientation.signs 8 33 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062 box5674_15_gram15_run48_eq (run_from_eq row5674Orientation.signs 8 25 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184 box5674_15_gram15_run56_eq (run_from_eq row5674Orientation.signs 8 17 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062 box5674_15_gram15_run64_eq (run_from_eq row5674Orientation.signs 8 9 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295 box5674_15_gram15_run72_eq (run_from_eq row5674Orientation.signs 8 1 0x72a992a5a295a2b3b2a37293a3b295a2b3a2 box5674_15_gram15_run80_eq (box5674_15_gram15_run88_eq)))))))))))

def box5674_15_gram15 : Tree 12 := .close 89 0x72a992a5a295a2b3b2a37293a3b295a2b3a2ba32b261b130213092b6329692a5a295b184a2b3b9a3b2a3ba9395a2b3a2b062b932b031b430321092b6a2958194b184a2b3b9a3b2a3ba9395a2b3a2b162b062b93260329870b43021303210b396a2958194a2b3b9a3b2a3ba93906395a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a2938043b932213095b883a7a397b3963296b293b932
private theorem box5674_15_gram15_checked : box5674_15_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram15_run (by decide +kernel)

def box5674_15_gram13 : Tree 12 := .split 7 0xa29595b898708041403180434391 3 9 (-150257105227325) box5674_15_gram14 box5674_15_gram15
private theorem box5674_15_gram13_checked : box5674_15_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram13_run box5674_15_gram13_left_eq box5674_15_gram13_right_eq box5674_15_gram14_checked box5674_15_gram15_checked

def box5674_15_gram9 : Tree 12 := .split 6 0xa06398a783a7a897a697a397 1 9 (49814668364048) box5674_15_gram10 box5674_15_gram13
private theorem box5674_15_gram9_checked : box5674_15_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram9_run box5674_15_gram9_left_eq box5674_15_gram9_right_eq box5674_15_gram10_checked box5674_15_gram13_checked

private def box5674_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram8_right.bind (run row5674Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5674_15_gram16_run0 : Option (Grid 12) := box5674_15_gram16_run0Rows.map Grid.ofRows
private theorem box5674_15_gram16_run0_eq : (box5674_15_gram8_right.bind (run row5674Orientation.signs 4 0xa063a697a3977693)) = box5674_15_gram16_run0 := by decide +kernel

private theorem box5674_15_gram16_run : box5674_15_gram8_right.bind (run row5674Orientation.signs 4 0xa063a697a3977693) = box5674_15_gram16_run0 :=
  box5674_15_gram16_run0_eq

private def box5674_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram16_run0 0 0 1 9 (49814668364048) false).map Grid.toRows)
private def box5674_15_gram16_left : Option (Grid 12) := box5674_15_gram16_leftRows.map Grid.ofRows
private theorem box5674_15_gram16_left_eq : splitChild? row5674Orientation.signs box5674_15_gram16_run0 0 0 1 9 (49814668364048) false = box5674_15_gram16_left := by decide +kernel

private def box5674_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram16_run0 0 0 1 9 (49814668364048) true).map Grid.toRows)
private def box5674_15_gram16_right : Option (Grid 12) := box5674_15_gram16_rightRows.map Grid.ofRows
private theorem box5674_15_gram16_right_eq : splitChild? row5674Orientation.signs box5674_15_gram16_run0 0 0 1 9 (49814668364048) true = box5674_15_gram16_right := by decide +kernel

private def box5674_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram16_left.bind (run row5674Orientation.signs 3 0x804140314391))).map Grid.toRows)
private def box5674_15_gram17_run0 : Option (Grid 12) := box5674_15_gram17_run0Rows.map Grid.ofRows
private theorem box5674_15_gram17_run0_eq : (box5674_15_gram16_left.bind (run row5674Orientation.signs 3 0x804140314391)) = box5674_15_gram17_run0 := by decide +kernel

private theorem box5674_15_gram17_run : box5674_15_gram16_left.bind (run row5674Orientation.signs 3 0x804140314391) = box5674_15_gram17_run0 :=
  box5674_15_gram17_run0_eq

private def box5674_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram17_run0 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5674_15_gram17_left : Option (Grid 12) := box5674_15_gram17_leftRows.map Grid.ofRows
private theorem box5674_15_gram17_left_eq : splitChild? row5674Orientation.signs box5674_15_gram17_run0 0 0 3 9 (-150257105227325) false = box5674_15_gram17_left := by decide +kernel

private def box5674_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram17_run0 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5674_15_gram17_right : Option (Grid 12) := box5674_15_gram17_rightRows.map Grid.ofRows
private theorem box5674_15_gram17_right_eq : splitChild? row5674Orientation.signs box5674_15_gram17_run0 0 0 3 9 (-150257105227325) true = box5674_15_gram17_right := by decide +kernel

private def box5674_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram17_left.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263b0625062b93260323210b39640913261804140312190987051a9a697a397a0977693b293a19390638043b93243919031))).map Grid.toRows)
private def box5674_15_gram18_run0 : Option (Grid 12) := box5674_15_gram18_run0Rows.map Grid.ofRows
private theorem box5674_15_gram18_run0_eq : (box5674_15_gram17_left.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263b0625062b93260323210b39640913261804140312190987051a9a697a397a0977693b293a19390638043b93243919031)) = box5674_15_gram18_run0 := by decide +kernel

private def box5674_15_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run0.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263b0625062b93260323210b39640913261804140312190987051a9a697a397a097))).map Grid.toRows)
private def box5674_15_gram18_run8 : Option (Grid 12) := box5674_15_gram18_run8Rows.map Grid.ofRows
private theorem box5674_15_gram18_run8_eq : (box5674_15_gram18_run0.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263b0625062b93260323210b39640913261804140312190987051a9a697a397a097)) = box5674_15_gram18_run8 := by decide +kernel

private def box5674_15_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run8.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263b0625062b93260323210b39640913261))).map Grid.toRows)
private def box5674_15_gram18_run16 : Option (Grid 12) := box5674_15_gram18_run16Rows.map Grid.ofRows
private theorem box5674_15_gram18_run16_eq : (box5674_15_gram18_run8.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263b0625062b93260323210b39640913261)) = box5674_15_gram18_run16 := by decide +kernel

private def box5674_15_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run16.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263))).map Grid.toRows)
private def box5674_15_gram18_run24 : Option (Grid 12) := box5674_15_gram18_run24Rows.map Grid.ofRows
private theorem box5674_15_gram18_run24_eq : (box5674_15_gram18_run16.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263)) = box5674_15_gram18_run24 := by decide +kernel

private def box5674_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run24.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184))).map Grid.toRows)
private def box5674_15_gram18_run32 : Option (Grid 12) := box5674_15_gram18_run32Rows.map Grid.ofRows
private theorem box5674_15_gram18_run32_eq : (box5674_15_gram18_run24.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184)) = box5674_15_gram18_run32 := by decide +kernel

private def box5674_15_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run32.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194))).map Grid.toRows)
private def box5674_15_gram18_run40 : Option (Grid 12) := box5674_15_gram18_run40Rows.map Grid.ofRows
private theorem box5674_15_gram18_run40_eq : (box5674_15_gram18_run32.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194)) = box5674_15_gram18_run40 := by decide +kernel

private def box5674_15_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run40.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291))).map Grid.toRows)
private def box5674_15_gram18_run48 : Option (Grid 12) := box5674_15_gram18_run48Rows.map Grid.ofRows
private theorem box5674_15_gram18_run48_eq : (box5674_15_gram18_run40.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291)) = box5674_15_gram18_run48 := by decide +kernel

private def box5674_15_gram18_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run48.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062))).map Grid.toRows)
private def box5674_15_gram18_run56 : Option (Grid 12) := box5674_15_gram18_run56Rows.map Grid.ofRows
private theorem box5674_15_gram18_run56_eq : (box5674_15_gram18_run48.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062)) = box5674_15_gram18_run56 := by decide +kernel

private def box5674_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run56.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396))).map Grid.toRows)
private def box5674_15_gram18_run64 : Option (Grid 12) := box5674_15_gram18_run64Rows.map Grid.ofRows
private theorem box5674_15_gram18_run64_eq : (box5674_15_gram18_run56.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396)) = box5674_15_gram18_run64 := by decide +kernel

private def box5674_15_gram18_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run64.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b184))).map Grid.toRows)
private def box5674_15_gram18_run72 : Option (Grid 12) := box5674_15_gram18_run72Rows.map Grid.ofRows
private theorem box5674_15_gram18_run72_eq : (box5674_15_gram18_run64.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b184)) = box5674_15_gram18_run72 := by decide +kernel

private def box5674_15_gram18_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run72.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b062))).map Grid.toRows)
private def box5674_15_gram18_run80 : Option (Grid 12) := box5674_15_gram18_run80Rows.map Grid.ofRows
private theorem box5674_15_gram18_run80_eq : (box5674_15_gram18_run72.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b062)) = box5674_15_gram18_run80 := by decide +kernel

private def box5674_15_gram18_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run80.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b130))).map Grid.toRows)
private def box5674_15_gram18_run88 : Option (Grid 12) := box5674_15_gram18_run88Rows.map Grid.ofRows
private theorem box5674_15_gram18_run88_eq : (box5674_15_gram18_run80.bind (run row5674Orientation.signs 8 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b130)) = box5674_15_gram18_run88 := by decide +kernel

private def box5674_15_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram18_run88.bind (run row5674Orientation.signs 4 0x10b3b3a2b062ba32))).map Grid.toRows)
private def box5674_15_gram18_run96 : Option (Grid 12) := box5674_15_gram18_run96Rows.map Grid.ofRows
private theorem box5674_15_gram18_run96_eq : (box5674_15_gram18_run88.bind (run row5674Orientation.signs 4 0x10b3b3a2b062ba32)) = box5674_15_gram18_run96 := by decide +kernel

private theorem box5674_15_gram18_run : box5674_15_gram17_left.bind (run row5674Orientation.signs 100 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263b0625062b93260323210b39640913261804140312190987051a9a697a397a0977693b293a19390638043b93243919031) = box5674_15_gram18_run96 :=
  run_from_eq row5674Orientation.signs 8 92 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263b0625062b93260323210b39640913261804140312190987051a9a697a397a0977693b293a19390638043b93243919031 box5674_15_gram18_run0_eq (run_from_eq row5674Orientation.signs 8 84 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263b0625062b93260323210b39640913261804140312190987051a9a697a397a097 box5674_15_gram18_run8_eq (run_from_eq row5674Orientation.signs 8 76 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263b0625062b93260323210b39640913261 box5674_15_gram18_run16_eq (run_from_eq row5674Orientation.signs 8 68 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263 box5674_15_gram18_run24_eq (run_from_eq row5674Orientation.signs 8 60 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184 box5674_15_gram18_run32_eq (run_from_eq row5674Orientation.signs 8 52 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194 box5674_15_gram18_run40_eq (run_from_eq row5674Orientation.signs 8 44 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291 box5674_15_gram18_run48_eq (run_from_eq row5674Orientation.signs 8 36 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062 box5674_15_gram18_run56_eq (run_from_eq row5674Orientation.signs 8 28 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396 box5674_15_gram18_run64_eq (run_from_eq row5674Orientation.signs 8 20 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b184 box5674_15_gram18_run72_eq (run_from_eq row5674Orientation.signs 8 12 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b062 box5674_15_gram18_run80_eq (run_from_eq row5674Orientation.signs 8 4 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b130 box5674_15_gram18_run88_eq (box5674_15_gram18_run96_eq))))))))))))

def box5674_15_gram18 : Tree 12 := .close 100 0x10b3b3a2b062ba32ba91a291b961b26192613261b921b1302130321021b6b396a295b184a1b3b06295b1b291b031b921b430b130b396b18451b3b162b062b932b291b031b430b396b184b162b062b932b291b430b184b062b932b291b430b396b184b062b932b291b430b184b062b932b291b430b3968194b184b062b932b2919870b430b396b184b062b932b4305320b0a6b3968194b263b0625062b93260323210b39640913261804140312190987051a9a697a397a0977693b293a19390638043b93243919031
private theorem box5674_15_gram18_checked : box5674_15_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram18_run (by decide +kernel)

private def box5674_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram17_right.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b932926198702130321095b6ba9390638043b932603240912130a397b3963296b2939063b932))).map Grid.toRows)
private def box5674_15_gram19_run0 : Option (Grid 12) := box5674_15_gram19_run0Rows.map Grid.ofRows
private theorem box5674_15_gram19_run0_eq : (box5674_15_gram17_right.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b932926198702130321095b6ba9390638043b932603240912130a397b3963296b2939063b932)) = box5674_15_gram19_run0 := by decide +kernel

private def box5674_15_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run0.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b932926198702130321095b6ba9390638043b9326032))).map Grid.toRows)
private def box5674_15_gram19_run8 : Option (Grid 12) := box5674_15_gram19_run8Rows.map Grid.ofRows
private theorem box5674_15_gram19_run8_eq : (box5674_15_gram19_run0.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b932926198702130321095b6ba9390638043b9326032)) = box5674_15_gram19_run8 := by decide +kernel

private def box5674_15_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run8.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b93292619870))).map Grid.toRows)
private def box5674_15_gram19_run16 : Option (Grid 12) := box5674_15_gram19_run16Rows.map Grid.ofRows
private theorem box5674_15_gram19_run16_eq : (box5674_15_gram19_run8.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b93292619870)) = box5674_15_gram19_run16 := by decide +kernel

private def box5674_15_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run16.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b932926121303210))).map Grid.toRows)
private def box5674_15_gram19_run24 : Option (Grid 12) := box5674_15_gram19_run24Rows.map Grid.ofRows
private theorem box5674_15_gram19_run24_eq : (box5674_15_gram19_run16.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b932926121303210)) = box5674_15_gram19_run24 := by decide +kernel

private def box5674_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run24.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296))).map Grid.toRows)
private def box5674_15_gram19_run32 : Option (Grid 12) := box5674_15_gram19_run32Rows.map Grid.ofRows
private theorem box5674_15_gram19_run32_eq : (box5674_15_gram19_run24.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296)) = box5674_15_gram19_run32 := by decide +kernel

private def box5674_15_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run32.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba939063))).map Grid.toRows)
private def box5674_15_gram19_run40 : Option (Grid 12) := box5674_15_gram19_run40Rows.map Grid.ofRows
private theorem box5674_15_gram19_run40_eq : (box5674_15_gram19_run32.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba939063)) = box5674_15_gram19_run40 := by decide +kernel

private def box5674_15_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run40.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b9326032926198702130))).map Grid.toRows)
private def box5674_15_gram19_run48 : Option (Grid 12) := box5674_15_gram19_run48Rows.map Grid.ofRows
private theorem box5674_15_gram19_run48_eq : (box5674_15_gram19_run40.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b9326032926198702130)) = box5674_15_gram19_run48 := by decide +kernel

private def box5674_15_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run48.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194))).map Grid.toRows)
private def box5674_15_gram19_run56 : Option (Grid 12) := box5674_15_gram19_run56Rows.map Grid.ofRows
private theorem box5674_15_gram19_run56_eq : (box5674_15_gram19_run48.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194)) = box5674_15_gram19_run56 := by decide +kernel

private def box5674_15_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run56.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062))).map Grid.toRows)
private def box5674_15_gram19_run64 : Option (Grid 12) := box5674_15_gram19_run64Rows.map Grid.ofRows
private theorem box5674_15_gram19_run64_eq : (box5674_15_gram19_run56.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062)) = box5674_15_gram19_run64 := by decide +kernel

private def box5674_15_gram19_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run64.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031))).map Grid.toRows)
private def box5674_15_gram19_run72 : Option (Grid 12) := box5674_15_gram19_run72Rows.map Grid.ofRows
private theorem box5674_15_gram19_run72_eq : (box5674_15_gram19_run64.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031)) = box5674_15_gram19_run72 := by decide +kernel

private def box5674_15_gram19_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run72.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261))).map Grid.toRows)
private def box5674_15_gram19_run80 : Option (Grid 12) := box5674_15_gram19_run80Rows.map Grid.ofRows
private theorem box5674_15_gram19_run80_eq : (box5674_15_gram19_run72.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261)) = box5674_15_gram19_run80 := by decide +kernel

private def box5674_15_gram19_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run80.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3))).map Grid.toRows)
private def box5674_15_gram19_run88 : Option (Grid 12) := box5674_15_gram19_run88Rows.map Grid.ofRows
private theorem box5674_15_gram19_run88_eq : (box5674_15_gram19_run80.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3)) = box5674_15_gram19_run88 := by decide +kernel

private def box5674_15_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run88.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031))).map Grid.toRows)
private def box5674_15_gram19_run96 : Option (Grid 12) := box5674_15_gram19_run96Rows.map Grid.ofRows
private theorem box5674_15_gram19_run96_eq : (box5674_15_gram19_run88.bind (run row5674Orientation.signs 8 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031)) = box5674_15_gram19_run96 := by decide +kernel

private def box5674_15_gram19_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram19_run96.bind (run row5674Orientation.signs 3 0x90a5a0b390b2))).map Grid.toRows)
private def box5674_15_gram19_run104 : Option (Grid 12) := box5674_15_gram19_run104Rows.map Grid.ofRows
private theorem box5674_15_gram19_run104_eq : (box5674_15_gram19_run96.bind (run row5674Orientation.signs 3 0x90a5a0b390b2)) = box5674_15_gram19_run104 := by decide +kernel

private theorem box5674_15_gram19_run : box5674_15_gram17_right.bind (run row5674Orientation.signs 107 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b932926198702130321095b6ba9390638043b932603240912130a397b3963296b2939063b932) = box5674_15_gram19_run104 :=
  run_from_eq row5674Orientation.signs 8 99 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b932926198702130321095b6ba9390638043b932603240912130a397b3963296b2939063b932 box5674_15_gram19_run0_eq (run_from_eq row5674Orientation.signs 8 91 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b932926198702130321095b6ba9390638043b9326032 box5674_15_gram19_run8_eq (run_from_eq row5674Orientation.signs 8 83 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b93292619870 box5674_15_gram19_run16_eq (run_from_eq row5674Orientation.signs 8 75 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b932926121303210 box5674_15_gram19_run24_eq (run_from_eq row5674Orientation.signs 8 67 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296 box5674_15_gram19_run32_eq (run_from_eq row5674Orientation.signs 8 59 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba939063 box5674_15_gram19_run40_eq (run_from_eq row5674Orientation.signs 8 51 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b9326032926198702130 box5674_15_gram19_run48_eq (run_from_eq row5674Orientation.signs 8 43 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194 box5674_15_gram19_run56_eq (run_from_eq row5674Orientation.signs 8 35 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062 box5674_15_gram19_run64_eq (run_from_eq row5674Orientation.signs 8 27 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031 box5674_15_gram19_run72_eq (run_from_eq row5674Orientation.signs 8 19 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261 box5674_15_gram19_run80_eq (run_from_eq row5674Orientation.signs 8 11 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3 box5674_15_gram19_run88_eq (run_from_eq row5674Orientation.signs 8 3 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031 box5674_15_gram19_run96_eq (box5674_15_gram19_run104_eq)))))))))))))

def box5674_15_gram19 : Tree 12 := .close 107 0x90a5a0b390b250b2b0625062ba3232b1b961b261b031b9212190b13092b6b396b184a2b390b3906365b260b2b062ba52b932b961b261b031b430b130b184a2b3b062b291b031b430b184b031b430b091b184b162b062b9326032b43021303210b39632968194b2a3ba93b062b93260329261987021303210b3963296a295a2b3b2a3ba93906395a2b9326032926121303210b3963296a295a2b3b2a3ba93b93292612130321095b8b3963296a295a2b3b932926198702130321095b6ba9390638043b932603240912130a397b3963296b2939063b932
private theorem box5674_15_gram19_checked : box5674_15_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram19_run (by decide +kernel)

def box5674_15_gram17 : Tree 12 := .split 3 0x804140314391 3 9 (-150257105227325) box5674_15_gram18 box5674_15_gram19
private theorem box5674_15_gram17_checked : box5674_15_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram17_run box5674_15_gram17_left_eq box5674_15_gram17_right_eq box5674_15_gram18_checked box5674_15_gram19_checked

private theorem box5674_15_gram20_run : box5674_15_gram16_right.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram16_right :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram16_right

private def box5674_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram16_right 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5674_15_gram20_left : Option (Grid 12) := box5674_15_gram20_leftRows.map Grid.ofRows
private theorem box5674_15_gram20_left_eq : splitChild? row5674Orientation.signs box5674_15_gram16_right 0 0 3 9 (-150257105227325) false = box5674_15_gram20_left := by decide +kernel

private def box5674_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram16_right 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5674_15_gram20_right : Option (Grid 12) := box5674_15_gram20_rightRows.map Grid.ofRows
private theorem box5674_15_gram20_right_eq : splitChild? row5674Orientation.signs box5674_15_gram16_right 0 0 3 9 (-150257105227325) true = box5674_15_gram20_right := by decide +kernel

private def box5674_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram20_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_15_gram21_run0 : Option (Grid 12) := box5674_15_gram21_run0Rows.map Grid.ofRows
private theorem box5674_15_gram21_run0_eq : (box5674_15_gram20_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_15_gram21_run0 := by decide +kernel

private theorem box5674_15_gram21_run : box5674_15_gram20_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_15_gram21_run0 :=
  box5674_15_gram21_run0_eq

def box5674_15_gram21 : Tree 12 := .close 1 0x9031
private theorem box5674_15_gram21_checked : box5674_15_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram21_run (by decide +kernel)

private def box5674_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram20_right.bind (run row5674Orientation.signs 8 0x3210a295a2b3b2a3ba93906395a221303210b396a295a2b3ba9395a2b93221303210b396a295a2b3ba93b293b932603221303210b396b9322130a3973296))).map Grid.toRows)
private def box5674_15_gram22_run0 : Option (Grid 12) := box5674_15_gram22_run0Rows.map Grid.ofRows
private theorem box5674_15_gram22_run0_eq : (box5674_15_gram20_right.bind (run row5674Orientation.signs 8 0x3210a295a2b3b2a3ba93906395a221303210b396a295a2b3ba9395a2b93221303210b396a295a2b3ba93b293b932603221303210b396b9322130a3973296)) = box5674_15_gram22_run0 := by decide +kernel

private def box5674_15_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram22_run0.bind (run row5674Orientation.signs 8 0x3210a295a2b3b2a3ba93906395a221303210b396a295a2b3ba9395a2b93221303210b396a295a2b3ba93b293b932))).map Grid.toRows)
private def box5674_15_gram22_run8 : Option (Grid 12) := box5674_15_gram22_run8Rows.map Grid.ofRows
private theorem box5674_15_gram22_run8_eq : (box5674_15_gram22_run0.bind (run row5674Orientation.signs 8 0x3210a295a2b3b2a3ba93906395a221303210b396a295a2b3ba9395a2b93221303210b396a295a2b3ba93b293b932)) = box5674_15_gram22_run8 := by decide +kernel

private def box5674_15_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram22_run8.bind (run row5674Orientation.signs 8 0x3210a295a2b3b2a3ba93906395a221303210b396a295a2b3ba9395a2b932))).map Grid.toRows)
private def box5674_15_gram22_run16 : Option (Grid 12) := box5674_15_gram22_run16Rows.map Grid.ofRows
private theorem box5674_15_gram22_run16_eq : (box5674_15_gram22_run8.bind (run row5674Orientation.signs 8 0x3210a295a2b3b2a3ba93906395a221303210b396a295a2b3ba9395a2b932)) = box5674_15_gram22_run16 := by decide +kernel

private def box5674_15_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram22_run16.bind (run row5674Orientation.signs 7 0x3210a295a2b3b2a3ba93906395a2))).map Grid.toRows)
private def box5674_15_gram22_run24 : Option (Grid 12) := box5674_15_gram22_run24Rows.map Grid.ofRows
private theorem box5674_15_gram22_run24_eq : (box5674_15_gram22_run16.bind (run row5674Orientation.signs 7 0x3210a295a2b3b2a3ba93906395a2)) = box5674_15_gram22_run24 := by decide +kernel

private theorem box5674_15_gram22_run : box5674_15_gram20_right.bind (run row5674Orientation.signs 31 0x3210a295a2b3b2a3ba93906395a221303210b396a295a2b3ba9395a2b93221303210b396a295a2b3ba93b293b932603221303210b396b9322130a3973296) = box5674_15_gram22_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x3210a295a2b3b2a3ba93906395a221303210b396a295a2b3ba9395a2b93221303210b396a295a2b3ba93b293b932603221303210b396b9322130a3973296 box5674_15_gram22_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x3210a295a2b3b2a3ba93906395a221303210b396a295a2b3ba9395a2b93221303210b396a295a2b3ba93b293b932 box5674_15_gram22_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x3210a295a2b3b2a3ba93906395a221303210b396a295a2b3ba9395a2b932 box5674_15_gram22_run16_eq (box5674_15_gram22_run24_eq)))

private def box5674_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram22_run24 0 0 7 9 (-131026520157511) false).map Grid.toRows)
private def box5674_15_gram22_left : Option (Grid 12) := box5674_15_gram22_leftRows.map Grid.ofRows
private theorem box5674_15_gram22_left_eq : splitChild? row5674Orientation.signs box5674_15_gram22_run24 0 0 7 9 (-131026520157511) false = box5674_15_gram22_left := by decide +kernel

private def box5674_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram22_run24 0 0 7 9 (-131026520157511) true).map Grid.toRows)
private def box5674_15_gram22_right : Option (Grid 12) := box5674_15_gram22_rightRows.map Grid.ofRows
private theorem box5674_15_gram22_right_eq : splitChild? row5674Orientation.signs box5674_15_gram22_run24 0 0 7 9 (-131026520157511) true = box5674_15_gram22_right := by decide +kernel

private def box5674_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram22_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a2b93292b6a295a2b3b9a3b2a3ba9395a2b932a397b396a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_15_gram23_run0 : Option (Grid 12) := box5674_15_gram23_run0Rows.map Grid.ofRows
private theorem box5674_15_gram23_run0_eq : (box5674_15_gram22_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a2b93292b6a295a2b3b9a3b2a3ba9395a2b932a397b396a295a2b3b2a3ba9395a2b932)) = box5674_15_gram23_run0 := by decide +kernel

private def box5674_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram23_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a2b93292b6a295a2b3b9a3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_15_gram23_run8 : Option (Grid 12) := box5674_15_gram23_run8Rows.map Grid.ofRows
private theorem box5674_15_gram23_run8_eq : (box5674_15_gram23_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a2b93292b6a295a2b3b9a3b2a3ba9395a2b932)) = box5674_15_gram23_run8 := by decide +kernel

private def box5674_15_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram23_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a2b932))).map Grid.toRows)
private def box5674_15_gram23_run16 : Option (Grid 12) := box5674_15_gram23_run16Rows.map Grid.ofRows
private theorem box5674_15_gram23_run16_eq : (box5674_15_gram23_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a2b932)) = box5674_15_gram23_run16 := by decide +kernel

private def box5674_15_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram23_run16.bind (run row5674Orientation.signs 6 0x329692a5a2b3b2a3b3a2ba32))).map Grid.toRows)
private def box5674_15_gram23_run24 : Option (Grid 12) := box5674_15_gram23_run24Rows.map Grid.ofRows
private theorem box5674_15_gram23_run24_eq : (box5674_15_gram23_run16.bind (run row5674Orientation.signs 6 0x329692a5a2b3b2a3b3a2ba32)) = box5674_15_gram23_run24 := by decide +kernel

private theorem box5674_15_gram23_run : box5674_15_gram22_left.bind (run row5674Orientation.signs 30 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a2b93292b6a295a2b3b9a3b2a3ba9395a2b932a397b396a295a2b3b2a3ba9395a2b932) = box5674_15_gram23_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a2b93292b6a295a2b3b9a3b2a3ba9395a2b932a397b396a295a2b3b2a3ba9395a2b932 box5674_15_gram23_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a2b93292b6a295a2b3b9a3b2a3ba9395a2b932 box5674_15_gram23_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a2b932 box5674_15_gram23_run16_eq (box5674_15_gram23_run24_eq)))

def box5674_15_gram23 : Tree 12 := .close 30 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a2b93292b6a295a2b3b9a3b2a3ba9395a2b932a397b396a295a2b3b2a3ba9395a2b932
private theorem box5674_15_gram23_checked : box5674_15_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram23_run (by decide +kernel)

private def box5674_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram22_right.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6b396a295a2b3a1b3b9a3b2a3ba93a193a063804395a2b162b9328041403143a9a397b396a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_15_gram24_run0 : Option (Grid 12) := box5674_15_gram24_run0Rows.map Grid.ofRows
private theorem box5674_15_gram24_run0_eq : (box5674_15_gram22_right.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6b396a295a2b3a1b3b9a3b2a3ba93a193a063804395a2b162b9328041403143a9a397b396a295a2b3b2a3ba9395a2b932)) = box5674_15_gram24_run0 := by decide +kernel

private def box5674_15_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run0.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6b396a295a2b3a1b3b9a3b2a3ba93a193a063804395a2b162b9328041403143a9))).map Grid.toRows)
private def box5674_15_gram24_run8 : Option (Grid 12) := box5674_15_gram24_run8Rows.map Grid.ofRows
private theorem box5674_15_gram24_run8_eq : (box5674_15_gram24_run0.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6b396a295a2b3a1b3b9a3b2a3ba93a193a063804395a2b162b9328041403143a9)) = box5674_15_gram24_run8 := by decide +kernel

private def box5674_15_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run8.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6b396a295a2b3a1b3b9a3b2a3ba93a193))).map Grid.toRows)
private def box5674_15_gram24_run16 : Option (Grid 12) := box5674_15_gram24_run16Rows.map Grid.ofRows
private theorem box5674_15_gram24_run16_eq : (box5674_15_gram24_run8.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6b396a295a2b3a1b3b9a3b2a3ba93a193)) = box5674_15_gram24_run16 := by decide +kernel

private def box5674_15_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run16.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6))).map Grid.toRows)
private def box5674_15_gram24_run24 : Option (Grid 12) := box5674_15_gram24_run24Rows.map Grid.ofRows
private theorem box5674_15_gram24_run24_eq : (box5674_15_gram24_run16.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6)) = box5674_15_gram24_run24 := by decide +kernel

private def box5674_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run24.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3))).map Grid.toRows)
private def box5674_15_gram24_run32 : Option (Grid 12) := box5674_15_gram24_run32Rows.map Grid.ofRows
private theorem box5674_15_gram24_run32_eq : (box5674_15_gram24_run24.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3)) = box5674_15_gram24_run32 := by decide +kernel

private def box5674_15_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run32.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b4302130))).map Grid.toRows)
private def box5674_15_gram24_run40 : Option (Grid 12) := box5674_15_gram24_run40Rows.map Grid.ofRows
private theorem box5674_15_gram24_run40_eq : (box5674_15_gram24_run32.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b4302130)) = box5674_15_gram24_run40 := by decide +kernel

private def box5674_15_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run40.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93))).map Grid.toRows)
private def box5674_15_gram24_run48 : Option (Grid 12) := box5674_15_gram24_run48Rows.map Grid.ofRows
private theorem box5674_15_gram24_run48_eq : (box5674_15_gram24_run40.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93)) = box5674_15_gram24_run48 := by decide +kernel

private def box5674_15_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run48.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6))).map Grid.toRows)
private def box5674_15_gram24_run56 : Option (Grid 12) := box5674_15_gram24_run56Rows.map Grid.ofRows
private theorem box5674_15_gram24_run56_eq : (box5674_15_gram24_run48.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6)) = box5674_15_gram24_run56 := by decide +kernel

private def box5674_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run56.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b932))).map Grid.toRows)
private def box5674_15_gram24_run64 : Option (Grid 12) := box5674_15_gram24_run64Rows.map Grid.ofRows
private theorem box5674_15_gram24_run64_eq : (box5674_15_gram24_run56.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b932)) = box5674_15_gram24_run64 := by decide +kernel

private def box5674_15_gram24_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run64.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3))).map Grid.toRows)
private def box5674_15_gram24_run72 : Option (Grid 12) := box5674_15_gram24_run72Rows.map Grid.ofRows
private theorem box5674_15_gram24_run72_eq : (box5674_15_gram24_run64.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3)) = box5674_15_gram24_run72 := by decide +kernel

private def box5674_15_gram24_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run72.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b430))).map Grid.toRows)
private def box5674_15_gram24_run80 : Option (Grid 12) := box5674_15_gram24_run80Rows.map Grid.ofRows
private theorem box5674_15_gram24_run80_eq : (box5674_15_gram24_run72.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b430)) = box5674_15_gram24_run80 := by decide +kernel

private def box5674_15_gram24_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run80.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293))).map Grid.toRows)
private def box5674_15_gram24_run88 : Option (Grid 12) := box5674_15_gram24_run88Rows.map Grid.ofRows
private theorem box5674_15_gram24_run88_eq : (box5674_15_gram24_run80.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293)) = box5674_15_gram24_run88 := by decide +kernel

private def box5674_15_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run88.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7))).map Grid.toRows)
private def box5674_15_gram24_run96 : Option (Grid 12) := box5674_15_gram24_run96Rows.map Grid.ofRows
private theorem box5674_15_gram24_run96_eq : (box5674_15_gram24_run88.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7)) = box5674_15_gram24_run96 := by decide +kernel

private def box5674_15_gram24_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run96.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293))).map Grid.toRows)
private def box5674_15_gram24_run104 : Option (Grid 12) := box5674_15_gram24_run104Rows.map Grid.ofRows
private theorem box5674_15_gram24_run104_eq : (box5674_15_gram24_run96.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a37293)) = box5674_15_gram24_run104 := by decide +kernel

private def box5674_15_gram24_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram24_run104.bind (run row5674Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5674_15_gram24_run112 : Option (Grid 12) := box5674_15_gram24_run112Rows.map Grid.ofRows
private theorem box5674_15_gram24_run112_eq : (box5674_15_gram24_run104.bind (run row5674Orientation.signs 1 0x3120)) = box5674_15_gram24_run112 := by decide +kernel

private theorem box5674_15_gram24_run : box5674_15_gram22_right.bind (run row5674Orientation.signs 113 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6b396a295a2b3a1b3b9a3b2a3ba93a193a063804395a2b162b9328041403143a9a397b396a295a2b3b2a3ba9395a2b932) = box5674_15_gram24_run112 :=
  run_from_eq row5674Orientation.signs 8 105 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6b396a295a2b3a1b3b9a3b2a3ba93a193a063804395a2b162b9328041403143a9a397b396a295a2b3b2a3ba9395a2b932 box5674_15_gram24_run0_eq (run_from_eq row5674Orientation.signs 8 97 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6b396a295a2b3a1b3b9a3b2a3ba93a193a063804395a2b162b9328041403143a9 box5674_15_gram24_run8_eq (run_from_eq row5674Orientation.signs 8 89 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6b396a295a2b3a1b3b9a3b2a3ba93a193 box5674_15_gram24_run16_eq (run_from_eq row5674Orientation.signs 8 81 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6 box5674_15_gram24_run24_eq (run_from_eq row5674Orientation.signs 8 73 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3 box5674_15_gram24_run32_eq (run_from_eq row5674Orientation.signs 8 65 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b4302130 box5674_15_gram24_run40_eq (run_from_eq row5674Orientation.signs 8 57 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93 box5674_15_gram24_run48_eq (run_from_eq row5674Orientation.signs 8 49 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6 box5674_15_gram24_run56_eq (run_from_eq row5674Orientation.signs 8 41 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b932 box5674_15_gram24_run64_eq (run_from_eq row5674Orientation.signs 8 33 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3 box5674_15_gram24_run72_eq (run_from_eq row5674Orientation.signs 8 25 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b430 box5674_15_gram24_run80_eq (run_from_eq row5674Orientation.signs 8 17 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293 box5674_15_gram24_run88_eq (run_from_eq row5674Orientation.signs 8 9 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7 box5674_15_gram24_run96_eq (run_from_eq row5674Orientation.signs 8 1 0x3120329792a572a5a29595b3a2b3b2a37293 box5674_15_gram24_run104_eq (box5674_15_gram24_run112_eq))))))))))))))

def box5674_15_gram24 : Tree 12 := .close 113 0x3120329792a572a5a29595b3a2b3b2a37293b3a2ba32b921759021305320321053a7329772a5a295b184a2b3b2a3ba937293906395a250a2b162b93260327590b4302130321092b6b3963296a2958194a2b3b9a3b2a3ba93906395a2b0625062b9326032b031403198702130321043a992b6b3963296a295b184a2b3b9a3b2a3ba93a493804395a26592b162b932b430213043a992b6b3963296a2958194a2b3b9a3b2a3ba9395a2b062b932a491987092b6b396a295a2b3a1b3b9a3b2a3ba93a193a063804395a2b162b9328041403143a9a397b396a295a2b3b2a3ba9395a2b932
private theorem box5674_15_gram24_checked : box5674_15_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram24_run (by decide +kernel)

def box5674_15_gram22 : Tree 12 := .split 31 0x3210a295a2b3b2a3ba93906395a221303210b396a295a2b3ba9395a2b93221303210b396a295a2b3ba93b293b932603221303210b396b9322130a3973296 7 9 (-131026520157511) box5674_15_gram23 box5674_15_gram24
private theorem box5674_15_gram22_checked : box5674_15_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram22_run box5674_15_gram22_left_eq box5674_15_gram22_right_eq box5674_15_gram23_checked box5674_15_gram24_checked

def box5674_15_gram20 : Tree 12 := .split 0 0x0 3 9 (-150257105227325) box5674_15_gram21 box5674_15_gram22
private theorem box5674_15_gram20_checked : box5674_15_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram20_run box5674_15_gram20_left_eq box5674_15_gram20_right_eq box5674_15_gram21_checked box5674_15_gram22_checked

def box5674_15_gram16 : Tree 12 := .split 4 0xa063a697a3977693 1 9 (49814668364048) box5674_15_gram17 box5674_15_gram20
private theorem box5674_15_gram16_checked : box5674_15_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram16_run box5674_15_gram16_left_eq box5674_15_gram16_right_eq box5674_15_gram17_checked box5674_15_gram20_checked

def box5674_15_gram8 : Tree 12 := .split 10 0xb396b932b396b932b396b932b396b932b2939063 7 9 (-142265425513501) box5674_15_gram9 box5674_15_gram16
private theorem box5674_15_gram8_checked : box5674_15_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram8_run box5674_15_gram8_left_eq box5674_15_gram8_right_eq box5674_15_gram9_checked box5674_15_gram16_checked

def box5674_15_gram6 : Tree 12 := .split 0 0x0 3 9 (-170071022701363) box5674_15_gram7 box5674_15_gram8
private theorem box5674_15_gram6_checked : box5674_15_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram6_run box5674_15_gram6_left_eq box5674_15_gram6_right_eq box5674_15_gram7_checked box5674_15_gram8_checked

private def box5674_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram5_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_15_gram25_run0 : Option (Grid 12) := box5674_15_gram25_run0Rows.map Grid.ofRows
private theorem box5674_15_gram25_run0_eq : (box5674_15_gram5_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_15_gram25_run0 := by decide +kernel

private theorem box5674_15_gram25_run : box5674_15_gram5_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_15_gram25_run0 :=
  box5674_15_gram25_run0_eq

def box5674_15_gram25 : Tree 12 := .close 1 0x9031
private theorem box5674_15_gram25_checked : box5674_15_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram25_run (by decide +kernel)

def box5674_15_gram5 : Tree 12 := .split 1 0x7263 1 9 (69752964774495) box5674_15_gram6 box5674_15_gram25
private theorem box5674_15_gram5_checked : box5674_15_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram5_run box5674_15_gram5_left_eq box5674_15_gram5_right_eq box5674_15_gram6_checked box5674_15_gram25_checked

def box5674_15_gram3 : Tree 12 := .split 0 0x0 7 9 (-164743236225480) box5674_15_gram4 box5674_15_gram5
private theorem box5674_15_gram3_checked : box5674_15_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram3_run box5674_15_gram3_left_eq box5674_15_gram3_right_eq box5674_15_gram4_checked box5674_15_gram5_checked

private def box5674_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram2_right.bind (run row5674Orientation.signs 8 0xb932321021303210b2932130321093212130321021303296))).map Grid.toRows)
private def box5674_15_gram26_run0 : Option (Grid 12) := box5674_15_gram26_run0Rows.map Grid.ofRows
private theorem box5674_15_gram26_run0_eq : (box5674_15_gram2_right.bind (run row5674Orientation.signs 8 0xb932321021303210b2932130321093212130321021303296)) = box5674_15_gram26_run0 := by decide +kernel

private def box5674_15_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram26_run0.bind (run row5674Orientation.signs 4 0xb932321021303210))).map Grid.toRows)
private def box5674_15_gram26_run8 : Option (Grid 12) := box5674_15_gram26_run8Rows.map Grid.ofRows
private theorem box5674_15_gram26_run8_eq : (box5674_15_gram26_run0.bind (run row5674Orientation.signs 4 0xb932321021303210)) = box5674_15_gram26_run8 := by decide +kernel

private theorem box5674_15_gram26_run : box5674_15_gram2_right.bind (run row5674Orientation.signs 12 0xb932321021303210b2932130321093212130321021303296) = box5674_15_gram26_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0xb932321021303210b2932130321093212130321021303296 box5674_15_gram26_run0_eq (box5674_15_gram26_run8_eq)

private def box5674_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram26_run8 0 0 7 9 (-164743236225480) false).map Grid.toRows)
private def box5674_15_gram26_left : Option (Grid 12) := box5674_15_gram26_leftRows.map Grid.ofRows
private theorem box5674_15_gram26_left_eq : splitChild? row5674Orientation.signs box5674_15_gram26_run8 0 0 7 9 (-164743236225480) false = box5674_15_gram26_left := by decide +kernel

private def box5674_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram26_run8 0 0 7 9 (-164743236225480) true).map Grid.toRows)
private def box5674_15_gram26_right : Option (Grid 12) := box5674_15_gram26_rightRows.map Grid.ofRows
private theorem box5674_15_gram26_right_eq : splitChild? row5674Orientation.signs box5674_15_gram26_run8 0 0 7 9 (-164743236225480) true = box5674_15_gram26_right := by decide +kernel

private def box5674_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram26_left.bind (run row5674Orientation.signs 5 0x21b6b184b49781977194))).map Grid.toRows)
private def box5674_15_gram27_run0 : Option (Grid 12) := box5674_15_gram27_run0Rows.map Grid.ofRows
private theorem box5674_15_gram27_run0_eq : (box5674_15_gram26_left.bind (run row5674Orientation.signs 5 0x21b6b184b49781977194)) = box5674_15_gram27_run0 := by decide +kernel

private theorem box5674_15_gram27_run : box5674_15_gram26_left.bind (run row5674Orientation.signs 5 0x21b6b184b49781977194) = box5674_15_gram27_run0 :=
  box5674_15_gram27_run0_eq

def box5674_15_gram27 : Tree 12 := .close 5 0x21b6b184b49781977194
private theorem box5674_15_gram27_checked : box5674_15_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram27_run (by decide +kernel)

private def box5674_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram26_right.bind (run row5674Orientation.signs 2 0x53a7a397))).map Grid.toRows)
private def box5674_15_gram28_run0 : Option (Grid 12) := box5674_15_gram28_run0Rows.map Grid.ofRows
private theorem box5674_15_gram28_run0_eq : (box5674_15_gram26_right.bind (run row5674Orientation.signs 2 0x53a7a397)) = box5674_15_gram28_run0 := by decide +kernel

private theorem box5674_15_gram28_run : box5674_15_gram26_right.bind (run row5674Orientation.signs 2 0x53a7a397) = box5674_15_gram28_run0 :=
  box5674_15_gram28_run0_eq

private def box5674_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram28_run0 0 0 1 9 (69752964774495) false).map Grid.toRows)
private def box5674_15_gram28_left : Option (Grid 12) := box5674_15_gram28_leftRows.map Grid.ofRows
private theorem box5674_15_gram28_left_eq : splitChild? row5674Orientation.signs box5674_15_gram28_run0 0 0 1 9 (69752964774495) false = box5674_15_gram28_left := by decide +kernel

private def box5674_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram28_run0 0 0 1 9 (69752964774495) true).map Grid.toRows)
private def box5674_15_gram28_right : Option (Grid 12) := box5674_15_gram28_rightRows.map Grid.ofRows
private theorem box5674_15_gram28_right_eq : splitChild? row5674Orientation.signs box5674_15_gram28_run0 0 0 1 9 (69752964774495) true = box5674_15_gram28_right := by decide +kernel

private def box5674_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram28_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93a39795b6b396b293b9329321))).map Grid.toRows)
private def box5674_15_gram29_run0 : Option (Grid 12) := box5674_15_gram29_run0Rows.map Grid.ofRows
private theorem box5674_15_gram29_run0_eq : (box5674_15_gram28_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93a39795b6b396b293b9329321)) = box5674_15_gram29_run0 := by decide +kernel

private def box5674_15_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram29_run0.bind (run row5674Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5674_15_gram29_run8 : Option (Grid 12) := box5674_15_gram29_run8Rows.map Grid.ofRows
private theorem box5674_15_gram29_run8_eq : (box5674_15_gram29_run0.bind (run row5674Orientation.signs 1 0xa295)) = box5674_15_gram29_run8 := by decide +kernel

private theorem box5674_15_gram29_run : box5674_15_gram28_left.bind (run row5674Orientation.signs 9 0xa295a2b3ba93a39795b6b396b293b9329321) = box5674_15_gram29_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xa295a2b3ba93a39795b6b396b293b9329321 box5674_15_gram29_run0_eq (box5674_15_gram29_run8_eq)

private def box5674_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram29_run8 0 0 7 9 (-142265425513501) false).map Grid.toRows)
private def box5674_15_gram29_left : Option (Grid 12) := box5674_15_gram29_leftRows.map Grid.ofRows
private theorem box5674_15_gram29_left_eq : splitChild? row5674Orientation.signs box5674_15_gram29_run8 0 0 7 9 (-142265425513501) false = box5674_15_gram29_left := by decide +kernel

private def box5674_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram29_run8 0 0 7 9 (-142265425513501) true).map Grid.toRows)
private def box5674_15_gram29_right : Option (Grid 12) := box5674_15_gram29_rightRows.map Grid.ofRows
private theorem box5674_15_gram29_right_eq : splitChild? row5674Orientation.signs box5674_15_gram29_run8 0 0 7 9 (-142265425513501) true = box5674_15_gram29_right := by decide +kernel

private def box5674_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram29_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_15_gram30_run0 : Option (Grid 12) := box5674_15_gram30_run0Rows.map Grid.ofRows
private theorem box5674_15_gram30_run0_eq : (box5674_15_gram29_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_15_gram30_run0 := by decide +kernel

private theorem box5674_15_gram30_run : box5674_15_gram29_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_15_gram30_run0 :=
  box5674_15_gram30_run0_eq

def box5674_15_gram30 : Tree 12 := .close 2 0xba32a397
private theorem box5674_15_gram30_checked : box5674_15_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram30_run (by decide +kernel)

private def box5674_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram29_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32a2b3b2a3a397))).map Grid.toRows)
private def box5674_15_gram31_run0 : Option (Grid 12) := box5674_15_gram31_run0Rows.map Grid.ofRows
private theorem box5674_15_gram31_run0_eq : (box5674_15_gram29_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32a2b3b2a3a397)) = box5674_15_gram31_run0 := by decide +kernel

private theorem box5674_15_gram31_run : box5674_15_gram29_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32a2b3b2a3a397) = box5674_15_gram31_run0 :=
  box5674_15_gram31_run0_eq

def box5674_15_gram31 : Tree 12 := .close 8 0x92a5a2b3b2a3b3a2ba32a2b3b2a3a397
private theorem box5674_15_gram31_checked : box5674_15_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram31_run (by decide +kernel)

def box5674_15_gram29 : Tree 12 := .split 9 0xa295a2b3ba93a39795b6b396b293b9329321 7 9 (-142265425513501) box5674_15_gram30 box5674_15_gram31
private theorem box5674_15_gram29_checked : box5674_15_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram29_run box5674_15_gram29_left_eq box5674_15_gram29_right_eq box5674_15_gram30_checked box5674_15_gram31_checked

private theorem box5674_15_gram32_run : box5674_15_gram28_right.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram28_right :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram28_right

private def box5674_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram28_right 0 0 3 9 (-99191385489834) false).map Grid.toRows)
private def box5674_15_gram32_left : Option (Grid 12) := box5674_15_gram32_leftRows.map Grid.ofRows
private theorem box5674_15_gram32_left_eq : splitChild? row5674Orientation.signs box5674_15_gram28_right 0 0 3 9 (-99191385489834) false = box5674_15_gram32_left := by decide +kernel

private def box5674_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram28_right 0 0 3 9 (-99191385489834) true).map Grid.toRows)
private def box5674_15_gram32_right : Option (Grid 12) := box5674_15_gram32_rightRows.map Grid.ofRows
private theorem box5674_15_gram32_right_eq : splitChild? row5674Orientation.signs box5674_15_gram28_right 0 0 3 9 (-99191385489834) true = box5674_15_gram32_right := by decide +kernel

private def box5674_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram32_left.bind (run row5674Orientation.signs 8 0xa2b3ba93a29595b6b396b932a397b293))).map Grid.toRows)
private def box5674_15_gram33_run0 : Option (Grid 12) := box5674_15_gram33_run0Rows.map Grid.ofRows
private theorem box5674_15_gram33_run0_eq : (box5674_15_gram32_left.bind (run row5674Orientation.signs 8 0xa2b3ba93a29595b6b396b932a397b293)) = box5674_15_gram33_run0 := by decide +kernel

private theorem box5674_15_gram33_run : box5674_15_gram32_left.bind (run row5674Orientation.signs 8 0xa2b3ba93a29595b6b396b932a397b293) = box5674_15_gram33_run0 :=
  box5674_15_gram33_run0_eq

private def box5674_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram33_run0 0 0 7 9 (-142265425513501) false).map Grid.toRows)
private def box5674_15_gram33_left : Option (Grid 12) := box5674_15_gram33_leftRows.map Grid.ofRows
private theorem box5674_15_gram33_left_eq : splitChild? row5674Orientation.signs box5674_15_gram33_run0 0 0 7 9 (-142265425513501) false = box5674_15_gram33_left := by decide +kernel

private def box5674_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram33_run0 0 0 7 9 (-142265425513501) true).map Grid.toRows)
private def box5674_15_gram33_right : Option (Grid 12) := box5674_15_gram33_rightRows.map Grid.ofRows
private theorem box5674_15_gram33_right_eq : splitChild? row5674Orientation.signs box5674_15_gram33_run0 0 0 7 9 (-142265425513501) true = box5674_15_gram33_right := by decide +kernel

private def box5674_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram33_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_15_gram34_run0 : Option (Grid 12) := box5674_15_gram34_run0Rows.map Grid.ofRows
private theorem box5674_15_gram34_run0_eq : (box5674_15_gram33_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_15_gram34_run0 := by decide +kernel

private theorem box5674_15_gram34_run : box5674_15_gram33_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_15_gram34_run0 :=
  box5674_15_gram34_run0_eq

def box5674_15_gram34 : Tree 12 := .close 2 0xba32a397
private theorem box5674_15_gram34_checked : box5674_15_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram34_run (by decide +kernel)

private def box5674_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram33_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397))).map Grid.toRows)
private def box5674_15_gram35_run0 : Option (Grid 12) := box5674_15_gram35_run0Rows.map Grid.ofRows
private theorem box5674_15_gram35_run0_eq : (box5674_15_gram33_right.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3ba93b3a2a397)) = box5674_15_gram35_run0 := by decide +kernel

private def box5674_15_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram35_run0.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_15_gram35_run8 : Option (Grid 12) := box5674_15_gram35_run8Rows.map Grid.ofRows
private theorem box5674_15_gram35_run8_eq : (box5674_15_gram35_run0.bind (run row5674Orientation.signs 1 0xba32)) = box5674_15_gram35_run8 := by decide +kernel

private theorem box5674_15_gram35_run : box5674_15_gram33_right.bind (run row5674Orientation.signs 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397) = box5674_15_gram35_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xba323296b2a592a5a2b3b2a3ba93b3a2a397 box5674_15_gram35_run0_eq (box5674_15_gram35_run8_eq)

def box5674_15_gram35 : Tree 12 := .close 9 0xba323296b2a592a5a2b3b2a3ba93b3a2a397
private theorem box5674_15_gram35_checked : box5674_15_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram35_run (by decide +kernel)

def box5674_15_gram33 : Tree 12 := .split 8 0xa2b3ba93a29595b6b396b932a397b293 7 9 (-142265425513501) box5674_15_gram34 box5674_15_gram35
private theorem box5674_15_gram33_checked : box5674_15_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram33_run box5674_15_gram33_left_eq box5674_15_gram33_right_eq box5674_15_gram34_checked box5674_15_gram35_checked

private def box5674_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram32_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3a2b3ba939263b932))).map Grid.toRows)
private def box5674_15_gram36_run0 : Option (Grid 12) := box5674_15_gram36_run0Rows.map Grid.ofRows
private theorem box5674_15_gram36_run0_eq : (box5674_15_gram32_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3a2b3ba939263b932)) = box5674_15_gram36_run0 := by decide +kernel

private def box5674_15_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram36_run0.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_15_gram36_run8 : Option (Grid 12) := box5674_15_gram36_run8Rows.map Grid.ofRows
private theorem box5674_15_gram36_run8_eq : (box5674_15_gram36_run0.bind (run row5674Orientation.signs 1 0xba32)) = box5674_15_gram36_run8 := by decide +kernel

private theorem box5674_15_gram36_run : box5674_15_gram32_right.bind (run row5674Orientation.signs 9 0xba32a3973296a29595b3a2b3ba939263b932) = box5674_15_gram36_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xba32a3973296a29595b3a2b3ba939263b932 box5674_15_gram36_run0_eq (box5674_15_gram36_run8_eq)

def box5674_15_gram36 : Tree 12 := .close 9 0xba32a3973296a29595b3a2b3ba939263b932
private theorem box5674_15_gram36_checked : box5674_15_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram36_run (by decide +kernel)

def box5674_15_gram32 : Tree 12 := .split 0 0x0 3 9 (-99191385489834) box5674_15_gram33 box5674_15_gram36
private theorem box5674_15_gram32_checked : box5674_15_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram32_run box5674_15_gram32_left_eq box5674_15_gram32_right_eq box5674_15_gram33_checked box5674_15_gram36_checked

def box5674_15_gram28 : Tree 12 := .split 2 0x53a7a397 1 9 (69752964774495) box5674_15_gram29 box5674_15_gram32
private theorem box5674_15_gram28_checked : box5674_15_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram28_run box5674_15_gram28_left_eq box5674_15_gram28_right_eq box5674_15_gram29_checked box5674_15_gram32_checked

def box5674_15_gram26 : Tree 12 := .split 12 0xb932321021303210b2932130321093212130321021303296 7 9 (-164743236225480) box5674_15_gram27 box5674_15_gram28
private theorem box5674_15_gram26_checked : box5674_15_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram26_run box5674_15_gram26_left_eq box5674_15_gram26_right_eq box5674_15_gram27_checked box5674_15_gram28_checked

def box5674_15_gram2 : Tree 12 := .split 0 0x0 3 9 (-130443187753286) box5674_15_gram3 box5674_15_gram26
theorem box5674_15_gram2_checked : box5674_15_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram2_run box5674_15_gram2_left_eq box5674_15_gram2_right_eq box5674_15_gram3_checked box5674_15_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
