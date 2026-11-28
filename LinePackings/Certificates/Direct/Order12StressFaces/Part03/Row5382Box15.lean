module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box5382_15_start : Option (Grid 12) := box5382_15_startRows.map Grid.ofRows
private theorem box5382_15_start_eq : (some (angleStart row5382Pattern row5382Cuts (209329421742506, 209698857649439))) = box5382_15_start := by decide +kernel

private def box5382_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_start.bind (run row5382Orientation.signs 8 0x32612130321065a7326121303210326121303210a295516332612130))).map Grid.toRows)
private def box5382_15_gram0_run0 : Option (Grid 12) := box5382_15_gram0_run0Rows.map Grid.ofRows
private theorem box5382_15_gram0_run0_eq : (box5382_15_start.bind (run row5382Orientation.signs 8 0x32612130321065a7326121303210326121303210a295516332612130)) = box5382_15_gram0_run0 := by decide +kernel

private def box5382_15_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram0_run0.bind (run row5382Orientation.signs 6 0x32612130321065a732612130))).map Grid.toRows)
private def box5382_15_gram0_run8 : Option (Grid 12) := box5382_15_gram0_run8Rows.map Grid.ofRows
private theorem box5382_15_gram0_run8_eq : (box5382_15_gram0_run0.bind (run row5382Orientation.signs 6 0x32612130321065a732612130)) = box5382_15_gram0_run8 := by decide +kernel

private theorem box5382_15_gram0_run : box5382_15_start.bind (run row5382Orientation.signs 14 0x32612130321065a7326121303210326121303210a295516332612130) = box5382_15_gram0_run8 :=
  run_from_eq row5382Orientation.signs 8 6 0x32612130321065a7326121303210326121303210a295516332612130 box5382_15_gram0_run0_eq (box5382_15_gram0_run8_eq)

private def box5382_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram0_run8 0 0 5 6 (112834029153173) false).map Grid.toRows)
private def box5382_15_gram0_left : Option (Grid 12) := box5382_15_gram0_leftRows.map Grid.ofRows
private theorem box5382_15_gram0_left_eq : splitChild? row5382Orientation.signs box5382_15_gram0_run8 0 0 5 6 (112834029153173) false = box5382_15_gram0_left := by decide +kernel

private def box5382_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram0_run8 0 0 5 6 (112834029153173) true).map Grid.toRows)
private def box5382_15_gram0_right : Option (Grid 12) := box5382_15_gram0_rightRows.map Grid.ofRows
private theorem box5382_15_gram0_right_eq : splitChild? row5382Orientation.signs box5382_15_gram0_run8 0 0 5 6 (112834029153173) true = box5382_15_gram0_right := by decide +kernel

private def box5382_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram0_left.bind (run row5382Orientation.signs 8 0x603232102130321032612130321032612130321032612130321032612130321076b5326121303210))).map Grid.toRows)
private def box5382_15_gram1_run0 : Option (Grid 12) := box5382_15_gram1_run0Rows.map Grid.ofRows
private theorem box5382_15_gram1_run0_eq : (box5382_15_gram0_left.bind (run row5382Orientation.signs 8 0x603232102130321032612130321032612130321032612130321032612130321076b5326121303210)) = box5382_15_gram1_run0 := by decide +kernel

private def box5382_15_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram1_run0.bind (run row5382Orientation.signs 8 0x603232102130321032612130321032612130321032612130))).map Grid.toRows)
private def box5382_15_gram1_run8 : Option (Grid 12) := box5382_15_gram1_run8Rows.map Grid.ofRows
private theorem box5382_15_gram1_run8_eq : (box5382_15_gram1_run0.bind (run row5382Orientation.signs 8 0x603232102130321032612130321032612130321032612130)) = box5382_15_gram1_run8 := by decide +kernel

private def box5382_15_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram1_run8.bind (run row5382Orientation.signs 4 0x6032321021303210))).map Grid.toRows)
private def box5382_15_gram1_run16 : Option (Grid 12) := box5382_15_gram1_run16Rows.map Grid.ofRows
private theorem box5382_15_gram1_run16_eq : (box5382_15_gram1_run8.bind (run row5382Orientation.signs 4 0x6032321021303210)) = box5382_15_gram1_run16 := by decide +kernel

private theorem box5382_15_gram1_run : box5382_15_gram0_left.bind (run row5382Orientation.signs 20 0x603232102130321032612130321032612130321032612130321032612130321076b5326121303210) = box5382_15_gram1_run16 :=
  run_from_eq row5382Orientation.signs 8 12 0x603232102130321032612130321032612130321032612130321032612130321076b5326121303210 box5382_15_gram1_run0_eq (run_from_eq row5382Orientation.signs 8 4 0x603232102130321032612130321032612130321032612130 box5382_15_gram1_run8_eq (box5382_15_gram1_run16_eq))

private def box5382_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram1_run16 0 0 6 7 (102636886411212) false).map Grid.toRows)
private def box5382_15_gram1_left : Option (Grid 12) := box5382_15_gram1_leftRows.map Grid.ofRows
private theorem box5382_15_gram1_left_eq : splitChild? row5382Orientation.signs box5382_15_gram1_run16 0 0 6 7 (102636886411212) false = box5382_15_gram1_left := by decide +kernel

private def box5382_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram1_run16 0 0 6 7 (102636886411212) true).map Grid.toRows)
private def box5382_15_gram1_right : Option (Grid 12) := box5382_15_gram1_rightRows.map Grid.ofRows
private theorem box5382_15_gram1_right_eq : splitChild? row5382Orientation.signs box5382_15_gram1_run16 0 0 6 7 (102636886411212) true = box5382_15_gram1_right := by decide +kernel

private def box5382_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram1_left.bind (run row5382Orientation.signs 2 0xb1737163))).map Grid.toRows)
private def box5382_15_gram2_run0 : Option (Grid 12) := box5382_15_gram2_run0Rows.map Grid.ofRows
private theorem box5382_15_gram2_run0_eq : (box5382_15_gram1_left.bind (run row5382Orientation.signs 2 0xb1737163)) = box5382_15_gram2_run0 := by decide +kernel

private theorem box5382_15_gram2_run : box5382_15_gram1_left.bind (run row5382Orientation.signs 2 0xb1737163) = box5382_15_gram2_run0 :=
  box5382_15_gram2_run0_eq

private def box5382_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram2_run0 0 0 5 6 (71355200553387) false).map Grid.toRows)
private def box5382_15_gram2_left : Option (Grid 12) := box5382_15_gram2_leftRows.map Grid.ofRows
private theorem box5382_15_gram2_left_eq : splitChild? row5382Orientation.signs box5382_15_gram2_run0 0 0 5 6 (71355200553387) false = box5382_15_gram2_left := by decide +kernel

private def box5382_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram2_run0 0 0 5 6 (71355200553387) true).map Grid.toRows)
private def box5382_15_gram2_right : Option (Grid 12) := box5382_15_gram2_rightRows.map Grid.ofRows
private theorem box5382_15_gram2_right_eq : splitChild? row5382Orientation.signs box5382_15_gram2_run0 0 0 5 6 (71355200553387) true = box5382_15_gram2_right := by decide +kernel

private theorem box5382_15_gram3_run : box5382_15_gram2_left.bind (run row5382Orientation.signs 0 0x0) = box5382_15_gram2_left :=
  run_from_zero row5382Orientation.signs 0 box5382_15_gram2_left

private def box5382_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram2_left 0 0 6 7 (68195384994052) false).map Grid.toRows)
private def box5382_15_gram3_left : Option (Grid 12) := box5382_15_gram3_leftRows.map Grid.ofRows
private theorem box5382_15_gram3_left_eq : splitChild? row5382Orientation.signs box5382_15_gram2_left 0 0 6 7 (68195384994052) false = box5382_15_gram3_left := by decide +kernel

private def box5382_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram2_left 0 0 6 7 (68195384994052) true).map Grid.toRows)
private def box5382_15_gram3_right : Option (Grid 12) := box5382_15_gram3_rightRows.map Grid.ofRows
private theorem box5382_15_gram3_right_eq : splitChild? row5382Orientation.signs box5382_15_gram2_left 0 0 6 7 (68195384994052) true = box5382_15_gram3_right := by decide +kernel

private def box5382_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram3_left.bind (run row5382Orientation.signs 5 0x31203270326070636072))).map Grid.toRows)
private def box5382_15_gram4_run0 : Option (Grid 12) := box5382_15_gram4_run0Rows.map Grid.ofRows
private theorem box5382_15_gram4_run0_eq : (box5382_15_gram3_left.bind (run row5382Orientation.signs 5 0x31203270326070636072)) = box5382_15_gram4_run0 := by decide +kernel

private theorem box5382_15_gram4_run : box5382_15_gram3_left.bind (run row5382Orientation.signs 5 0x31203270326070636072) = box5382_15_gram4_run0 :=
  box5382_15_gram4_run0_eq

def box5382_15_gram4 : Tree 12 := .close 5 0x31203270326070636072
private theorem box5382_15_gram4_checked : box5382_15_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_15_gram4_run (by decide +kernel)

private theorem box5382_15_gram5_run : box5382_15_gram3_right.bind (run row5382Orientation.signs 0 0x0) = box5382_15_gram3_right :=
  run_from_zero row5382Orientation.signs 0 box5382_15_gram3_right

private def box5382_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram3_right 0 0 5 6 (50615786253494) false).map Grid.toRows)
private def box5382_15_gram5_left : Option (Grid 12) := box5382_15_gram5_leftRows.map Grid.ofRows
private theorem box5382_15_gram5_left_eq : splitChild? row5382Orientation.signs box5382_15_gram3_right 0 0 5 6 (50615786253494) false = box5382_15_gram5_left := by decide +kernel

private def box5382_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram3_right 0 0 5 6 (50615786253494) true).map Grid.toRows)
private def box5382_15_gram5_right : Option (Grid 12) := box5382_15_gram5_rightRows.map Grid.ofRows
private theorem box5382_15_gram5_right_eq : splitChild? row5382Orientation.signs box5382_15_gram3_right 0 0 5 6 (50615786253494) true = box5382_15_gram5_right := by decide +kernel

private def box5382_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram5_left.bind (run row5382Orientation.signs 4 0xb162a2b5b265b675))).map Grid.toRows)
private def box5382_15_gram6_run0 : Option (Grid 12) := box5382_15_gram6_run0Rows.map Grid.ofRows
private theorem box5382_15_gram6_run0_eq : (box5382_15_gram5_left.bind (run row5382Orientation.signs 4 0xb162a2b5b265b675)) = box5382_15_gram6_run0 := by decide +kernel

private theorem box5382_15_gram6_run : box5382_15_gram5_left.bind (run row5382Orientation.signs 4 0xb162a2b5b265b675) = box5382_15_gram6_run0 :=
  box5382_15_gram6_run0_eq

private def box5382_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram6_run0 0 0 6 7 (85416135702632) false).map Grid.toRows)
private def box5382_15_gram6_left : Option (Grid 12) := box5382_15_gram6_leftRows.map Grid.ofRows
private theorem box5382_15_gram6_left_eq : splitChild? row5382Orientation.signs box5382_15_gram6_run0 0 0 6 7 (85416135702632) false = box5382_15_gram6_left := by decide +kernel

private def box5382_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram6_run0 0 0 6 7 (85416135702632) true).map Grid.toRows)
private def box5382_15_gram6_right : Option (Grid 12) := box5382_15_gram6_rightRows.map Grid.ofRows
private theorem box5382_15_gram6_right_eq : splitChild? row5382Orientation.signs box5382_15_gram6_run0 0 0 6 7 (85416135702632) true = box5382_15_gram6_right := by decide +kernel

private def box5382_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram6_left.bind (run row5382Orientation.signs 8 0xb0a9b097b9869076a063b9a297a2a07298326032b9a0321032a79376a0769076a2b5b265a063b0626032b961213032a797a6a376b675a6756072))).map Grid.toRows)
private def box5382_15_gram7_run0 : Option (Grid 12) := box5382_15_gram7_run0Rows.map Grid.ofRows
private theorem box5382_15_gram7_run0_eq : (box5382_15_gram6_left.bind (run row5382Orientation.signs 8 0xb0a9b097b9869076a063b9a297a2a07298326032b9a0321032a79376a0769076a2b5b265a063b0626032b961213032a797a6a376b675a6756072)) = box5382_15_gram7_run0 := by decide +kernel

private def box5382_15_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram7_run0.bind (run row5382Orientation.signs 8 0xb0a9b097b9869076a063b9a297a2a07298326032b9a0321032a79376a0769076a2b5b265a063b0626032))).map Grid.toRows)
private def box5382_15_gram7_run8 : Option (Grid 12) := box5382_15_gram7_run8Rows.map Grid.ofRows
private theorem box5382_15_gram7_run8_eq : (box5382_15_gram7_run0.bind (run row5382Orientation.signs 8 0xb0a9b097b9869076a063b9a297a2a07298326032b9a0321032a79376a0769076a2b5b265a063b0626032)) = box5382_15_gram7_run8 := by decide +kernel

private def box5382_15_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram7_run8.bind (run row5382Orientation.signs 8 0xb0a9b097b9869076a063b9a297a2a07298326032b9a0321032a7))).map Grid.toRows)
private def box5382_15_gram7_run16 : Option (Grid 12) := box5382_15_gram7_run16Rows.map Grid.ofRows
private theorem box5382_15_gram7_run16_eq : (box5382_15_gram7_run8.bind (run row5382Orientation.signs 8 0xb0a9b097b9869076a063b9a297a2a07298326032b9a0321032a7)) = box5382_15_gram7_run16 := by decide +kernel

private def box5382_15_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram7_run16.bind (run row5382Orientation.signs 5 0xb0a9b097b9869076a063))).map Grid.toRows)
private def box5382_15_gram7_run24 : Option (Grid 12) := box5382_15_gram7_run24Rows.map Grid.ofRows
private theorem box5382_15_gram7_run24_eq : (box5382_15_gram7_run16.bind (run row5382Orientation.signs 5 0xb0a9b097b9869076a063)) = box5382_15_gram7_run24 := by decide +kernel

private theorem box5382_15_gram7_run : box5382_15_gram6_left.bind (run row5382Orientation.signs 29 0xb0a9b097b9869076a063b9a297a2a07298326032b9a0321032a79376a0769076a2b5b265a063b0626032b961213032a797a6a376b675a6756072) = box5382_15_gram7_run24 :=
  run_from_eq row5382Orientation.signs 8 21 0xb0a9b097b9869076a063b9a297a2a07298326032b9a0321032a79376a0769076a2b5b265a063b0626032b961213032a797a6a376b675a6756072 box5382_15_gram7_run0_eq (run_from_eq row5382Orientation.signs 8 13 0xb0a9b097b9869076a063b9a297a2a07298326032b9a0321032a79376a0769076a2b5b265a063b0626032 box5382_15_gram7_run8_eq (run_from_eq row5382Orientation.signs 8 5 0xb0a9b097b9869076a063b9a297a2a07298326032b9a0321032a7 box5382_15_gram7_run16_eq (box5382_15_gram7_run24_eq)))

def box5382_15_gram7 : Tree 12 := .close 29 0xb0a9b097b9869076a063b9a297a2a07298326032b9a0321032a79376a0769076a2b5b265a063b0626032b961213032a797a6a376b675a6756072
private theorem box5382_15_gram7_checked : box5382_15_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box5382_15_gram7_run (by decide +kernel)

private def box5382_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram6_right.bind (run row5382Orientation.signs 8 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276a2b5b975b275918482937263936281629832213032103296b97695769376a17397a2213032a797a6a3768276b675a675))).map Grid.toRows)
private def box5382_15_gram8_run0 : Option (Grid 12) := box5382_15_gram8_run0Rows.map Grid.ofRows
private theorem box5382_15_gram8_run0_eq : (box5382_15_gram6_right.bind (run row5382Orientation.signs 8 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276a2b5b975b275918482937263936281629832213032103296b97695769376a17397a2213032a797a6a3768276b675a675)) = box5382_15_gram8_run0 := by decide +kernel

private def box5382_15_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram8_run0.bind (run row5382Orientation.signs 8 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276a2b5b975b275918482937263936281629832213032103296b97695769376a173))).map Grid.toRows)
private def box5382_15_gram8_run8 : Option (Grid 12) := box5382_15_gram8_run8Rows.map Grid.ofRows
private theorem box5382_15_gram8_run8_eq : (box5382_15_gram8_run0.bind (run row5382Orientation.signs 8 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276a2b5b975b275918482937263936281629832213032103296b97695769376a173)) = box5382_15_gram8_run8 := by decide +kernel

private def box5382_15_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram8_run8.bind (run row5382Orientation.signs 8 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276a2b5b975b27591848293726393628162))).map Grid.toRows)
private def box5382_15_gram8_run16 : Option (Grid 12) := box5382_15_gram8_run16Rows.map Grid.ofRows
private theorem box5382_15_gram8_run16_eq : (box5382_15_gram8_run8.bind (run row5382Orientation.signs 8 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276a2b5b975b27591848293726393628162)) = box5382_15_gram8_run16 := by decide +kernel

private def box5382_15_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram8_run16.bind (run row5382Orientation.signs 8 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276))).map Grid.toRows)
private def box5382_15_gram8_run24 : Option (Grid 12) := box5382_15_gram8_run24Rows.map Grid.ofRows
private theorem box5382_15_gram8_run24_eq : (box5382_15_gram8_run16.bind (run row5382Orientation.signs 8 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276)) = box5382_15_gram8_run24 := by decide +kernel

private def box5382_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram8_run24.bind (run row5382Orientation.signs 8 0x218681946173716371a2a192a17298329132))).map Grid.toRows)
private def box5382_15_gram8_run32 : Option (Grid 12) := box5382_15_gram8_run32Rows.map Grid.ofRows
private theorem box5382_15_gram8_run32_eq : (box5382_15_gram8_run24.bind (run row5382Orientation.signs 8 0x218681946173716371a2a192a17298329132)) = box5382_15_gram8_run32 := by decide +kernel

private def box5382_15_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram8_run32.bind (run row5382Orientation.signs 1 0x2186))).map Grid.toRows)
private def box5382_15_gram8_run40 : Option (Grid 12) := box5382_15_gram8_run40Rows.map Grid.ofRows
private theorem box5382_15_gram8_run40_eq : (box5382_15_gram8_run32.bind (run row5382Orientation.signs 1 0x2186)) = box5382_15_gram8_run40 := by decide +kernel

private theorem box5382_15_gram8_run : box5382_15_gram6_right.bind (run row5382Orientation.signs 41 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276a2b5b975b275918482937263936281629832213032103296b97695769376a17397a2213032a797a6a3768276b675a675) = box5382_15_gram8_run40 :=
  run_from_eq row5382Orientation.signs 8 33 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276a2b5b975b275918482937263936281629832213032103296b97695769376a17397a2213032a797a6a3768276b675a675 box5382_15_gram8_run0_eq (run_from_eq row5382Orientation.signs 8 25 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276a2b5b975b275918482937263936281629832213032103296b97695769376a173 box5382_15_gram8_run8_eq (run_from_eq row5382Orientation.signs 8 17 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276a2b5b975b27591848293726393628162 box5382_15_gram8_run16_eq (run_from_eq row5382Orientation.signs 8 9 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276 box5382_15_gram8_run24_eq (run_from_eq row5382Orientation.signs 8 1 0x218681946173716371a2a192a17298329132 box5382_15_gram8_run32_eq (box5382_15_gram8_run40_eq)))))

def box5382_15_gram8 : Tree 12 := .close 41 0x218681946173716371a2a192a1729832913261322130321092ba82baa896b9863276a2b5b975b275918482937263936281629832213032103296b97695769376a17397a2213032a797a6a3768276b675a675
private theorem box5382_15_gram8_checked : box5382_15_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box5382_15_gram8_run (by decide +kernel)

def box5382_15_gram6 : Tree 12 := .split 4 0xb162a2b5b265b675 6 7 (85416135702632) box5382_15_gram7 box5382_15_gram8
private theorem box5382_15_gram6_checked : box5382_15_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box5382_15_gram6_run box5382_15_gram6_left_eq box5382_15_gram6_right_eq box5382_15_gram7_checked box5382_15_gram8_checked

private theorem box5382_15_gram9_run : box5382_15_gram5_right.bind (run row5382Orientation.signs 0 0x0) = box5382_15_gram5_right :=
  run_from_zero row5382Orientation.signs 0 box5382_15_gram5_right

private def box5382_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram5_right 0 0 6 7 (85416135702632) false).map Grid.toRows)
private def box5382_15_gram9_left : Option (Grid 12) := box5382_15_gram9_leftRows.map Grid.ofRows
private theorem box5382_15_gram9_left_eq : splitChild? row5382Orientation.signs box5382_15_gram5_right 0 0 6 7 (85416135702632) false = box5382_15_gram9_left := by decide +kernel

private def box5382_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram5_right 0 0 6 7 (85416135702632) true).map Grid.toRows)
private def box5382_15_gram9_right : Option (Grid 12) := box5382_15_gram9_rightRows.map Grid.ofRows
private theorem box5382_15_gram9_right_eq : splitChild? row5382Orientation.signs box5382_15_gram5_right 0 0 6 7 (85416135702632) true = box5382_15_gram9_right := by decide +kernel

private def box5382_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram9_left.bind (run row5382Orientation.signs 5 0x31203276326060727265))).map Grid.toRows)
private def box5382_15_gram10_run0 : Option (Grid 12) := box5382_15_gram10_run0Rows.map Grid.ofRows
private theorem box5382_15_gram10_run0_eq : (box5382_15_gram9_left.bind (run row5382Orientation.signs 5 0x31203276326060727265)) = box5382_15_gram10_run0 := by decide +kernel

private theorem box5382_15_gram10_run : box5382_15_gram9_left.bind (run row5382Orientation.signs 5 0x31203276326060727265) = box5382_15_gram10_run0 :=
  box5382_15_gram10_run0_eq

def box5382_15_gram10 : Tree 12 := .close 5 0x31203276326060727265
private theorem box5382_15_gram10_checked : box5382_15_gram10.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box5382_15_gram10_run (by decide +kernel)

private def box5382_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram9_right.bind (run row5382Orientation.signs 8 0x312032767263326032106072213070636032326032106072213032a7726570636072a2b572b5b265a3b7b387a376b675a6758762))).map Grid.toRows)
private def box5382_15_gram11_run0 : Option (Grid 12) := box5382_15_gram11_run0Rows.map Grid.ofRows
private theorem box5382_15_gram11_run0_eq : (box5382_15_gram9_right.bind (run row5382Orientation.signs 8 0x312032767263326032106072213070636032326032106072213032a7726570636072a2b572b5b265a3b7b387a376b675a6758762)) = box5382_15_gram11_run0 := by decide +kernel

private def box5382_15_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram11_run0.bind (run row5382Orientation.signs 8 0x312032767263326032106072213070636032326032106072213032a7726570636072a2b5))).map Grid.toRows)
private def box5382_15_gram11_run8 : Option (Grid 12) := box5382_15_gram11_run8Rows.map Grid.ofRows
private theorem box5382_15_gram11_run8_eq : (box5382_15_gram11_run0.bind (run row5382Orientation.signs 8 0x312032767263326032106072213070636032326032106072213032a7726570636072a2b5)) = box5382_15_gram11_run8 := by decide +kernel

private def box5382_15_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram11_run8.bind (run row5382Orientation.signs 8 0x3120327672633260321060722130706360323260))).map Grid.toRows)
private def box5382_15_gram11_run16 : Option (Grid 12) := box5382_15_gram11_run16Rows.map Grid.ofRows
private theorem box5382_15_gram11_run16_eq : (box5382_15_gram11_run8.bind (run row5382Orientation.signs 8 0x3120327672633260321060722130706360323260)) = box5382_15_gram11_run16 := by decide +kernel

private def box5382_15_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram11_run16.bind (run row5382Orientation.signs 2 0x31203276))).map Grid.toRows)
private def box5382_15_gram11_run24 : Option (Grid 12) := box5382_15_gram11_run24Rows.map Grid.ofRows
private theorem box5382_15_gram11_run24_eq : (box5382_15_gram11_run16.bind (run row5382Orientation.signs 2 0x31203276)) = box5382_15_gram11_run24 := by decide +kernel

private theorem box5382_15_gram11_run : box5382_15_gram9_right.bind (run row5382Orientation.signs 26 0x312032767263326032106072213070636032326032106072213032a7726570636072a2b572b5b265a3b7b387a376b675a6758762) = box5382_15_gram11_run24 :=
  run_from_eq row5382Orientation.signs 8 18 0x312032767263326032106072213070636032326032106072213032a7726570636072a2b572b5b265a3b7b387a376b675a6758762 box5382_15_gram11_run0_eq (run_from_eq row5382Orientation.signs 8 10 0x312032767263326032106072213070636032326032106072213032a7726570636072a2b5 box5382_15_gram11_run8_eq (run_from_eq row5382Orientation.signs 8 2 0x3120327672633260321060722130706360323260 box5382_15_gram11_run16_eq (box5382_15_gram11_run24_eq)))

def box5382_15_gram11 : Tree 12 := .close 26 0x312032767263326032106072213070636032326032106072213032a7726570636072a2b572b5b265a3b7b387a376b675a6758762
private theorem box5382_15_gram11_checked : box5382_15_gram11.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box5382_15_gram11_run (by decide +kernel)

def box5382_15_gram9 : Tree 12 := .split 0 0x0 6 7 (85416135702632) box5382_15_gram10 box5382_15_gram11
private theorem box5382_15_gram9_checked : box5382_15_gram9.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box5382_15_gram9_run box5382_15_gram9_left_eq box5382_15_gram9_right_eq box5382_15_gram10_checked box5382_15_gram11_checked

def box5382_15_gram5 : Tree 12 := .split 0 0x0 5 6 (50615786253494) box5382_15_gram6 box5382_15_gram9
private theorem box5382_15_gram5_checked : box5382_15_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box5382_15_gram5_run box5382_15_gram5_left_eq box5382_15_gram5_right_eq box5382_15_gram6_checked box5382_15_gram9_checked

def box5382_15_gram3 : Tree 12 := .split 0 0x0 6 7 (68195384994052) box5382_15_gram4 box5382_15_gram5
private theorem box5382_15_gram3_checked : box5382_15_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_15_gram3_run box5382_15_gram3_left_eq box5382_15_gram3_right_eq box5382_15_gram4_checked box5382_15_gram5_checked

private def box5382_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram2_right.bind (run row5382Orientation.signs 5 0xb2a5a295956151625062))).map Grid.toRows)
private def box5382_15_gram12_run0 : Option (Grid 12) := box5382_15_gram12_run0Rows.map Grid.ofRows
private theorem box5382_15_gram12_run0_eq : (box5382_15_gram2_right.bind (run row5382Orientation.signs 5 0xb2a5a295956151625062)) = box5382_15_gram12_run0 := by decide +kernel

private theorem box5382_15_gram12_run : box5382_15_gram2_right.bind (run row5382Orientation.signs 5 0xb2a5a295956151625062) = box5382_15_gram12_run0 :=
  box5382_15_gram12_run0_eq

private def box5382_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram12_run0 0 0 6 7 (68195384994052) false).map Grid.toRows)
private def box5382_15_gram12_left : Option (Grid 12) := box5382_15_gram12_leftRows.map Grid.ofRows
private theorem box5382_15_gram12_left_eq : splitChild? row5382Orientation.signs box5382_15_gram12_run0 0 0 6 7 (68195384994052) false = box5382_15_gram12_left := by decide +kernel

private def box5382_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram12_run0 0 0 6 7 (68195384994052) true).map Grid.toRows)
private def box5382_15_gram12_right : Option (Grid 12) := box5382_15_gram12_rightRows.map Grid.ofRows
private theorem box5382_15_gram12_right_eq : splitChild? row5382Orientation.signs box5382_15_gram12_run0 0 0 6 7 (68195384994052) true = box5382_15_gram12_right := by decide +kernel

private def box5382_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram12_left.bind (run row5382Orientation.signs 7 0x6075506276305076607370636072))).map Grid.toRows)
private def box5382_15_gram13_run0 : Option (Grid 12) := box5382_15_gram13_run0Rows.map Grid.ofRows
private theorem box5382_15_gram13_run0_eq : (box5382_15_gram12_left.bind (run row5382Orientation.signs 7 0x6075506276305076607370636072)) = box5382_15_gram13_run0 := by decide +kernel

private theorem box5382_15_gram13_run : box5382_15_gram12_left.bind (run row5382Orientation.signs 7 0x6075506276305076607370636072) = box5382_15_gram13_run0 :=
  box5382_15_gram13_run0_eq

def box5382_15_gram13 : Tree 12 := .close 7 0x6075506276305076607370636072
private theorem box5382_15_gram13_checked : box5382_15_gram13.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box5382_15_gram13_run (by decide +kernel)

private def box5382_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram12_right.bind (run row5382Orientation.signs 5 0xb265b073b387b6758762))).map Grid.toRows)
private def box5382_15_gram14_run0 : Option (Grid 12) := box5382_15_gram14_run0Rows.map Grid.ofRows
private theorem box5382_15_gram14_run0_eq : (box5382_15_gram12_right.bind (run row5382Orientation.signs 5 0xb265b073b387b6758762)) = box5382_15_gram14_run0 := by decide +kernel

private theorem box5382_15_gram14_run : box5382_15_gram12_right.bind (run row5382Orientation.signs 5 0xb265b073b387b6758762) = box5382_15_gram14_run0 :=
  box5382_15_gram14_run0_eq

private def box5382_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram14_run0 0 0 5 6 (92094614853280) false).map Grid.toRows)
private def box5382_15_gram14_left : Option (Grid 12) := box5382_15_gram14_leftRows.map Grid.ofRows
private theorem box5382_15_gram14_left_eq : splitChild? row5382Orientation.signs box5382_15_gram14_run0 0 0 5 6 (92094614853280) false = box5382_15_gram14_left := by decide +kernel

private def box5382_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram14_run0 0 0 5 6 (92094614853280) true).map Grid.toRows)
private def box5382_15_gram14_right : Option (Grid 12) := box5382_15_gram14_rightRows.map Grid.ofRows
private theorem box5382_15_gram14_right_eq : splitChild? row5382Orientation.signs box5382_15_gram14_run0 0 0 5 6 (92094614853280) true = box5382_15_gram14_right := by decide +kernel

private def box5382_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram14_left.bind (run row5382Orientation.signs 8 0xb031b130b310b387b07587b350626052b031b370b13050b7b0755062b031b370b13050b76072b031b370b13072b5b075b265b065b162b062b675b265))).map Grid.toRows)
private def box5382_15_gram15_run0 : Option (Grid 12) := box5382_15_gram15_run0Rows.map Grid.ofRows
private theorem box5382_15_gram15_run0_eq : (box5382_15_gram14_left.bind (run row5382Orientation.signs 8 0xb031b130b310b387b07587b350626052b031b370b13050b7b0755062b031b370b13050b76072b031b370b13072b5b075b265b065b162b062b675b265)) = box5382_15_gram15_run0 := by decide +kernel

private def box5382_15_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram15_run0.bind (run row5382Orientation.signs 8 0xb031b130b310b387b07587b350626052b031b370b13050b7b0755062b031b370b13050b76072b031b370b130))).map Grid.toRows)
private def box5382_15_gram15_run8 : Option (Grid 12) := box5382_15_gram15_run8Rows.map Grid.ofRows
private theorem box5382_15_gram15_run8_eq : (box5382_15_gram15_run0.bind (run row5382Orientation.signs 8 0xb031b130b310b387b07587b350626052b031b370b13050b7b0755062b031b370b13050b76072b031b370b130)) = box5382_15_gram15_run8 := by decide +kernel

private def box5382_15_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram15_run8.bind (run row5382Orientation.signs 8 0xb031b130b310b387b07587b350626052b031b370b13050b7b0755062))).map Grid.toRows)
private def box5382_15_gram15_run16 : Option (Grid 12) := box5382_15_gram15_run16Rows.map Grid.ofRows
private theorem box5382_15_gram15_run16_eq : (box5382_15_gram15_run8.bind (run row5382Orientation.signs 8 0xb031b130b310b387b07587b350626052b031b370b13050b7b0755062)) = box5382_15_gram15_run16 := by decide +kernel

private def box5382_15_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram15_run16.bind (run row5382Orientation.signs 6 0xb031b130b310b387b07587b3))).map Grid.toRows)
private def box5382_15_gram15_run24 : Option (Grid 12) := box5382_15_gram15_run24Rows.map Grid.ofRows
private theorem box5382_15_gram15_run24_eq : (box5382_15_gram15_run16.bind (run row5382Orientation.signs 6 0xb031b130b310b387b07587b3)) = box5382_15_gram15_run24 := by decide +kernel

private theorem box5382_15_gram15_run : box5382_15_gram14_left.bind (run row5382Orientation.signs 30 0xb031b130b310b387b07587b350626052b031b370b13050b7b0755062b031b370b13050b76072b031b370b13072b5b075b265b065b162b062b675b265) = box5382_15_gram15_run24 :=
  run_from_eq row5382Orientation.signs 8 22 0xb031b130b310b387b07587b350626052b031b370b13050b7b0755062b031b370b13050b76072b031b370b13072b5b075b265b065b162b062b675b265 box5382_15_gram15_run0_eq (run_from_eq row5382Orientation.signs 8 14 0xb031b130b310b387b07587b350626052b031b370b13050b7b0755062b031b370b13050b76072b031b370b130 box5382_15_gram15_run8_eq (run_from_eq row5382Orientation.signs 8 6 0xb031b130b310b387b07587b350626052b031b370b13050b7b0755062 box5382_15_gram15_run16_eq (box5382_15_gram15_run24_eq)))

def box5382_15_gram15 : Tree 12 := .close 30 0xb031b130b310b387b07587b350626052b031b370b13050b7b0755062b031b370b13050b76072b031b370b13072b5b075b265b065b162b062b675b265
private theorem box5382_15_gram15_checked : box5382_15_gram15.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box5382_15_gram15_run (by decide +kernel)

private def box5382_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram14_right.bind (run row5382Orientation.signs 8 0x70b5b031b370b130b075b065b162b0625062b652))).map Grid.toRows)
private def box5382_15_gram16_run0 : Option (Grid 12) := box5382_15_gram16_run0Rows.map Grid.ofRows
private theorem box5382_15_gram16_run0_eq : (box5382_15_gram14_right.bind (run row5382Orientation.signs 8 0x70b5b031b370b130b075b065b162b0625062b652)) = box5382_15_gram16_run0 := by decide +kernel

private def box5382_15_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram16_run0.bind (run row5382Orientation.signs 2 0x70b5b031))).map Grid.toRows)
private def box5382_15_gram16_run8 : Option (Grid 12) := box5382_15_gram16_run8Rows.map Grid.ofRows
private theorem box5382_15_gram16_run8_eq : (box5382_15_gram16_run0.bind (run row5382Orientation.signs 2 0x70b5b031)) = box5382_15_gram16_run8 := by decide +kernel

private theorem box5382_15_gram16_run : box5382_15_gram14_right.bind (run row5382Orientation.signs 10 0x70b5b031b370b130b075b065b162b0625062b652) = box5382_15_gram16_run8 :=
  run_from_eq row5382Orientation.signs 8 2 0x70b5b031b370b130b075b065b162b0625062b652 box5382_15_gram16_run0_eq (box5382_15_gram16_run8_eq)

def box5382_15_gram16 : Tree 12 := .close 10 0x70b5b031b370b130b075b065b162b0625062b652
private theorem box5382_15_gram16_checked : box5382_15_gram16.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box5382_15_gram16_run (by decide +kernel)

def box5382_15_gram14 : Tree 12 := .split 5 0xb265b073b387b6758762 5 6 (92094614853280) box5382_15_gram15 box5382_15_gram16
private theorem box5382_15_gram14_checked : box5382_15_gram14.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box5382_15_gram14_run box5382_15_gram14_left_eq box5382_15_gram14_right_eq box5382_15_gram15_checked box5382_15_gram16_checked

def box5382_15_gram12 : Tree 12 := .split 5 0xb2a5a295956151625062 6 7 (68195384994052) box5382_15_gram13 box5382_15_gram14
private theorem box5382_15_gram12_checked : box5382_15_gram12.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box5382_15_gram12_run box5382_15_gram12_left_eq box5382_15_gram12_right_eq box5382_15_gram13_checked box5382_15_gram14_checked

def box5382_15_gram2 : Tree 12 := .split 2 0xb1737163 5 6 (71355200553387) box5382_15_gram3 box5382_15_gram12
private theorem box5382_15_gram2_checked : box5382_15_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_15_gram2_run box5382_15_gram2_left_eq box5382_15_gram2_right_eq box5382_15_gram3_checked box5382_15_gram12_checked

private def box5382_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram1_right.bind (run row5382Orientation.signs 8 0x827665a776b5b6a765a7b183a67385b7a3b7b38770638762))).map Grid.toRows)
private def box5382_15_gram17_run0 : Option (Grid 12) := box5382_15_gram17_run0Rows.map Grid.ofRows
private theorem box5382_15_gram17_run0_eq : (box5382_15_gram1_right.bind (run row5382Orientation.signs 8 0x827665a776b5b6a765a7b183a67385b7a3b7b38770638762)) = box5382_15_gram17_run0 := by decide +kernel

private def box5382_15_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram17_run0.bind (run row5382Orientation.signs 4 0x827665a776b5b6a7))).map Grid.toRows)
private def box5382_15_gram17_run8 : Option (Grid 12) := box5382_15_gram17_run8Rows.map Grid.ofRows
private theorem box5382_15_gram17_run8_eq : (box5382_15_gram17_run0.bind (run row5382Orientation.signs 4 0x827665a776b5b6a7)) = box5382_15_gram17_run8 := by decide +kernel

private theorem box5382_15_gram17_run : box5382_15_gram1_right.bind (run row5382Orientation.signs 12 0x827665a776b5b6a765a7b183a67385b7a3b7b38770638762) = box5382_15_gram17_run8 :=
  run_from_eq row5382Orientation.signs 8 4 0x827665a776b5b6a765a7b183a67385b7a3b7b38770638762 box5382_15_gram17_run0_eq (box5382_15_gram17_run8_eq)

private def box5382_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram17_run8 0 0 5 6 (69470013239249) false).map Grid.toRows)
private def box5382_15_gram17_left : Option (Grid 12) := box5382_15_gram17_leftRows.map Grid.ofRows
private theorem box5382_15_gram17_left_eq : splitChild? row5382Orientation.signs box5382_15_gram17_run8 0 0 5 6 (69470013239249) false = box5382_15_gram17_left := by decide +kernel

private def box5382_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram17_run8 0 0 5 6 (69470013239249) true).map Grid.toRows)
private def box5382_15_gram17_right : Option (Grid 12) := box5382_15_gram17_rightRows.map Grid.ofRows
private theorem box5382_15_gram17_right_eq : splitChild? row5382Orientation.signs box5382_15_gram17_run8 0 0 5 6 (69470013239249) true = box5382_15_gram17_right := by decide +kernel

private def box5382_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram17_left.bind (run row5382Orientation.signs 2 0x438176b5))).map Grid.toRows)
private def box5382_15_gram18_run0 : Option (Grid 12) := box5382_15_gram18_run0Rows.map Grid.ofRows
private theorem box5382_15_gram18_run0_eq : (box5382_15_gram17_left.bind (run row5382Orientation.signs 2 0x438176b5)) = box5382_15_gram18_run0 := by decide +kernel

private theorem box5382_15_gram18_run : box5382_15_gram17_left.bind (run row5382Orientation.signs 2 0x438176b5) = box5382_15_gram18_run0 :=
  box5382_15_gram18_run0_eq

private def box5382_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram18_run0 0 0 6 7 (130111151532170) false).map Grid.toRows)
private def box5382_15_gram18_left : Option (Grid 12) := box5382_15_gram18_leftRows.map Grid.ofRows
private theorem box5382_15_gram18_left_eq : splitChild? row5382Orientation.signs box5382_15_gram18_run0 0 0 6 7 (130111151532170) false = box5382_15_gram18_left := by decide +kernel

private def box5382_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram18_run0 0 0 6 7 (130111151532170) true).map Grid.toRows)
private def box5382_15_gram18_right : Option (Grid 12) := box5382_15_gram18_rightRows.map Grid.ofRows
private theorem box5382_15_gram18_right_eq : splitChild? row5382Orientation.signs box5382_15_gram18_run0 0 0 6 7 (130111151532170) true = box5382_15_gram18_right := by decide +kernel

private theorem box5382_15_gram19_run : box5382_15_gram18_left.bind (run row5382Orientation.signs 0 0x0) = box5382_15_gram18_left :=
  run_from_zero row5382Orientation.signs 0 box5382_15_gram18_left

private def box5382_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram18_left 0 0 5 6 (49673192596425) false).map Grid.toRows)
private def box5382_15_gram19_left : Option (Grid 12) := box5382_15_gram19_leftRows.map Grid.ofRows
private theorem box5382_15_gram19_left_eq : splitChild? row5382Orientation.signs box5382_15_gram18_left 0 0 5 6 (49673192596425) false = box5382_15_gram19_left := by decide +kernel

private def box5382_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram18_left 0 0 5 6 (49673192596425) true).map Grid.toRows)
private def box5382_15_gram19_right : Option (Grid 12) := box5382_15_gram19_rightRows.map Grid.ofRows
private theorem box5382_15_gram19_right_eq : splitChild? row5382Orientation.signs box5382_15_gram18_left 0 0 5 6 (49673192596425) true = box5382_15_gram19_right := by decide +kernel

private theorem box5382_15_gram20_run : box5382_15_gram19_left.bind (run row5382Orientation.signs 0 0x0) = box5382_15_gram19_left :=
  run_from_zero row5382Orientation.signs 0 box5382_15_gram19_left

private def box5382_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram19_left 0 0 6 7 (116374018971691) false).map Grid.toRows)
private def box5382_15_gram20_left : Option (Grid 12) := box5382_15_gram20_leftRows.map Grid.ofRows
private theorem box5382_15_gram20_left_eq : splitChild? row5382Orientation.signs box5382_15_gram19_left 0 0 6 7 (116374018971691) false = box5382_15_gram20_left := by decide +kernel

private def box5382_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram19_left 0 0 6 7 (116374018971691) true).map Grid.toRows)
private def box5382_15_gram20_right : Option (Grid 12) := box5382_15_gram20_rightRows.map Grid.ofRows
private theorem box5382_15_gram20_right_eq : splitChild? row5382Orientation.signs box5382_15_gram19_left 0 0 6 7 (116374018971691) true = box5382_15_gram20_right := by decide +kernel

private def box5382_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram20_left.bind (run row5382Orientation.signs 8 0xb6a9b9a7b986b9a3976393623210b6a93296b9869376b9a3b97397a293629832213032969376a2b5b265b3a797a6a376b675a675))).map Grid.toRows)
private def box5382_15_gram21_run0 : Option (Grid 12) := box5382_15_gram21_run0Rows.map Grid.ofRows
private theorem box5382_15_gram21_run0_eq : (box5382_15_gram20_left.bind (run row5382Orientation.signs 8 0xb6a9b9a7b986b9a3976393623210b6a93296b9869376b9a3b97397a293629832213032969376a2b5b265b3a797a6a376b675a675)) = box5382_15_gram21_run0 := by decide +kernel

private def box5382_15_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram21_run0.bind (run row5382Orientation.signs 8 0xb6a9b9a7b986b9a3976393623210b6a93296b9869376b9a3b97397a29362983221303296))).map Grid.toRows)
private def box5382_15_gram21_run8 : Option (Grid 12) := box5382_15_gram21_run8Rows.map Grid.ofRows
private theorem box5382_15_gram21_run8_eq : (box5382_15_gram21_run0.bind (run row5382Orientation.signs 8 0xb6a9b9a7b986b9a3976393623210b6a93296b9869376b9a3b97397a29362983221303296)) = box5382_15_gram21_run8 := by decide +kernel

private def box5382_15_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram21_run8.bind (run row5382Orientation.signs 8 0xb6a9b9a7b986b9a3976393623210b6a93296b986))).map Grid.toRows)
private def box5382_15_gram21_run16 : Option (Grid 12) := box5382_15_gram21_run16Rows.map Grid.ofRows
private theorem box5382_15_gram21_run16_eq : (box5382_15_gram21_run8.bind (run row5382Orientation.signs 8 0xb6a9b9a7b986b9a3976393623210b6a93296b986)) = box5382_15_gram21_run16 := by decide +kernel

private def box5382_15_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram21_run16.bind (run row5382Orientation.signs 2 0xb6a9b9a7))).map Grid.toRows)
private def box5382_15_gram21_run24 : Option (Grid 12) := box5382_15_gram21_run24Rows.map Grid.ofRows
private theorem box5382_15_gram21_run24_eq : (box5382_15_gram21_run16.bind (run row5382Orientation.signs 2 0xb6a9b9a7)) = box5382_15_gram21_run24 := by decide +kernel

private theorem box5382_15_gram21_run : box5382_15_gram20_left.bind (run row5382Orientation.signs 26 0xb6a9b9a7b986b9a3976393623210b6a93296b9869376b9a3b97397a293629832213032969376a2b5b265b3a797a6a376b675a675) = box5382_15_gram21_run24 :=
  run_from_eq row5382Orientation.signs 8 18 0xb6a9b9a7b986b9a3976393623210b6a93296b9869376b9a3b97397a293629832213032969376a2b5b265b3a797a6a376b675a675 box5382_15_gram21_run0_eq (run_from_eq row5382Orientation.signs 8 10 0xb6a9b9a7b986b9a3976393623210b6a93296b9869376b9a3b97397a29362983221303296 box5382_15_gram21_run8_eq (run_from_eq row5382Orientation.signs 8 2 0xb6a9b9a7b986b9a3976393623210b6a93296b986 box5382_15_gram21_run16_eq (box5382_15_gram21_run24_eq)))

def box5382_15_gram21 : Tree 12 := .close 26 0xb6a9b9a7b986b9a3976393623210b6a93296b9869376b9a3b97397a293629832213032969376a2b5b265b3a797a6a376b675a675
private theorem box5382_15_gram21_checked : box5382_15_gram21.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box5382_15_gram21_run (by decide +kernel)

private def box5382_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram20_right.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a39763936281629832213032103296937697a595a393622130a3b7b3873296937687b585b795a797a68576a37653768276a67597628762))).map Grid.toRows)
private def box5382_15_gram22_run0 : Option (Grid 12) := box5382_15_gram22_run0Rows.map Grid.ofRows
private theorem box5382_15_gram22_run0_eq : (box5382_15_gram20_right.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a39763936281629832213032103296937697a595a393622130a3b7b3873296937687b585b795a797a68576a37653768276a67597628762)) = box5382_15_gram22_run0 := by decide +kernel

private def box5382_15_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram22_run0.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a39763936281629832213032103296937697a595a393622130a3b7b3873296937687b585b795a7))).map Grid.toRows)
private def box5382_15_gram22_run8 : Option (Grid 12) := box5382_15_gram22_run8Rows.map Grid.ofRows
private theorem box5382_15_gram22_run8_eq : (box5382_15_gram22_run0.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a39763936281629832213032103296937697a595a393622130a3b7b3873296937687b585b795a7)) = box5382_15_gram22_run8 := by decide +kernel

private def box5382_15_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram22_run8.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a39763936281629832213032103296937697a595a39362))).map Grid.toRows)
private def box5382_15_gram22_run16 : Option (Grid 12) := box5382_15_gram22_run16Rows.map Grid.ofRows
private theorem box5382_15_gram22_run16_eq : (box5382_15_gram22_run8.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a39763936281629832213032103296937697a595a39362)) = box5382_15_gram22_run16 := by decide +kernel

private def box5382_15_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram22_run16.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162))).map Grid.toRows)
private def box5382_15_gram22_run24 : Option (Grid 12) := box5382_15_gram22_run24Rows.map Grid.ofRows
private theorem box5382_15_gram22_run24_eq : (box5382_15_gram22_run16.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162)) = box5382_15_gram22_run24 := by decide +kernel

private def box5382_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram22_run24.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a7))).map Grid.toRows)
private def box5382_15_gram22_run32 : Option (Grid 12) := box5382_15_gram22_run32Rows.map Grid.ofRows
private theorem box5382_15_gram22_run32_eq : (box5382_15_gram22_run24.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a7)) = box5382_15_gram22_run32 := by decide +kernel

private def box5382_15_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram22_run32.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5))).map Grid.toRows)
private def box5382_15_gram22_run40 : Option (Grid 12) := box5382_15_gram22_run40Rows.map Grid.ofRows
private theorem box5382_15_gram22_run40_eq : (box5382_15_gram22_run32.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5)) = box5382_15_gram22_run40 := by decide +kernel

private def box5382_15_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram22_run40.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a67397638162983293212130))).map Grid.toRows)
private def box5382_15_gram22_run48 : Option (Grid 12) := box5382_15_gram22_run48Rows.map Grid.ofRows
private theorem box5382_15_gram22_run48_eq : (box5382_15_gram22_run40.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a376937697a59184a67397638162983293212130)) = box5382_15_gram22_run48 := by decide +kernel

private def box5382_15_gram22_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram22_run48.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a3769376))).map Grid.toRows)
private def box5382_15_gram22_run56 : Option (Grid 12) := box5382_15_gram22_run56Rows.map Grid.ofRows
private theorem box5382_15_gram22_run56_eq : (box5382_15_gram22_run48.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296a3769376)) = box5382_15_gram22_run56 := by decide +kernel

private def box5382_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram22_run56.bind (run row5382Orientation.signs 3 0x97a597639532))).map Grid.toRows)
private def box5382_15_gram22_run64 : Option (Grid 12) := box5382_15_gram22_run64Rows.map Grid.ofRows
private theorem box5382_15_gram22_run64_eq : (box5382_15_gram22_run56.bind (run row5382Orientation.signs 3 0x97a597639532)) = box5382_15_gram22_run64 := by decide +kernel

private theorem box5382_15_gram22_run : box5382_15_gram20_right.bind (run row5382Orientation.signs 67 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a39763936281629832213032103296937697a595a393622130a3b7b3873296937687b585b795a797a68576a37653768276a67597628762) = box5382_15_gram22_run64 :=
  run_from_eq row5382Orientation.signs 8 59 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a39763936281629832213032103296937697a595a393622130a3b7b3873296937687b585b795a797a68576a37653768276a67597628762 box5382_15_gram22_run0_eq (run_from_eq row5382Orientation.signs 8 51 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a39763936281629832213032103296937697a595a393622130a3b7b3873296937687b585b795a7 box5382_15_gram22_run8_eq (run_from_eq row5382Orientation.signs 8 43 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a39763936281629832213032103296937697a595a39362 box5382_15_gram22_run16_eq (run_from_eq row5382Orientation.signs 8 35 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162 box5382_15_gram22_run24_eq (run_from_eq row5382Orientation.signs 8 27 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a7 box5382_15_gram22_run32_eq (run_from_eq row5382Orientation.signs 8 19 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5 box5382_15_gram22_run40_eq (run_from_eq row5382Orientation.signs 8 11 0x97a59763953293212130321095a753a73296a376937697a59184a67397638162983293212130 box5382_15_gram22_run48_eq (run_from_eq row5382Orientation.signs 8 3 0x97a59763953293212130321095a753a73296a3769376 box5382_15_gram22_run56_eq (box5382_15_gram22_run64_eq))))))))

def box5382_15_gram22 : Tree 12 := .close 67 0x97a59763953293212130321095a753a73296a376937697a59184a673976381629832932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a39763936281629832213032103296937697a595a393622130a3b7b3873296937687b585b795a797a68576a37653768276a67597628762
private theorem box5382_15_gram22_checked : box5382_15_gram22.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box5382_15_gram22_run (by decide +kernel)

def box5382_15_gram20 : Tree 12 := .split 0 0x0 6 7 (116374018971691) box5382_15_gram21 box5382_15_gram22
private theorem box5382_15_gram20_checked : box5382_15_gram20.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box5382_15_gram20_run box5382_15_gram20_left_eq box5382_15_gram20_right_eq box5382_15_gram21_checked box5382_15_gram22_checked

private def box5382_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram19_right.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387a37687b5a673b0737063605285b7a3b750b7b38787b5b07385b7b38787b5b06285b787b5b26585b78576a6b5b6758765))).map Grid.toRows)
private def box5382_15_gram23_run0 : Option (Grid 12) := box5382_15_gram23_run0Rows.map Grid.ofRows
private theorem box5382_15_gram23_run0_eq : (box5382_15_gram19_right.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387a37687b5a673b0737063605285b7a3b750b7b38787b5b07385b7b38787b5b06285b787b5b26585b78576a6b5b6758765)) = box5382_15_gram23_run0 := by decide +kernel

private def box5382_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run0.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387a37687b5a673b0737063605285b7a3b750b7b38787b5b07385b7b38787b5b062))).map Grid.toRows)
private def box5382_15_gram23_run8 : Option (Grid 12) := box5382_15_gram23_run8Rows.map Grid.ofRows
private theorem box5382_15_gram23_run8_eq : (box5382_15_gram23_run0.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387a37687b5a673b0737063605285b7a3b750b7b38787b5b07385b7b38787b5b062)) = box5382_15_gram23_run8 := by decide +kernel

private def box5382_15_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run8.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387a37687b5a673b0737063605285b7a3b7))).map Grid.toRows)
private def box5382_15_gram23_run16 : Option (Grid 12) := box5382_15_gram23_run16Rows.map Grid.ofRows
private theorem box5382_15_gram23_run16_eq : (box5382_15_gram23_run8.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387a37687b5a673b0737063605285b7a3b7)) = box5382_15_gram23_run16 := by decide +kernel

private def box5382_15_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run16.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387))).map Grid.toRows)
private def box5382_15_gram23_run24 : Option (Grid 12) := box5382_15_gram23_run24Rows.map Grid.ofRows
private theorem box5382_15_gram23_run24_eq : (box5382_15_gram23_run16.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387)) = box5382_15_gram23_run24 := by decide +kernel

private def box5382_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run24.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b073))).map Grid.toRows)
private def box5382_15_gram23_run32 : Option (Grid 12) := box5382_15_gram23_run32Rows.map Grid.ofRows
private theorem box5382_15_gram23_run32_eq : (box5382_15_gram23_run24.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b073)) = box5382_15_gram23_run32 := by decide +kernel

private def box5382_15_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run32.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b7))).map Grid.toRows)
private def box5382_15_gram23_run40 : Option (Grid 12) := box5382_15_gram23_run40Rows.map Grid.ofRows
private theorem box5382_15_gram23_run40_eq : (box5382_15_gram23_run32.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b7)) = box5382_15_gram23_run40 := by decide +kernel

private def box5382_15_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run40.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673))).map Grid.toRows)
private def box5382_15_gram23_run48 : Option (Grid 12) := box5382_15_gram23_run48Rows.map Grid.ofRows
private theorem box5382_15_gram23_run48_eq : (box5382_15_gram23_run40.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673)) = box5382_15_gram23_run48 := by decide +kernel

private def box5382_15_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run48.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7))).map Grid.toRows)
private def box5382_15_gram23_run56 : Option (Grid 12) := box5382_15_gram23_run56Rows.map Grid.ofRows
private theorem box5382_15_gram23_run56_eq : (box5382_15_gram23_run48.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7)) = box5382_15_gram23_run56 := by decide +kernel

private def box5382_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run56.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673))).map Grid.toRows)
private def box5382_15_gram23_run64 : Option (Grid 12) := box5382_15_gram23_run64Rows.map Grid.ofRows
private theorem box5382_15_gram23_run64_eq : (box5382_15_gram23_run56.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673)) = box5382_15_gram23_run64 := by decide +kernel

private def box5382_15_gram23_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run64.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b7))).map Grid.toRows)
private def box5382_15_gram23_run72 : Option (Grid 12) := box5382_15_gram23_run72Rows.map Grid.ofRows
private theorem box5382_15_gram23_run72_eq : (box5382_15_gram23_run64.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b7)) = box5382_15_gram23_run72 := by decide +kernel

private def box5382_15_gram23_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run72.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b073))).map Grid.toRows)
private def box5382_15_gram23_run80 : Option (Grid 12) := box5382_15_gram23_run80Rows.map Grid.ofRows
private theorem box5382_15_gram23_run80_eq : (box5382_15_gram23_run72.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b073)) = box5382_15_gram23_run80 := by decide +kernel

private def box5382_15_gram23_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run80.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b7))).map Grid.toRows)
private def box5382_15_gram23_run88 : Option (Grid 12) := box5382_15_gram23_run88Rows.map Grid.ofRows
private theorem box5382_15_gram23_run88_eq : (box5382_15_gram23_run80.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b7)) = box5382_15_gram23_run88 := by decide +kernel

private def box5382_15_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run88.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b07570635062))).map Grid.toRows)
private def box5382_15_gram23_run96 : Option (Grid 12) := box5382_15_gram23_run96Rows.map Grid.ofRows
private theorem box5382_15_gram23_run96_eq : (box5382_15_gram23_run88.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b07570635062)) = box5382_15_gram23_run96 := by decide +kernel

private def box5382_15_gram23_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run96.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b13021303210))).map Grid.toRows)
private def box5382_15_gram23_run104 : Option (Grid 12) := box5382_15_gram23_run104Rows.map Grid.ofRows
private theorem box5382_15_gram23_run104_eq : (box5382_15_gram23_run96.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b13021303210)) = box5382_15_gram23_run104 := by decide +kernel

private def box5382_15_gram23_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run104.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b07570635062))).map Grid.toRows)
private def box5382_15_gram23_run112 : Option (Grid 12) := box5382_15_gram23_run112Rows.map Grid.ofRows
private theorem box5382_15_gram23_run112_eq : (box5382_15_gram23_run104.bind (run row5382Orientation.signs 8 0xa3b753b760526032b37032602130321050b7b38787b5b07570635062)) = box5382_15_gram23_run112 := by decide +kernel

private def box5382_15_gram23_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_run112.bind (run row5382Orientation.signs 6 0xa3b753b760526032b3703260))).map Grid.toRows)
private def box5382_15_gram23_run120 : Option (Grid 12) := box5382_15_gram23_run120Rows.map Grid.ofRows
private theorem box5382_15_gram23_run120_eq : (box5382_15_gram23_run112.bind (run row5382Orientation.signs 6 0xa3b753b760526032b3703260)) = box5382_15_gram23_run120 := by decide +kernel

private theorem box5382_15_gram23_run : box5382_15_gram19_right.bind (run row5382Orientation.signs 126 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387a37687b5a673b0737063605285b7a3b750b7b38787b5b07385b7b38787b5b06285b787b5b26585b78576a6b5b6758765) = box5382_15_gram23_run120 :=
  run_from_eq row5382Orientation.signs 8 118 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387a37687b5a673b0737063605285b7a3b750b7b38787b5b07385b7b38787b5b06285b787b5b26585b78576a6b5b6758765 box5382_15_gram23_run0_eq (run_from_eq row5382Orientation.signs 8 110 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387a37687b5a673b0737063605285b7a3b750b7b38787b5b07385b7b38787b5b062 box5382_15_gram23_run8_eq (run_from_eq row5382Orientation.signs 8 102 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387a37687b5a673b0737063605285b7a3b7 box5382_15_gram23_run16_eq (run_from_eq row5382Orientation.signs 8 94 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387 box5382_15_gram23_run24_eq (run_from_eq row5382Orientation.signs 8 86 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b073 box5382_15_gram23_run32_eq (run_from_eq row5382Orientation.signs 8 78 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b7 box5382_15_gram23_run40_eq (run_from_eq row5382Orientation.signs 8 70 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673 box5382_15_gram23_run48_eq (run_from_eq row5382Orientation.signs 8 62 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7 box5382_15_gram23_run56_eq (run_from_eq row5382Orientation.signs 8 54 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673 box5382_15_gram23_run64_eq (run_from_eq row5382Orientation.signs 8 46 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b7 box5382_15_gram23_run72_eq (run_from_eq row5382Orientation.signs 8 38 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b073 box5382_15_gram23_run80_eq (run_from_eq row5382Orientation.signs 8 30 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b7 box5382_15_gram23_run88_eq (run_from_eq row5382Orientation.signs 8 22 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b07570635062 box5382_15_gram23_run96_eq (run_from_eq row5382Orientation.signs 8 14 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b13021303210 box5382_15_gram23_run104_eq (run_from_eq row5382Orientation.signs 8 6 0xa3b753b760526032b37032602130321050b7b38787b5b07570635062 box5382_15_gram23_run112_eq (box5382_15_gram23_run120_eq)))))))))))))))

private def box5382_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram23_run120 0 0 6 7 (116374018971691) false).map Grid.toRows)
private def box5382_15_gram23_left : Option (Grid 12) := box5382_15_gram23_leftRows.map Grid.ofRows
private theorem box5382_15_gram23_left_eq : splitChild? row5382Orientation.signs box5382_15_gram23_run120 0 0 6 7 (116374018971691) false = box5382_15_gram23_left := by decide +kernel

private def box5382_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_15_gram23_run120 0 0 6 7 (116374018971691) true).map Grid.toRows)
private def box5382_15_gram23_right : Option (Grid 12) := box5382_15_gram23_rightRows.map Grid.ofRows
private theorem box5382_15_gram23_right_eq : splitChild? row5382Orientation.signs box5382_15_gram23_run120 0 0 6 7 (116374018971691) true = box5382_15_gram23_right := by decide +kernel

private def box5382_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_left.bind (run row5382Orientation.signs 4 0xa375536232603210))).map Grid.toRows)
private def box5382_15_gram24_run0 : Option (Grid 12) := box5382_15_gram24_run0Rows.map Grid.ofRows
private theorem box5382_15_gram24_run0_eq : (box5382_15_gram23_left.bind (run row5382Orientation.signs 4 0xa375536232603210)) = box5382_15_gram24_run0 := by decide +kernel

private theorem box5382_15_gram24_run : box5382_15_gram23_left.bind (run row5382Orientation.signs 4 0xa375536232603210) = box5382_15_gram24_run0 :=
  box5382_15_gram24_run0_eq

def box5382_15_gram24 : Tree 12 := .close 4 0xa375536232603210
private theorem box5382_15_gram24_checked : box5382_15_gram24.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box5382_15_gram24_run (by decide +kernel)

private def box5382_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram23_right.bind (run row5382Orientation.signs 7 0xb075b07370635062603232603210))).map Grid.toRows)
private def box5382_15_gram25_run0 : Option (Grid 12) := box5382_15_gram25_run0Rows.map Grid.ofRows
private theorem box5382_15_gram25_run0_eq : (box5382_15_gram23_right.bind (run row5382Orientation.signs 7 0xb075b07370635062603232603210)) = box5382_15_gram25_run0 := by decide +kernel

private theorem box5382_15_gram25_run : box5382_15_gram23_right.bind (run row5382Orientation.signs 7 0xb075b07370635062603232603210) = box5382_15_gram25_run0 :=
  box5382_15_gram25_run0_eq

def box5382_15_gram25 : Tree 12 := .close 7 0xb075b07370635062603232603210
private theorem box5382_15_gram25_checked : box5382_15_gram25.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box5382_15_gram25_run (by decide +kernel)

def box5382_15_gram23 : Tree 12 := .split 126 0xa3b753b760526032b37032602130321050b7b38787b5b0757063506260526032b031b3703260b1302130321085b750b7b38787b532b5b0757063506260526032b031b370b1302130321085b750b7b3a753a7b38787b532b5b075b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5b075a673b07370635062605260322130321085b7a3b750b753a7b387a37687b532b5a673b0737063b162b0626052213085b7a3b750b753a7b387a37687b532b5a673b0737063605285b7a3b750b7b3a753a7b387a37687b5a673b0737063605285b7a3b750b7b38787b5b07385b7b38787b5b06285b787b5b26585b78576a6b5b6758765 6 7 (116374018971691) box5382_15_gram24 box5382_15_gram25
private theorem box5382_15_gram23_checked : box5382_15_gram23.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box5382_15_gram23_run box5382_15_gram23_left_eq box5382_15_gram23_right_eq box5382_15_gram24_checked box5382_15_gram25_checked

def box5382_15_gram19 : Tree 12 := .split 0 0x0 5 6 (49673192596425) box5382_15_gram20 box5382_15_gram23
private theorem box5382_15_gram19_checked : box5382_15_gram19.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box5382_15_gram19_run box5382_15_gram19_left_eq box5382_15_gram19_right_eq box5382_15_gram20_checked box5382_15_gram23_checked

private def box5382_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram18_right.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673a17381629832713085b7a3b7b6a795a765a7b3a7b387a8b697a693a68576a376b2768276a6b5b675a673706397628762))).map Grid.toRows)
private def box5382_15_gram26_run0 : Option (Grid 12) := box5382_15_gram26_run0Rows.map Grid.ofRows
private theorem box5382_15_gram26_run0_eq : (box5382_15_gram18_right.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673a17381629832713085b7a3b7b6a795a765a7b3a7b387a8b697a693a68576a376b2768276a6b5b675a673706397628762)) = box5382_15_gram26_run0 := by decide +kernel

private def box5382_15_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram26_run0.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673a17381629832713085b7a3b7b6a795a765a7b3a7b387a8b697a693a68576a376))).map Grid.toRows)
private def box5382_15_gram26_run8 : Option (Grid 12) := box5382_15_gram26_run8Rows.map Grid.ofRows
private theorem box5382_15_gram26_run8_eq : (box5382_15_gram26_run0.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673a17381629832713085b7a3b7b6a795a765a7b3a7b387a8b697a693a68576a376)) = box5382_15_gram26_run8 := by decide +kernel

private def box5382_15_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram26_run8.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673a17381629832713085b7a3b7b6a795a7))).map Grid.toRows)
private def box5382_15_gram26_run16 : Option (Grid 12) := box5382_15_gram26_run16Rows.map Grid.ofRows
private theorem box5382_15_gram26_run16_eq : (box5382_15_gram26_run8.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673a17381629832713085b7a3b7b6a795a7)) = box5382_15_gram26_run16 := by decide +kernel

private def box5382_15_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram26_run16.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673))).map Grid.toRows)
private def box5382_15_gram26_run24 : Option (Grid 12) := box5382_15_gram26_run24Rows.map Grid.ofRows
private theorem box5382_15_gram26_run24_eq : (box5382_15_gram26_run16.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673)) = box5382_15_gram26_run24 := by decide +kernel

private def box5382_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram26_run24.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5))).map Grid.toRows)
private def box5382_15_gram26_run32 : Option (Grid 12) := box5382_15_gram26_run32Rows.map Grid.ofRows
private theorem box5382_15_gram26_run32_eq : (box5382_15_gram26_run24.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5)) = box5382_15_gram26_run32 := by decide +kernel

private def box5382_15_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram26_run32.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7))).map Grid.toRows)
private def box5382_15_gram26_run40 : Option (Grid 12) := box5382_15_gram26_run40Rows.map Grid.ofRows
private theorem box5382_15_gram26_run40_eq : (box5382_15_gram26_run32.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7)) = box5382_15_gram26_run40 := by decide +kernel

private def box5382_15_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram26_run40.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a1538143519281628352913243212130))).map Grid.toRows)
private def box5382_15_gram26_run48 : Option (Grid 12) := box5382_15_gram26_run48Rows.map Grid.ofRows
private theorem box5382_15_gram26_run48_eq : (box5382_15_gram26_run40.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a1538143519281628352913243212130)) = box5382_15_gram26_run48 := by decide +kernel

private def box5382_15_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram26_run48.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673))).map Grid.toRows)
private def box5382_15_gram26_run56 : Option (Grid 12) := box5382_15_gram26_run56Rows.map Grid.ofRows
private theorem box5382_15_gram26_run56_eq : (box5382_15_gram26_run48.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b5a6b5b68581949184a673)) = box5382_15_gram26_run56 := by decide +kernel

private def box5382_15_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram26_run56.bind (run row5382Orientation.signs 3 0xa18771a6a896))).map Grid.toRows)
private def box5382_15_gram26_run64 : Option (Grid 12) := box5382_15_gram26_run64Rows.map Grid.ofRows
private theorem box5382_15_gram26_run64_eq : (box5382_15_gram26_run56.bind (run row5382Orientation.signs 3 0xa18771a6a896)) = box5382_15_gram26_run64 := by decide +kernel

private theorem box5382_15_gram26_run : box5382_15_gram18_right.bind (run row5382Orientation.signs 67 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673a17381629832713085b7a3b7b6a795a765a7b3a7b387a8b697a693a68576a376b2768276a6b5b675a673706397628762) = box5382_15_gram26_run64 :=
  run_from_eq row5382Orientation.signs 8 59 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673a17381629832713085b7a3b7b6a795a765a7b3a7b387a8b697a693a68576a376b2768276a6b5b675a673706397628762 box5382_15_gram26_run0_eq (run_from_eq row5382Orientation.signs 8 51 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673a17381629832713085b7a3b7b6a795a765a7b3a7b387a8b697a693a68576a376 box5382_15_gram26_run8_eq (run_from_eq row5382Orientation.signs 8 43 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673a17381629832713085b7a3b7b6a795a7 box5382_15_gram26_run16_eq (run_from_eq row5382Orientation.signs 8 35 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673 box5382_15_gram26_run24_eq (run_from_eq row5382Orientation.signs 8 27 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5 box5382_15_gram26_run32_eq (run_from_eq row5382Orientation.signs 8 19 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7 box5382_15_gram26_run40_eq (run_from_eq row5382Orientation.signs 8 11 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a1538143519281628352913243212130 box5382_15_gram26_run48_eq (run_from_eq row5382Orientation.signs 8 3 0xa18771a6a896a196a8b587b5a6b5b68581949184a673 box5382_15_gram26_run56_eq (box5382_15_gram26_run64_eq))))))))

def box5382_15_gram26 : Tree 12 := .close 67 0xa18771a6a896a196a8b587b5a6b5b68581949184a673a153814351928162835291324321213085ba42b885b7a3b753b795a765a7b3a7b38798a6a8963296a3769376a8b587b5a6b576b597a5a875b2659184b483a673a17381629832713085b7a3b7b6a795a765a7b3a7b387a8b697a693a68576a376b2768276a6b5b675a673706397628762
private theorem box5382_15_gram26_checked : box5382_15_gram26.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box5382_15_gram26_run (by decide +kernel)

def box5382_15_gram18 : Tree 12 := .split 2 0x438176b5 6 7 (130111151532170) box5382_15_gram19 box5382_15_gram26
private theorem box5382_15_gram18_checked : box5382_15_gram18.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box5382_15_gram18_run box5382_15_gram18_left_eq box5382_15_gram18_right_eq box5382_15_gram19_checked box5382_15_gram26_checked

private def box5382_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram17_right.bind (run row5382Orientation.signs 8 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673b07370636053b162b06285b7a3b753b7b6a795a765a7b3a7b38797a68576a37687b5a6b576b5b6759765b26585625062))).map Grid.toRows)
private def box5382_15_gram27_run0 : Option (Grid 12) := box5382_15_gram27_run0Rows.map Grid.ofRows
private theorem box5382_15_gram27_run0_eq : (box5382_15_gram17_right.bind (run row5382Orientation.signs 8 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673b07370636053b162b06285b7a3b753b7b6a795a765a7b3a7b38797a68576a37687b5a6b576b5b6759765b26585625062)) = box5382_15_gram27_run0 := by decide +kernel

private def box5382_15_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram27_run0.bind (run row5382Orientation.signs 8 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673b07370636053b162b06285b7a3b753b7b6a795a765a7b3a7b38797a68576a376))).map Grid.toRows)
private def box5382_15_gram27_run8 : Option (Grid 12) := box5382_15_gram27_run8Rows.map Grid.ofRows
private theorem box5382_15_gram27_run8_eq : (box5382_15_gram27_run0.bind (run row5382Orientation.signs 8 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673b07370636053b162b06285b7a3b753b7b6a795a765a7b3a7b38797a68576a376)) = box5382_15_gram27_run8 := by decide +kernel

private def box5382_15_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram27_run8.bind (run row5382Orientation.signs 8 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673b07370636053b162b06285b7a3b753b7))).map Grid.toRows)
private def box5382_15_gram27_run16 : Option (Grid 12) := box5382_15_gram27_run16Rows.map Grid.ofRows
private theorem box5382_15_gram27_run16_eq : (box5382_15_gram27_run8.bind (run row5382Orientation.signs 8 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673b07370636053b162b06285b7a3b753b7)) = box5382_15_gram27_run16 := by decide +kernel

private def box5382_15_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram27_run16.bind (run row5382Orientation.signs 8 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673))).map Grid.toRows)
private def box5382_15_gram27_run24 : Option (Grid 12) := box5382_15_gram27_run24Rows.map Grid.ofRows
private theorem box5382_15_gram27_run24_eq : (box5382_15_gram27_run16.bind (run row5382Orientation.signs 8 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673)) = box5382_15_gram27_run24 := by decide +kernel

private def box5382_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram27_run24.bind (run row5382Orientation.signs 8 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5))).map Grid.toRows)
private def box5382_15_gram27_run32 : Option (Grid 12) := box5382_15_gram27_run32Rows.map Grid.ofRows
private theorem box5382_15_gram27_run32_eq : (box5382_15_gram27_run24.bind (run row5382Orientation.signs 8 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5)) = box5382_15_gram27_run32 := by decide +kernel

private def box5382_15_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram27_run32.bind (run row5382Orientation.signs 7 0x30b1b351b031b370b13051305320))).map Grid.toRows)
private def box5382_15_gram27_run40 : Option (Grid 12) := box5382_15_gram27_run40Rows.map Grid.ofRows
private theorem box5382_15_gram27_run40_eq : (box5382_15_gram27_run32.bind (run row5382Orientation.signs 7 0x30b1b351b031b370b13051305320)) = box5382_15_gram27_run40 := by decide +kernel

private theorem box5382_15_gram27_run : box5382_15_gram17_right.bind (run row5382Orientation.signs 47 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673b07370636053b162b06285b7a3b753b7b6a795a765a7b3a7b38797a68576a37687b5a6b576b5b6759765b26585625062) = box5382_15_gram27_run40 :=
  run_from_eq row5382Orientation.signs 8 39 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673b07370636053b162b06285b7a3b753b7b6a795a765a7b3a7b38797a68576a37687b5a6b576b5b6759765b26585625062 box5382_15_gram27_run0_eq (run_from_eq row5382Orientation.signs 8 31 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673b07370636053b162b06285b7a3b753b7b6a795a765a7b3a7b38797a68576a376 box5382_15_gram27_run8_eq (run_from_eq row5382Orientation.signs 8 23 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673b07370636053b162b06285b7a3b753b7 box5382_15_gram27_run16_eq (run_from_eq row5382Orientation.signs 8 15 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673 box5382_15_gram27_run24_eq (run_from_eq row5382Orientation.signs 8 7 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5 box5382_15_gram27_run32_eq (box5382_15_gram27_run40_eq)))))

def box5382_15_gram27 : Tree 12 := .close 47 0x30b1b351b031b370b13051305320512053b732b750b7b3a7b387a37687b5a6b576b572b5b2a5a295b075b265a673b07370636053b162b06285b7a3b753b7b6a795a765a7b3a7b38797a68576a37687b5a6b576b5b6759765b26585625062
private theorem box5382_15_gram27_checked : box5382_15_gram27.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box5382_15_gram27_run (by decide +kernel)

def box5382_15_gram17 : Tree 12 := .split 12 0x827665a776b5b6a765a7b183a67385b7a3b7b38770638762 5 6 (69470013239249) box5382_15_gram18 box5382_15_gram27
private theorem box5382_15_gram17_checked : box5382_15_gram17.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box5382_15_gram17_run box5382_15_gram17_left_eq box5382_15_gram17_right_eq box5382_15_gram18_checked box5382_15_gram27_checked

def box5382_15_gram1 : Tree 12 := .split 20 0x603232102130321032612130321032612130321032612130321032612130321076b5326121303210 6 7 (102636886411212) box5382_15_gram2 box5382_15_gram17
private theorem box5382_15_gram1_checked : box5382_15_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_15_gram1_run box5382_15_gram1_left_eq box5382_15_gram1_right_eq box5382_15_gram2_checked box5382_15_gram17_checked

private def box5382_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_15_gram0_right.bind (run row5382Orientation.signs 8 0x31505130531051965162506260526032))).map Grid.toRows)
private def box5382_15_gram28_run0 : Option (Grid 12) := box5382_15_gram28_run0Rows.map Grid.ofRows
private theorem box5382_15_gram28_run0_eq : (box5382_15_gram0_right.bind (run row5382Orientation.signs 8 0x31505130531051965162506260526032)) = box5382_15_gram28_run0 := by decide +kernel

private theorem box5382_15_gram28_run : box5382_15_gram0_right.bind (run row5382Orientation.signs 8 0x31505130531051965162506260526032) = box5382_15_gram28_run0 :=
  box5382_15_gram28_run0_eq

def box5382_15_gram28 : Tree 12 := .close 8 0x31505130531051965162506260526032
private theorem box5382_15_gram28_checked : box5382_15_gram28.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_15_gram28_run (by decide +kernel)

def box5382_15_gram0 : Tree 12 := .split 14 0x32612130321065a7326121303210326121303210a295516332612130 5 6 (112834029153173) box5382_15_gram1 box5382_15_gram28
private theorem box5382_15_gram0_checked : box5382_15_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_15_start = true :=
  Tree.checkToFrom_split_eq box5382_15_gram0_run box5382_15_gram0_left_eq box5382_15_gram0_right_eq box5382_15_gram1_checked box5382_15_gram28_checked

def box5382_15 : CoherenceTree 12 := .box box5382_15_gram0

theorem box5382_15_checked : box5382_15.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box5382_15_gram0)
    box5382_15_start_eq box5382_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
