module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box5382_13_start : Option (Grid 12) := box5382_13_startRows.map Grid.ofRows
private theorem box5382_13_start_eq : (some (angleStart row5382Pattern row5382Cuts (208590549928640, 208959985835573))) = box5382_13_start := by decide +kernel

private def box5382_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_start.bind (run row5382Orientation.signs 8 0x21303210a29532612130516365723261213051203210))).map Grid.toRows)
private def box5382_13_gram0_run0 : Option (Grid 12) := box5382_13_gram0_run0Rows.map Grid.ofRows
private theorem box5382_13_gram0_run0_eq : (box5382_13_start.bind (run row5382Orientation.signs 8 0x21303210a29532612130516365723261213051203210)) = box5382_13_gram0_run0 := by decide +kernel

private def box5382_13_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram0_run0.bind (run row5382Orientation.signs 3 0x21303210a295))).map Grid.toRows)
private def box5382_13_gram0_run8 : Option (Grid 12) := box5382_13_gram0_run8Rows.map Grid.ofRows
private theorem box5382_13_gram0_run8_eq : (box5382_13_gram0_run0.bind (run row5382Orientation.signs 3 0x21303210a295)) = box5382_13_gram0_run8 := by decide +kernel

private theorem box5382_13_gram0_run : box5382_13_start.bind (run row5382Orientation.signs 11 0x21303210a29532612130516365723261213051203210) = box5382_13_gram0_run8 :=
  run_from_eq row5382Orientation.signs 8 3 0x21303210a29532612130516365723261213051203210 box5382_13_gram0_run0_eq (box5382_13_gram0_run8_eq)

private def box5382_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram0_run8 0 0 5 6 (113807947509048) false).map Grid.toRows)
private def box5382_13_gram0_left : Option (Grid 12) := box5382_13_gram0_leftRows.map Grid.ofRows
private theorem box5382_13_gram0_left_eq : splitChild? row5382Orientation.signs box5382_13_gram0_run8 0 0 5 6 (113807947509048) false = box5382_13_gram0_left := by decide +kernel

private def box5382_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram0_run8 0 0 5 6 (113807947509048) true).map Grid.toRows)
private def box5382_13_gram0_right : Option (Grid 12) := box5382_13_gram0_rightRows.map Grid.ofRows
private theorem box5382_13_gram0_right_eq : splitChild? row5382Orientation.signs box5382_13_gram0_run8 0 0 5 6 (113807947509048) true = box5382_13_gram0_right := by decide +kernel

private def box5382_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram0_left.bind (run row5382Orientation.signs 8 0x603232102130321032612130321032612130321032612130321032612130321076b53261))).map Grid.toRows)
private def box5382_13_gram1_run0 : Option (Grid 12) := box5382_13_gram1_run0Rows.map Grid.ofRows
private theorem box5382_13_gram1_run0_eq : (box5382_13_gram0_left.bind (run row5382Orientation.signs 8 0x603232102130321032612130321032612130321032612130321032612130321076b53261)) = box5382_13_gram1_run0 := by decide +kernel

private def box5382_13_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram1_run0.bind (run row5382Orientation.signs 8 0x6032321021303210326121303210326121303210))).map Grid.toRows)
private def box5382_13_gram1_run8 : Option (Grid 12) := box5382_13_gram1_run8Rows.map Grid.ofRows
private theorem box5382_13_gram1_run8_eq : (box5382_13_gram1_run0.bind (run row5382Orientation.signs 8 0x6032321021303210326121303210326121303210)) = box5382_13_gram1_run8 := by decide +kernel

private def box5382_13_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram1_run8.bind (run row5382Orientation.signs 2 0x60323210))).map Grid.toRows)
private def box5382_13_gram1_run16 : Option (Grid 12) := box5382_13_gram1_run16Rows.map Grid.ofRows
private theorem box5382_13_gram1_run16_eq : (box5382_13_gram1_run8.bind (run row5382Orientation.signs 2 0x60323210)) = box5382_13_gram1_run16 := by decide +kernel

private theorem box5382_13_gram1_run : box5382_13_gram0_left.bind (run row5382Orientation.signs 18 0x603232102130321032612130321032612130321032612130321032612130321076b53261) = box5382_13_gram1_run16 :=
  run_from_eq row5382Orientation.signs 8 10 0x603232102130321032612130321032612130321032612130321032612130321076b53261 box5382_13_gram1_run0_eq (run_from_eq row5382Orientation.signs 8 2 0x6032321021303210326121303210326121303210 box5382_13_gram1_run8_eq (box5382_13_gram1_run16_eq))

private def box5382_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram1_run16 0 0 6 7 (103463841010005) false).map Grid.toRows)
private def box5382_13_gram1_left : Option (Grid 12) := box5382_13_gram1_leftRows.map Grid.ofRows
private theorem box5382_13_gram1_left_eq : splitChild? row5382Orientation.signs box5382_13_gram1_run16 0 0 6 7 (103463841010005) false = box5382_13_gram1_left := by decide +kernel

private def box5382_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram1_run16 0 0 6 7 (103463841010005) true).map Grid.toRows)
private def box5382_13_gram1_right : Option (Grid 12) := box5382_13_gram1_rightRows.map Grid.ofRows
private theorem box5382_13_gram1_right_eq : splitChild? row5382Orientation.signs box5382_13_gram1_run16 0 0 6 7 (103463841010005) true = box5382_13_gram1_right := by decide +kernel

private theorem box5382_13_gram2_run : box5382_13_gram1_left.bind (run row5382Orientation.signs 0 0x0) = box5382_13_gram1_left :=
  run_from_zero row5382Orientation.signs 0 box5382_13_gram1_left

private def box5382_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram1_left 0 0 5 6 (70745119805688) false).map Grid.toRows)
private def box5382_13_gram2_left : Option (Grid 12) := box5382_13_gram2_leftRows.map Grid.ofRows
private theorem box5382_13_gram2_left_eq : splitChild? row5382Orientation.signs box5382_13_gram1_left 0 0 5 6 (70745119805688) false = box5382_13_gram2_left := by decide +kernel

private def box5382_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram1_left 0 0 5 6 (70745119805688) true).map Grid.toRows)
private def box5382_13_gram2_right : Option (Grid 12) := box5382_13_gram2_rightRows.map Grid.ofRows
private theorem box5382_13_gram2_right_eq : splitChild? row5382Orientation.signs box5382_13_gram1_left 0 0 5 6 (70745119805688) true = box5382_13_gram2_right := by decide +kernel

private theorem box5382_13_gram3_run : box5382_13_gram2_left.bind (run row5382Orientation.signs 0 0x0) = box5382_13_gram2_left :=
  run_from_zero row5382Orientation.signs 0 box5382_13_gram2_left

private def box5382_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram2_left 0 0 6 7 (67573801576036) false).map Grid.toRows)
private def box5382_13_gram3_left : Option (Grid 12) := box5382_13_gram3_leftRows.map Grid.ofRows
private theorem box5382_13_gram3_left_eq : splitChild? row5382Orientation.signs box5382_13_gram2_left 0 0 6 7 (67573801576036) false = box5382_13_gram3_left := by decide +kernel

private def box5382_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram2_left 0 0 6 7 (67573801576036) true).map Grid.toRows)
private def box5382_13_gram3_right : Option (Grid 12) := box5382_13_gram3_rightRows.map Grid.ofRows
private theorem box5382_13_gram3_right_eq : splitChild? row5382Orientation.signs box5382_13_gram2_left 0 0 6 7 (67573801576036) true = box5382_13_gram3_right := by decide +kernel

private def box5382_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram3_left.bind (run row5382Orientation.signs 8 0x321021737263326076307130706360727162))).map Grid.toRows)
private def box5382_13_gram4_run0 : Option (Grid 12) := box5382_13_gram4_run0Rows.map Grid.ofRows
private theorem box5382_13_gram4_run0_eq : (box5382_13_gram3_left.bind (run row5382Orientation.signs 8 0x321021737263326076307130706360727162)) = box5382_13_gram4_run0 := by decide +kernel

private def box5382_13_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram4_run0.bind (run row5382Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5382_13_gram4_run8 : Option (Grid 12) := box5382_13_gram4_run8Rows.map Grid.ofRows
private theorem box5382_13_gram4_run8_eq : (box5382_13_gram4_run0.bind (run row5382Orientation.signs 1 0x3210)) = box5382_13_gram4_run8 := by decide +kernel

private theorem box5382_13_gram4_run : box5382_13_gram3_left.bind (run row5382Orientation.signs 9 0x321021737263326076307130706360727162) = box5382_13_gram4_run8 :=
  run_from_eq row5382Orientation.signs 8 1 0x321021737263326076307130706360727162 box5382_13_gram4_run0_eq (box5382_13_gram4_run8_eq)

def box5382_13_gram4 : Tree 12 := .close 9 0x321021737263326076307130706360727162
private theorem box5382_13_gram4_checked : box5382_13_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_13_gram4_run (by decide +kernel)

private def box5382_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram3_right.bind (run row5382Orientation.signs 1 0x6072))).map Grid.toRows)
private def box5382_13_gram5_run0 : Option (Grid 12) := box5382_13_gram5_run0Rows.map Grid.ofRows
private theorem box5382_13_gram5_run0_eq : (box5382_13_gram3_right.bind (run row5382Orientation.signs 1 0x6072)) = box5382_13_gram5_run0 := by decide +kernel

private theorem box5382_13_gram5_run : box5382_13_gram3_right.bind (run row5382Orientation.signs 1 0x6072) = box5382_13_gram5_run0 :=
  box5382_13_gram5_run0_eq

private def box5382_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram5_run0 0 0 5 6 (49213705954008) false).map Grid.toRows)
private def box5382_13_gram5_left : Option (Grid 12) := box5382_13_gram5_leftRows.map Grid.ofRows
private theorem box5382_13_gram5_left_eq : splitChild? row5382Orientation.signs box5382_13_gram5_run0 0 0 5 6 (49213705954008) false = box5382_13_gram5_left := by decide +kernel

private def box5382_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram5_run0 0 0 5 6 (49213705954008) true).map Grid.toRows)
private def box5382_13_gram5_right : Option (Grid 12) := box5382_13_gram5_rightRows.map Grid.ofRows
private theorem box5382_13_gram5_right_eq : splitChild? row5382Orientation.signs box5382_13_gram5_run0 0 0 5 6 (49213705954008) true = box5382_13_gram5_right := by decide +kernel

private def box5382_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram5_left.bind (run row5382Orientation.signs 8 0x95862130321085b7879698322130321021303296b976937697a295a2b062a2b5b265826597a6b675a675))).map Grid.toRows)
private def box5382_13_gram6_run0 : Option (Grid 12) := box5382_13_gram6_run0Rows.map Grid.ofRows
private theorem box5382_13_gram6_run0_eq : (box5382_13_gram5_left.bind (run row5382Orientation.signs 8 0x95862130321085b7879698322130321021303296b976937697a295a2b062a2b5b265826597a6b675a675)) = box5382_13_gram6_run0 := by decide +kernel

private def box5382_13_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram6_run0.bind (run row5382Orientation.signs 8 0x95862130321085b7879698322130321021303296b976937697a2))).map Grid.toRows)
private def box5382_13_gram6_run8 : Option (Grid 12) := box5382_13_gram6_run8Rows.map Grid.ofRows
private theorem box5382_13_gram6_run8_eq : (box5382_13_gram6_run0.bind (run row5382Orientation.signs 8 0x95862130321085b7879698322130321021303296b976937697a2)) = box5382_13_gram6_run8 := by decide +kernel

private def box5382_13_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram6_run8.bind (run row5382Orientation.signs 5 0x95862130321085b78796))).map Grid.toRows)
private def box5382_13_gram6_run16 : Option (Grid 12) := box5382_13_gram6_run16Rows.map Grid.ofRows
private theorem box5382_13_gram6_run16_eq : (box5382_13_gram6_run8.bind (run row5382Orientation.signs 5 0x95862130321085b78796)) = box5382_13_gram6_run16 := by decide +kernel

private theorem box5382_13_gram6_run : box5382_13_gram5_left.bind (run row5382Orientation.signs 21 0x95862130321085b7879698322130321021303296b976937697a295a2b062a2b5b265826597a6b675a675) = box5382_13_gram6_run16 :=
  run_from_eq row5382Orientation.signs 8 13 0x95862130321085b7879698322130321021303296b976937697a295a2b062a2b5b265826597a6b675a675 box5382_13_gram6_run0_eq (run_from_eq row5382Orientation.signs 8 5 0x95862130321085b7879698322130321021303296b976937697a2 box5382_13_gram6_run8_eq (box5382_13_gram6_run16_eq))

private def box5382_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram6_run16 0 0 6 7 (85518821293020) false).map Grid.toRows)
private def box5382_13_gram6_left : Option (Grid 12) := box5382_13_gram6_leftRows.map Grid.ofRows
private theorem box5382_13_gram6_left_eq : splitChild? row5382Orientation.signs box5382_13_gram6_run16 0 0 6 7 (85518821293020) false = box5382_13_gram6_left := by decide +kernel

private def box5382_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram6_run16 0 0 6 7 (85518821293020) true).map Grid.toRows)
private def box5382_13_gram6_right : Option (Grid 12) := box5382_13_gram6_rightRows.map Grid.ofRows
private theorem box5382_13_gram6_right_eq : splitChild? row5382Orientation.signs box5382_13_gram6_run16 0 0 6 7 (85518821293020) true = box5382_13_gram6_right := by decide +kernel

private def box5382_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram6_left.bind (run row5382Orientation.signs 8 0xba92b9a092baa2b9b986a0769076a2b5b975b675a675b275b0657263a06370635063607260323210))).map Grid.toRows)
private def box5382_13_gram7_run0 : Option (Grid 12) := box5382_13_gram7_run0Rows.map Grid.ofRows
private theorem box5382_13_gram7_run0_eq : (box5382_13_gram6_left.bind (run row5382Orientation.signs 8 0xba92b9a092baa2b9b986a0769076a2b5b975b675a675b275b0657263a06370635063607260323210)) = box5382_13_gram7_run0 := by decide +kernel

private def box5382_13_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram7_run0.bind (run row5382Orientation.signs 8 0xba92b9a092baa2b9b986a0769076a2b5b975b675a675b275))).map Grid.toRows)
private def box5382_13_gram7_run8 : Option (Grid 12) := box5382_13_gram7_run8Rows.map Grid.ofRows
private theorem box5382_13_gram7_run8_eq : (box5382_13_gram7_run0.bind (run row5382Orientation.signs 8 0xba92b9a092baa2b9b986a0769076a2b5b975b675a675b275)) = box5382_13_gram7_run8 := by decide +kernel

private def box5382_13_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram7_run8.bind (run row5382Orientation.signs 4 0xba92b9a092baa2b9))).map Grid.toRows)
private def box5382_13_gram7_run16 : Option (Grid 12) := box5382_13_gram7_run16Rows.map Grid.ofRows
private theorem box5382_13_gram7_run16_eq : (box5382_13_gram7_run8.bind (run row5382Orientation.signs 4 0xba92b9a092baa2b9)) = box5382_13_gram7_run16 := by decide +kernel

private theorem box5382_13_gram7_run : box5382_13_gram6_left.bind (run row5382Orientation.signs 20 0xba92b9a092baa2b9b986a0769076a2b5b975b675a675b275b0657263a06370635063607260323210) = box5382_13_gram7_run16 :=
  run_from_eq row5382Orientation.signs 8 12 0xba92b9a092baa2b9b986a0769076a2b5b975b675a675b275b0657263a06370635063607260323210 box5382_13_gram7_run0_eq (run_from_eq row5382Orientation.signs 8 4 0xba92b9a092baa2b9b986a0769076a2b5b975b675a675b275 box5382_13_gram7_run8_eq (box5382_13_gram7_run16_eq))

def box5382_13_gram7 : Tree 12 := .close 20 0xba92b9a092baa2b9b986a0769076a2b5b975b675a675b275b0657263a06370635063607260323210
private theorem box5382_13_gram7_checked : box5382_13_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box5382_13_gram7_run (by decide +kernel)

private def box5382_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram6_right.bind (run row5382Orientation.signs 8 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b062806298326032403197ba92baa6b985b7a89687963296b986937682769076a2b5b975b675a675b27572637063603243813210))).map Grid.toRows)
private def box5382_13_gram8_run0 : Option (Grid 12) := box5382_13_gram8_run0Rows.map Grid.ofRows
private theorem box5382_13_gram8_run0_eq : (box5382_13_gram6_right.bind (run row5382Orientation.signs 8 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b062806298326032403197ba92baa6b985b7a89687963296b986937682769076a2b5b975b675a675b27572637063603243813210)) = box5382_13_gram8_run0 := by decide +kernel

private def box5382_13_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram8_run0.bind (run row5382Orientation.signs 8 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b062806298326032403197ba92baa6b985b7a89687963296b986937682769076a2b5b975))).map Grid.toRows)
private def box5382_13_gram8_run8 : Option (Grid 12) := box5382_13_gram8_run8Rows.map Grid.ofRows
private theorem box5382_13_gram8_run8_eq : (box5382_13_gram8_run0.bind (run row5382Orientation.signs 8 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b062806298326032403197ba92baa6b985b7a89687963296b986937682769076a2b5b975)) = box5382_13_gram8_run8 := by decide +kernel

private def box5382_13_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram8_run8.bind (run row5382Orientation.signs 8 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b062806298326032403197ba92baa6b985b7a896))).map Grid.toRows)
private def box5382_13_gram8_run16 : Option (Grid 12) := box5382_13_gram8_run16Rows.map Grid.ofRows
private theorem box5382_13_gram8_run16_eq : (box5382_13_gram8_run8.bind (run row5382Orientation.signs 8 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b062806298326032403197ba92baa6b985b7a896)) = box5382_13_gram8_run16 := by decide +kernel

private def box5382_13_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram8_run16.bind (run row5382Orientation.signs 8 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b0628062))).map Grid.toRows)
private def box5382_13_gram8_run24 : Option (Grid 12) := box5382_13_gram8_run24Rows.map Grid.ofRows
private theorem box5382_13_gram8_run24_eq : (box5382_13_gram8_run16.bind (run row5382Orientation.signs 8 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b0628062)) = box5382_13_gram8_run24 := by decide +kernel

private def box5382_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram8_run24.bind (run row5382Orientation.signs 8 0xb0a8a8b7a0b780b7b097a89687969076a87587658094))).map Grid.toRows)
private def box5382_13_gram8_run32 : Option (Grid 12) := box5382_13_gram8_run32Rows.map Grid.ofRows
private theorem box5382_13_gram8_run32_eq : (box5382_13_gram8_run24.bind (run row5382Orientation.signs 8 0xb0a8a8b7a0b780b7b097a89687969076a87587658094)) = box5382_13_gram8_run32 := by decide +kernel

private def box5382_13_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram8_run32.bind (run row5382Orientation.signs 3 0xb0a8a8b7a0b7))).map Grid.toRows)
private def box5382_13_gram8_run40 : Option (Grid 12) := box5382_13_gram8_run40Rows.map Grid.ofRows
private theorem box5382_13_gram8_run40_eq : (box5382_13_gram8_run32.bind (run row5382Orientation.signs 3 0xb0a8a8b7a0b7)) = box5382_13_gram8_run40 := by decide +kernel

private theorem box5382_13_gram8_run : box5382_13_gram6_right.bind (run row5382Orientation.signs 43 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b062806298326032403197ba92baa6b985b7a89687963296b986937682769076a2b5b975b675a675b27572637063603243813210) = box5382_13_gram8_run40 :=
  run_from_eq row5382Orientation.signs 8 35 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b062806298326032403197ba92baa6b985b7a89687963296b986937682769076a2b5b975b675a675b27572637063603243813210 box5382_13_gram8_run0_eq (run_from_eq row5382Orientation.signs 8 27 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b062806298326032403197ba92baa6b985b7a89687963296b986937682769076a2b5b975 box5382_13_gram8_run8_eq (run_from_eq row5382Orientation.signs 8 19 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b062806298326032403197ba92baa6b985b7a896 box5382_13_gram8_run16_eq (run_from_eq row5382Orientation.signs 8 11 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b0628062 box5382_13_gram8_run24_eq (run_from_eq row5382Orientation.signs 8 3 0xb0a8a8b7a0b780b7b097a89687969076a87587658094 box5382_13_gram8_run32_eq (box5382_13_gram8_run40_eq)))))

def box5382_13_gram8 : Tree 12 := .close 43 0xb0a8a8b7a0b780b7b097a89687969076a875876580949763a0637063907260729362b062806298326032403197ba92baa6b985b7a89687963296b986937682769076a2b5b975b675a675b27572637063603243813210
private theorem box5382_13_gram8_checked : box5382_13_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box5382_13_gram8_run (by decide +kernel)

def box5382_13_gram6 : Tree 12 := .split 21 0x95862130321085b7879698322130321021303296b976937697a295a2b062a2b5b265826597a6b675a675 6 7 (85518821293020) box5382_13_gram7 box5382_13_gram8
private theorem box5382_13_gram6_checked : box5382_13_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box5382_13_gram6_run box5382_13_gram6_left_eq box5382_13_gram6_right_eq box5382_13_gram7_checked box5382_13_gram8_checked

private theorem box5382_13_gram9_run : box5382_13_gram5_right.bind (run row5382Orientation.signs 0 0x0) = box5382_13_gram5_right :=
  run_from_zero row5382Orientation.signs 0 box5382_13_gram5_right

private def box5382_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram5_right 0 0 6 7 (85518821293020) false).map Grid.toRows)
private def box5382_13_gram9_left : Option (Grid 12) := box5382_13_gram9_leftRows.map Grid.ofRows
private theorem box5382_13_gram9_left_eq : splitChild? row5382Orientation.signs box5382_13_gram5_right 0 0 6 7 (85518821293020) false = box5382_13_gram9_left := by decide +kernel

private def box5382_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram5_right 0 0 6 7 (85518821293020) true).map Grid.toRows)
private def box5382_13_gram9_right : Option (Grid 12) := box5382_13_gram9_rightRows.map Grid.ofRows
private theorem box5382_13_gram9_right_eq : splitChild? row5382Orientation.signs box5382_13_gram5_right 0 0 6 7 (85518821293020) true = box5382_13_gram9_right := by decide +kernel

private def box5382_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram9_left.bind (run row5382Orientation.signs 5 0x31203276726332606072))).map Grid.toRows)
private def box5382_13_gram10_run0 : Option (Grid 12) := box5382_13_gram10_run0Rows.map Grid.ofRows
private theorem box5382_13_gram10_run0_eq : (box5382_13_gram9_left.bind (run row5382Orientation.signs 5 0x31203276726332606072)) = box5382_13_gram10_run0 := by decide +kernel

private theorem box5382_13_gram10_run : box5382_13_gram9_left.bind (run row5382Orientation.signs 5 0x31203276726332606072) = box5382_13_gram10_run0 :=
  box5382_13_gram10_run0_eq

def box5382_13_gram10 : Tree 12 := .close 5 0x31203276726332606072
private theorem box5382_13_gram10_checked : box5382_13_gram10.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box5382_13_gram10_run (by decide +kernel)

private def box5382_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram9_right.bind (run row5382Orientation.signs 8 0x32b5b375b275b2656573726353623260321060726032213032a7726570636072a2b572b5b265a3b7b3a7b387a3765376b675a6758762))).map Grid.toRows)
private def box5382_13_gram11_run0 : Option (Grid 12) := box5382_13_gram11_run0Rows.map Grid.ofRows
private theorem box5382_13_gram11_run0_eq : (box5382_13_gram9_right.bind (run row5382Orientation.signs 8 0x32b5b375b275b2656573726353623260321060726032213032a7726570636072a2b572b5b265a3b7b3a7b387a3765376b675a6758762)) = box5382_13_gram11_run0 := by decide +kernel

private def box5382_13_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram11_run0.bind (run row5382Orientation.signs 8 0x32b5b375b275b2656573726353623260321060726032213032a7726570636072a2b572b5b265))).map Grid.toRows)
private def box5382_13_gram11_run8 : Option (Grid 12) := box5382_13_gram11_run8Rows.map Grid.ofRows
private theorem box5382_13_gram11_run8_eq : (box5382_13_gram11_run0.bind (run row5382Orientation.signs 8 0x32b5b375b275b2656573726353623260321060726032213032a7726570636072a2b572b5b265)) = box5382_13_gram11_run8 := by decide +kernel

private def box5382_13_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram11_run8.bind (run row5382Orientation.signs 8 0x32b5b375b275b2656573726353623260321060726032))).map Grid.toRows)
private def box5382_13_gram11_run16 : Option (Grid 12) := box5382_13_gram11_run16Rows.map Grid.ofRows
private theorem box5382_13_gram11_run16_eq : (box5382_13_gram11_run8.bind (run row5382Orientation.signs 8 0x32b5b375b275b2656573726353623260321060726032)) = box5382_13_gram11_run16 := by decide +kernel

private def box5382_13_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram11_run16.bind (run row5382Orientation.signs 3 0x32b5b375b275))).map Grid.toRows)
private def box5382_13_gram11_run24 : Option (Grid 12) := box5382_13_gram11_run24Rows.map Grid.ofRows
private theorem box5382_13_gram11_run24_eq : (box5382_13_gram11_run16.bind (run row5382Orientation.signs 3 0x32b5b375b275)) = box5382_13_gram11_run24 := by decide +kernel

private theorem box5382_13_gram11_run : box5382_13_gram9_right.bind (run row5382Orientation.signs 27 0x32b5b375b275b2656573726353623260321060726032213032a7726570636072a2b572b5b265a3b7b3a7b387a3765376b675a6758762) = box5382_13_gram11_run24 :=
  run_from_eq row5382Orientation.signs 8 19 0x32b5b375b275b2656573726353623260321060726032213032a7726570636072a2b572b5b265a3b7b3a7b387a3765376b675a6758762 box5382_13_gram11_run0_eq (run_from_eq row5382Orientation.signs 8 11 0x32b5b375b275b2656573726353623260321060726032213032a7726570636072a2b572b5b265 box5382_13_gram11_run8_eq (run_from_eq row5382Orientation.signs 8 3 0x32b5b375b275b2656573726353623260321060726032 box5382_13_gram11_run16_eq (box5382_13_gram11_run24_eq)))

def box5382_13_gram11 : Tree 12 := .close 27 0x32b5b375b275b2656573726353623260321060726032213032a7726570636072a2b572b5b265a3b7b3a7b387a3765376b675a6758762
private theorem box5382_13_gram11_checked : box5382_13_gram11.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box5382_13_gram11_run (by decide +kernel)

def box5382_13_gram9 : Tree 12 := .split 0 0x0 6 7 (85518821293020) box5382_13_gram10 box5382_13_gram11
private theorem box5382_13_gram9_checked : box5382_13_gram9.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box5382_13_gram9_run box5382_13_gram9_left_eq box5382_13_gram9_right_eq box5382_13_gram10_checked box5382_13_gram11_checked

def box5382_13_gram5 : Tree 12 := .split 1 0x6072 5 6 (49213705954008) box5382_13_gram6 box5382_13_gram9
private theorem box5382_13_gram5_checked : box5382_13_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box5382_13_gram5_run box5382_13_gram5_left_eq box5382_13_gram5_right_eq box5382_13_gram6_checked box5382_13_gram9_checked

def box5382_13_gram3 : Tree 12 := .split 0 0x0 6 7 (67573801576036) box5382_13_gram4 box5382_13_gram5
private theorem box5382_13_gram3_checked : box5382_13_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_13_gram3_run box5382_13_gram3_left_eq box5382_13_gram3_right_eq box5382_13_gram4_checked box5382_13_gram5_checked

private def box5382_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram2_right.bind (run row5382Orientation.signs 3 0xb15251625062))).map Grid.toRows)
private def box5382_13_gram12_run0 : Option (Grid 12) := box5382_13_gram12_run0Rows.map Grid.ofRows
private theorem box5382_13_gram12_run0_eq : (box5382_13_gram2_right.bind (run row5382Orientation.signs 3 0xb15251625062)) = box5382_13_gram12_run0 := by decide +kernel

private theorem box5382_13_gram12_run : box5382_13_gram2_right.bind (run row5382Orientation.signs 3 0xb15251625062) = box5382_13_gram12_run0 :=
  box5382_13_gram12_run0_eq

private def box5382_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram12_run0 0 0 6 7 (67573801576036) false).map Grid.toRows)
private def box5382_13_gram12_left : Option (Grid 12) := box5382_13_gram12_leftRows.map Grid.ofRows
private theorem box5382_13_gram12_left_eq : splitChild? row5382Orientation.signs box5382_13_gram12_run0 0 0 6 7 (67573801576036) false = box5382_13_gram12_left := by decide +kernel

private def box5382_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram12_run0 0 0 6 7 (67573801576036) true).map Grid.toRows)
private def box5382_13_gram12_right : Option (Grid 12) := box5382_13_gram12_rightRows.map Grid.ofRows
private theorem box5382_13_gram12_right_eq : splitChild? row5382Orientation.signs box5382_13_gram12_run0 0 0 6 7 (67573801576036) true = box5382_13_gram12_right := by decide +kernel

private def box5382_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram12_left.bind (run row5382Orientation.signs 8 0x507353627062506260326570327032605076607370636072))).map Grid.toRows)
private def box5382_13_gram13_run0 : Option (Grid 12) := box5382_13_gram13_run0Rows.map Grid.ofRows
private theorem box5382_13_gram13_run0_eq : (box5382_13_gram12_left.bind (run row5382Orientation.signs 8 0x507353627062506260326570327032605076607370636072)) = box5382_13_gram13_run0 := by decide +kernel

private def box5382_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram13_run0.bind (run row5382Orientation.signs 4 0x5073536270625062))).map Grid.toRows)
private def box5382_13_gram13_run8 : Option (Grid 12) := box5382_13_gram13_run8Rows.map Grid.ofRows
private theorem box5382_13_gram13_run8_eq : (box5382_13_gram13_run0.bind (run row5382Orientation.signs 4 0x5073536270625062)) = box5382_13_gram13_run8 := by decide +kernel

private theorem box5382_13_gram13_run : box5382_13_gram12_left.bind (run row5382Orientation.signs 12 0x507353627062506260326570327032605076607370636072) = box5382_13_gram13_run8 :=
  run_from_eq row5382Orientation.signs 8 4 0x507353627062506260326570327032605076607370636072 box5382_13_gram13_run0_eq (box5382_13_gram13_run8_eq)

def box5382_13_gram13 : Tree 12 := .close 12 0x507353627062506260326570327032605076607370636072
private theorem box5382_13_gram13_checked : box5382_13_gram13.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box5382_13_gram13_run (by decide +kernel)

private def box5382_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram12_right.bind (run row5382Orientation.signs 7 0xb062b2a5b265b073b387b6756072))).map Grid.toRows)
private def box5382_13_gram14_run0 : Option (Grid 12) := box5382_13_gram14_run0Rows.map Grid.ofRows
private theorem box5382_13_gram14_run0_eq : (box5382_13_gram12_right.bind (run row5382Orientation.signs 7 0xb062b2a5b265b073b387b6756072)) = box5382_13_gram14_run0 := by decide +kernel

private theorem box5382_13_gram14_run : box5382_13_gram12_right.bind (run row5382Orientation.signs 7 0xb062b2a5b265b073b387b6756072) = box5382_13_gram14_run0 :=
  box5382_13_gram14_run0_eq

private def box5382_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram14_run0 0 0 5 6 (92276533657368) false).map Grid.toRows)
private def box5382_13_gram14_left : Option (Grid 12) := box5382_13_gram14_leftRows.map Grid.ofRows
private theorem box5382_13_gram14_left_eq : splitChild? row5382Orientation.signs box5382_13_gram14_run0 0 0 5 6 (92276533657368) false = box5382_13_gram14_left := by decide +kernel

private def box5382_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram14_run0 0 0 5 6 (92276533657368) true).map Grid.toRows)
private def box5382_13_gram14_right : Option (Grid 12) := box5382_13_gram14_rightRows.map Grid.ofRows
private theorem box5382_13_gram14_right_eq : splitChild? row5382Orientation.signs box5382_13_gram14_run0 0 0 5 6 (92276533657368) true = box5382_13_gram14_right := by decide +kernel

private def box5382_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram14_left.bind (run row5382Orientation.signs 8 0xb730b310b38770b587b3b031b370b130b387b07587b3b1625062b370b675b075b265b065))).map Grid.toRows)
private def box5382_13_gram15_run0 : Option (Grid 12) := box5382_13_gram15_run0Rows.map Grid.ofRows
private theorem box5382_13_gram15_run0_eq : (box5382_13_gram14_left.bind (run row5382Orientation.signs 8 0xb730b310b38770b587b3b031b370b130b387b07587b3b1625062b370b675b075b265b065)) = box5382_13_gram15_run0 := by decide +kernel

private def box5382_13_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram15_run0.bind (run row5382Orientation.signs 8 0xb730b310b38770b587b3b031b370b130b387b075))).map Grid.toRows)
private def box5382_13_gram15_run8 : Option (Grid 12) := box5382_13_gram15_run8Rows.map Grid.ofRows
private theorem box5382_13_gram15_run8_eq : (box5382_13_gram15_run0.bind (run row5382Orientation.signs 8 0xb730b310b38770b587b3b031b370b130b387b075)) = box5382_13_gram15_run8 := by decide +kernel

private def box5382_13_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram15_run8.bind (run row5382Orientation.signs 2 0xb730b310))).map Grid.toRows)
private def box5382_13_gram15_run16 : Option (Grid 12) := box5382_13_gram15_run16Rows.map Grid.ofRows
private theorem box5382_13_gram15_run16_eq : (box5382_13_gram15_run8.bind (run row5382Orientation.signs 2 0xb730b310)) = box5382_13_gram15_run16 := by decide +kernel

private theorem box5382_13_gram15_run : box5382_13_gram14_left.bind (run row5382Orientation.signs 18 0xb730b310b38770b587b3b031b370b130b387b07587b3b1625062b370b675b075b265b065) = box5382_13_gram15_run16 :=
  run_from_eq row5382Orientation.signs 8 10 0xb730b310b38770b587b3b031b370b130b387b07587b3b1625062b370b675b075b265b065 box5382_13_gram15_run0_eq (run_from_eq row5382Orientation.signs 8 2 0xb730b310b38770b587b3b031b370b130b387b075 box5382_13_gram15_run8_eq (box5382_13_gram15_run16_eq))

def box5382_13_gram15 : Tree 12 := .close 18 0xb730b310b38770b587b3b031b370b130b387b07587b3b1625062b370b675b075b265b065
private theorem box5382_13_gram15_checked : box5382_13_gram15.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box5382_13_gram15_run (by decide +kernel)

private def box5382_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram14_right.bind (run row5382Orientation.signs 8 0xb031b370b130b075b065b1625062b652))).map Grid.toRows)
private def box5382_13_gram16_run0 : Option (Grid 12) := box5382_13_gram16_run0Rows.map Grid.ofRows
private theorem box5382_13_gram16_run0_eq : (box5382_13_gram14_right.bind (run row5382Orientation.signs 8 0xb031b370b130b075b065b1625062b652)) = box5382_13_gram16_run0 := by decide +kernel

private theorem box5382_13_gram16_run : box5382_13_gram14_right.bind (run row5382Orientation.signs 8 0xb031b370b130b075b065b1625062b652) = box5382_13_gram16_run0 :=
  box5382_13_gram16_run0_eq

def box5382_13_gram16 : Tree 12 := .close 8 0xb031b370b130b075b065b1625062b652
private theorem box5382_13_gram16_checked : box5382_13_gram16.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box5382_13_gram16_run (by decide +kernel)

def box5382_13_gram14 : Tree 12 := .split 7 0xb062b2a5b265b073b387b6756072 5 6 (92276533657368) box5382_13_gram15 box5382_13_gram16
private theorem box5382_13_gram14_checked : box5382_13_gram14.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box5382_13_gram14_run box5382_13_gram14_left_eq box5382_13_gram14_right_eq box5382_13_gram15_checked box5382_13_gram16_checked

def box5382_13_gram12 : Tree 12 := .split 3 0xb15251625062 6 7 (67573801576036) box5382_13_gram13 box5382_13_gram14
private theorem box5382_13_gram12_checked : box5382_13_gram12.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box5382_13_gram12_run box5382_13_gram12_left_eq box5382_13_gram12_right_eq box5382_13_gram13_checked box5382_13_gram14_checked

def box5382_13_gram2 : Tree 12 := .split 0 0x0 5 6 (70745119805688) box5382_13_gram3 box5382_13_gram12
private theorem box5382_13_gram2_checked : box5382_13_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_13_gram2_run box5382_13_gram2_left_eq box5382_13_gram2_right_eq box5382_13_gram3_checked box5382_13_gram12_checked

private def box5382_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram1_right.bind (run row5382Orientation.signs 7 0xb183a673a3b7b6a7b38770638762))).map Grid.toRows)
private def box5382_13_gram17_run0 : Option (Grid 12) := box5382_13_gram17_run0Rows.map Grid.ofRows
private theorem box5382_13_gram17_run0_eq : (box5382_13_gram1_right.bind (run row5382Orientation.signs 7 0xb183a673a3b7b6a7b38770638762)) = box5382_13_gram17_run0 := by decide +kernel

private theorem box5382_13_gram17_run : box5382_13_gram1_right.bind (run row5382Orientation.signs 7 0xb183a673a3b7b6a7b38770638762) = box5382_13_gram17_run0 :=
  box5382_13_gram17_run0_eq

private def box5382_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram17_run0 0 0 5 6 (68854055361042) false).map Grid.toRows)
private def box5382_13_gram17_left : Option (Grid 12) := box5382_13_gram17_leftRows.map Grid.ofRows
private theorem box5382_13_gram17_left_eq : splitChild? row5382Orientation.signs box5382_13_gram17_run0 0 0 5 6 (68854055361042) false = box5382_13_gram17_left := by decide +kernel

private def box5382_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram17_run0 0 0 5 6 (68854055361042) true).map Grid.toRows)
private def box5382_13_gram17_right : Option (Grid 12) := box5382_13_gram17_rightRows.map Grid.ofRows
private theorem box5382_13_gram17_right_eq : splitChild? row5382Orientation.signs box5382_13_gram17_run0 0 0 5 6 (68854055361042) true = box5382_13_gram17_right := by decide +kernel

private def box5382_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram17_left.bind (run row5382Orientation.signs 2 0x76b5b675))).map Grid.toRows)
private def box5382_13_gram18_run0 : Option (Grid 12) := box5382_13_gram18_run0Rows.map Grid.ofRows
private theorem box5382_13_gram18_run0_eq : (box5382_13_gram17_left.bind (run row5382Orientation.signs 2 0x76b5b675)) = box5382_13_gram18_run0 := by decide +kernel

private theorem box5382_13_gram18_run : box5382_13_gram17_left.bind (run row5382Orientation.signs 2 0x76b5b675) = box5382_13_gram18_run0 :=
  box5382_13_gram18_run0_eq

private def box5382_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram18_run0 0 0 6 7 (132171949744341) false).map Grid.toRows)
private def box5382_13_gram18_left : Option (Grid 12) := box5382_13_gram18_leftRows.map Grid.ofRows
private theorem box5382_13_gram18_left_eq : splitChild? row5382Orientation.signs box5382_13_gram18_run0 0 0 6 7 (132171949744341) false = box5382_13_gram18_left := by decide +kernel

private def box5382_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram18_run0 0 0 6 7 (132171949744341) true).map Grid.toRows)
private def box5382_13_gram18_right : Option (Grid 12) := box5382_13_gram18_rightRows.map Grid.ofRows
private theorem box5382_13_gram18_right_eq : splitChild? row5382Orientation.signs box5382_13_gram18_run0 0 0 6 7 (132171949744341) true = box5382_13_gram18_right := by decide +kernel

private theorem box5382_13_gram19_run : box5382_13_gram18_left.bind (run row5382Orientation.signs 0 0x0) = box5382_13_gram18_left :=
  run_from_zero row5382Orientation.signs 0 box5382_13_gram18_left

private def box5382_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram18_left 0 0 5 6 (48268173731685) false).map Grid.toRows)
private def box5382_13_gram19_left : Option (Grid 12) := box5382_13_gram19_leftRows.map Grid.ofRows
private theorem box5382_13_gram19_left_eq : splitChild? row5382Orientation.signs box5382_13_gram18_left 0 0 5 6 (48268173731685) false = box5382_13_gram19_left := by decide +kernel

private def box5382_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram18_left 0 0 5 6 (48268173731685) true).map Grid.toRows)
private def box5382_13_gram19_right : Option (Grid 12) := box5382_13_gram19_rightRows.map Grid.ofRows
private theorem box5382_13_gram19_right_eq : splitChild? row5382Orientation.signs box5382_13_gram18_left 0 0 5 6 (48268173731685) true = box5382_13_gram19_right := by decide +kernel

private def box5382_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram19_left.bind (run row5382Orientation.signs 4 0x97a595a2a2b5b265))).map Grid.toRows)
private def box5382_13_gram20_run0 : Option (Grid 12) := box5382_13_gram20_run0Rows.map Grid.ofRows
private theorem box5382_13_gram20_run0_eq : (box5382_13_gram19_left.bind (run row5382Orientation.signs 4 0x97a595a2a2b5b265)) = box5382_13_gram20_run0 := by decide +kernel

private theorem box5382_13_gram20_run : box5382_13_gram19_left.bind (run row5382Orientation.signs 4 0x97a595a2a2b5b265) = box5382_13_gram20_run0 :=
  box5382_13_gram20_run0_eq

private def box5382_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram20_run0 0 0 6 7 (117817895377173) false).map Grid.toRows)
private def box5382_13_gram20_left : Option (Grid 12) := box5382_13_gram20_leftRows.map Grid.ofRows
private theorem box5382_13_gram20_left_eq : splitChild? row5382Orientation.signs box5382_13_gram20_run0 0 0 6 7 (117817895377173) false = box5382_13_gram20_left := by decide +kernel

private def box5382_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_13_gram20_run0 0 0 6 7 (117817895377173) true).map Grid.toRows)
private def box5382_13_gram20_right : Option (Grid 12) := box5382_13_gram20_rightRows.map Grid.ofRows
private theorem box5382_13_gram20_right_eq : splitChild? row5382Orientation.signs box5382_13_gram20_run0 0 0 6 7 (117817895377173) true = box5382_13_gram20_right := by decide +kernel

private def box5382_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram20_left.bind (run row5382Orientation.signs 8 0xa192a172917271327130213032103296937691847263706397a2816298326032213032969376a2b5b26597a297a68276b675a675a1737163))).map Grid.toRows)
private def box5382_13_gram21_run0 : Option (Grid 12) := box5382_13_gram21_run0Rows.map Grid.ofRows
private theorem box5382_13_gram21_run0_eq : (box5382_13_gram20_left.bind (run row5382Orientation.signs 8 0xa192a172917271327130213032103296937691847263706397a2816298326032213032969376a2b5b26597a297a68276b675a675a1737163)) = box5382_13_gram21_run0 := by decide +kernel

private def box5382_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram21_run0.bind (run row5382Orientation.signs 8 0xa192a172917271327130213032103296937691847263706397a2816298326032213032969376a2b5))).map Grid.toRows)
private def box5382_13_gram21_run8 : Option (Grid 12) := box5382_13_gram21_run8Rows.map Grid.ofRows
private theorem box5382_13_gram21_run8_eq : (box5382_13_gram21_run0.bind (run row5382Orientation.signs 8 0xa192a172917271327130213032103296937691847263706397a2816298326032213032969376a2b5)) = box5382_13_gram21_run8 := by decide +kernel

private def box5382_13_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram21_run8.bind (run row5382Orientation.signs 8 0xa192a1729172713271302130321032969376918472637063))).map Grid.toRows)
private def box5382_13_gram21_run16 : Option (Grid 12) := box5382_13_gram21_run16Rows.map Grid.ofRows
private theorem box5382_13_gram21_run16_eq : (box5382_13_gram21_run8.bind (run row5382Orientation.signs 8 0xa192a1729172713271302130321032969376918472637063)) = box5382_13_gram21_run16 := by decide +kernel

private def box5382_13_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram21_run16.bind (run row5382Orientation.signs 4 0xa192a17291727132))).map Grid.toRows)
private def box5382_13_gram21_run24 : Option (Grid 12) := box5382_13_gram21_run24Rows.map Grid.ofRows
private theorem box5382_13_gram21_run24_eq : (box5382_13_gram21_run16.bind (run row5382Orientation.signs 4 0xa192a17291727132)) = box5382_13_gram21_run24 := by decide +kernel

private theorem box5382_13_gram21_run : box5382_13_gram20_left.bind (run row5382Orientation.signs 28 0xa192a172917271327130213032103296937691847263706397a2816298326032213032969376a2b5b26597a297a68276b675a675a1737163) = box5382_13_gram21_run24 :=
  run_from_eq row5382Orientation.signs 8 20 0xa192a172917271327130213032103296937691847263706397a2816298326032213032969376a2b5b26597a297a68276b675a675a1737163 box5382_13_gram21_run0_eq (run_from_eq row5382Orientation.signs 8 12 0xa192a172917271327130213032103296937691847263706397a2816298326032213032969376a2b5 box5382_13_gram21_run8_eq (run_from_eq row5382Orientation.signs 8 4 0xa192a1729172713271302130321032969376918472637063 box5382_13_gram21_run16_eq (box5382_13_gram21_run24_eq)))

def box5382_13_gram21 : Tree 12 := .close 28 0xa192a172917271327130213032103296937691847263706397a2816298326032213032969376a2b5b26597a297a68276b675a675a1737163
private theorem box5382_13_gram21_checked : box5382_13_gram21.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box5382_13_gram21_run (by decide +kernel)

private def box5382_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram20_right.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162983221303210329693762130a3b7b38797a63296a376937653768276a6758762))).map Grid.toRows)
private def box5382_13_gram22_run0 : Option (Grid 12) := box5382_13_gram22_run0Rows.map Grid.ofRows
private theorem box5382_13_gram22_run0_eq : (box5382_13_gram20_right.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162983221303210329693762130a3b7b38797a63296a376937653768276a6758762)) = box5382_13_gram22_run0 := by decide +kernel

private def box5382_13_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram22_run0.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162983221303210329693762130a3b7b387))).map Grid.toRows)
private def box5382_13_gram22_run8 : Option (Grid 12) := box5382_13_gram22_run8Rows.map Grid.ofRows
private theorem box5382_13_gram22_run8_eq : (box5382_13_gram22_run0.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162983221303210329693762130a3b7b387)) = box5382_13_gram22_run8 := by decide +kernel

private def box5382_13_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram22_run8.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162))).map Grid.toRows)
private def box5382_13_gram22_run16 : Option (Grid 12) := box5382_13_gram22_run16Rows.map Grid.ofRows
private theorem box5382_13_gram22_run16_eq : (box5382_13_gram22_run8.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162)) = box5382_13_gram22_run16 := by decide +kernel

private def box5382_13_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram22_run16.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a7))).map Grid.toRows)
private def box5382_13_gram22_run24 : Option (Grid 12) := box5382_13_gram22_run24Rows.map Grid.ofRows
private theorem box5382_13_gram22_run24_eq : (box5382_13_gram22_run16.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a7)) = box5382_13_gram22_run24 := by decide +kernel

private def box5382_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram22_run24.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5))).map Grid.toRows)
private def box5382_13_gram22_run32 : Option (Grid 12) := box5382_13_gram22_run32Rows.map Grid.ofRows
private theorem box5382_13_gram22_run32_eq : (box5382_13_gram22_run24.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5)) = box5382_13_gram22_run32 := by decide +kernel

private def box5382_13_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram22_run32.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a6739763953293212130))).map Grid.toRows)
private def box5382_13_gram22_run40 : Option (Grid 12) := box5382_13_gram22_run40Rows.map Grid.ofRows
private theorem box5382_13_gram22_run40_eq : (box5382_13_gram22_run32.bind (run row5382Orientation.signs 8 0x93a7a396937697a5a6739763953293212130)) = box5382_13_gram22_run40 := by decide +kernel

private def box5382_13_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram22_run40.bind (run row5382Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box5382_13_gram22_run48 : Option (Grid 12) := box5382_13_gram22_run48Rows.map Grid.ofRows
private theorem box5382_13_gram22_run48_eq : (box5382_13_gram22_run40.bind (run row5382Orientation.signs 1 0x93a7)) = box5382_13_gram22_run48 := by decide +kernel

private theorem box5382_13_gram22_run : box5382_13_gram20_right.bind (run row5382Orientation.signs 49 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162983221303210329693762130a3b7b38797a63296a376937653768276a6758762) = box5382_13_gram22_run48 :=
  run_from_eq row5382Orientation.signs 8 41 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162983221303210329693762130a3b7b38797a63296a376937653768276a6758762 box5382_13_gram22_run0_eq (run_from_eq row5382Orientation.signs 8 33 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162983221303210329693762130a3b7b387 box5382_13_gram22_run8_eq (run_from_eq row5382Orientation.signs 8 25 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162 box5382_13_gram22_run16_eq (run_from_eq row5382Orientation.signs 8 17 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a7 box5382_13_gram22_run24_eq (run_from_eq row5382Orientation.signs 8 9 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5 box5382_13_gram22_run32_eq (run_from_eq row5382Orientation.signs 8 1 0x93a7a396937697a5a6739763953293212130 box5382_13_gram22_run40_eq (box5382_13_gram22_run48_eq))))))

def box5382_13_gram22 : Tree 12 := .close 49 0x93a7a396937697a5a67397639532932121303210a3b795a7b38787963296937697a5918497638162983293212130321095a73296937697a5918495a3976393628162983221303210329693762130a3b7b38797a63296a376937653768276a6758762
private theorem box5382_13_gram22_checked : box5382_13_gram22.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box5382_13_gram22_run (by decide +kernel)

def box5382_13_gram20 : Tree 12 := .split 4 0x97a595a2a2b5b265 6 7 (117817895377173) box5382_13_gram21 box5382_13_gram22
private theorem box5382_13_gram20_checked : box5382_13_gram20.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box5382_13_gram20_run box5382_13_gram20_left_eq box5382_13_gram20_right_eq box5382_13_gram21_checked box5382_13_gram22_checked

private def box5382_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram19_right.bind (run row5382Orientation.signs 8 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b07370635062605250b7b387a37687b5b075b07370635062b052605285b750b787b5b265b065b073b162b06285b78576b675a675b2655062))).map Grid.toRows)
private def box5382_13_gram23_run0 : Option (Grid 12) := box5382_13_gram23_run0Rows.map Grid.ofRows
private theorem box5382_13_gram23_run0_eq : (box5382_13_gram19_right.bind (run row5382Orientation.signs 8 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b07370635062605250b7b387a37687b5b075b07370635062b052605285b750b787b5b265b065b073b162b06285b78576b675a675b2655062)) = box5382_13_gram23_run0 := by decide +kernel

private def box5382_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram23_run0.bind (run row5382Orientation.signs 8 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b07370635062605250b7b387a37687b5b075b07370635062b052605285b750b787b5b265b065b073))).map Grid.toRows)
private def box5382_13_gram23_run8 : Option (Grid 12) := box5382_13_gram23_run8Rows.map Grid.ofRows
private theorem box5382_13_gram23_run8_eq : (box5382_13_gram23_run0.bind (run row5382Orientation.signs 8 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b07370635062605250b7b387a37687b5b075b07370635062b052605285b750b787b5b265b065b073)) = box5382_13_gram23_run8 := by decide +kernel

private def box5382_13_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram23_run8.bind (run row5382Orientation.signs 8 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b07370635062605250b7b387a37687b5b075b07370635062))).map Grid.toRows)
private def box5382_13_gram23_run16 : Option (Grid 12) := box5382_13_gram23_run16Rows.map Grid.ofRows
private theorem box5382_13_gram23_run16_eq : (box5382_13_gram23_run8.bind (run row5382Orientation.signs 8 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b07370635062605250b7b387a37687b5b075b07370635062)) = box5382_13_gram23_run16 := by decide +kernel

private def box5382_13_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram23_run16.bind (run row5382Orientation.signs 8 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b073706350626052))).map Grid.toRows)
private def box5382_13_gram23_run24 : Option (Grid 12) := box5382_13_gram23_run24Rows.map Grid.ofRows
private theorem box5382_13_gram23_run24_eq : (box5382_13_gram23_run16.bind (run row5382Orientation.signs 8 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b073706350626052)) = box5382_13_gram23_run24 := by decide +kernel

private def box5382_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram23_run24.bind (run row5382Orientation.signs 8 0xb3755362b370326053b7b0756052b031b370))).map Grid.toRows)
private def box5382_13_gram23_run32 : Option (Grid 12) := box5382_13_gram23_run32Rows.map Grid.ofRows
private theorem box5382_13_gram23_run32_eq : (box5382_13_gram23_run24.bind (run row5382Orientation.signs 8 0xb3755362b370326053b7b0756052b031b370)) = box5382_13_gram23_run32 := by decide +kernel

private def box5382_13_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram23_run32.bind (run row5382Orientation.signs 1 0xb375))).map Grid.toRows)
private def box5382_13_gram23_run40 : Option (Grid 12) := box5382_13_gram23_run40Rows.map Grid.ofRows
private theorem box5382_13_gram23_run40_eq : (box5382_13_gram23_run32.bind (run row5382Orientation.signs 1 0xb375)) = box5382_13_gram23_run40 := by decide +kernel

private theorem box5382_13_gram23_run : box5382_13_gram19_right.bind (run row5382Orientation.signs 41 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b07370635062605250b7b387a37687b5b075b07370635062b052605285b750b787b5b265b065b073b162b06285b78576b675a675b2655062) = box5382_13_gram23_run40 :=
  run_from_eq row5382Orientation.signs 8 33 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b07370635062605250b7b387a37687b5b075b07370635062b052605285b750b787b5b265b065b073b162b06285b78576b675a675b2655062 box5382_13_gram23_run0_eq (run_from_eq row5382Orientation.signs 8 25 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b07370635062605250b7b387a37687b5b075b07370635062b052605285b750b787b5b265b065b073 box5382_13_gram23_run8_eq (run_from_eq row5382Orientation.signs 8 17 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b07370635062605250b7b387a37687b5b075b07370635062 box5382_13_gram23_run16_eq (run_from_eq row5382Orientation.signs 8 9 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b073706350626052 box5382_13_gram23_run24_eq (run_from_eq row5382Orientation.signs 8 1 0xb3755362b370326053b7b0756052b031b370 box5382_13_gram23_run32_eq (box5382_13_gram23_run40_eq)))))

def box5382_13_gram23 : Tree 12 := .close 41 0xb3755362b370326053b7b0756052b031b370b13050b7b3a7b075b07370635062605250b7b387a37687b5b075b07370635062b052605285b750b787b5b265b065b073b162b06285b78576b675a675b2655062
private theorem box5382_13_gram23_checked : box5382_13_gram23.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box5382_13_gram23_run (by decide +kernel)

def box5382_13_gram19 : Tree 12 := .split 0 0x0 5 6 (48268173731685) box5382_13_gram20 box5382_13_gram23
private theorem box5382_13_gram19_checked : box5382_13_gram19.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box5382_13_gram19_run box5382_13_gram19_left_eq box5382_13_gram19_right_eq box5382_13_gram20_checked box5382_13_gram23_checked

private def box5382_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram18_right.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5a875a673936298322130a8b785b7a3b7b6a795a765a7b38797a693a632968576a37693768276a6b5b675a67397628762))).map Grid.toRows)
private def box5382_13_gram24_run0 : Option (Grid 12) := box5382_13_gram24_run0Rows.map Grid.ofRows
private theorem box5382_13_gram24_run0_eq : (box5382_13_gram18_right.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5a875a673936298322130a8b785b7a3b7b6a795a765a7b38797a693a632968576a37693768276a6b5b675a67397628762)) = box5382_13_gram24_run0 := by decide +kernel

private def box5382_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram24_run0.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5a875a673936298322130a8b785b7a3b7b6a795a765a7b38797a693a632968576))).map Grid.toRows)
private def box5382_13_gram24_run8 : Option (Grid 12) := box5382_13_gram24_run8Rows.map Grid.ofRows
private theorem box5382_13_gram24_run8_eq : (box5382_13_gram24_run0.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5a875a673936298322130a8b785b7a3b7b6a795a765a7b38797a693a632968576)) = box5382_13_gram24_run8 := by decide +kernel

private def box5382_13_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram24_run8.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5a875a673936298322130a8b785b7a3b7))).map Grid.toRows)
private def box5382_13_gram24_run16 : Option (Grid 12) := box5382_13_gram24_run16Rows.map Grid.ofRows
private theorem box5382_13_gram24_run16_eq : (box5382_13_gram24_run8.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5a875a673936298322130a8b785b7a3b7)) = box5382_13_gram24_run16 := by decide +kernel

private def box5382_13_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram24_run16.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5))).map Grid.toRows)
private def box5382_13_gram24_run24 : Option (Grid 12) := box5382_13_gram24_run24Rows.map Grid.ofRows
private theorem box5382_13_gram24_run24_eq : (box5382_13_gram24_run16.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5)) = box5382_13_gram24_run24 := by decide +kernel

private def box5382_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram24_run24.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a896))).map Grid.toRows)
private def box5382_13_gram24_run32 : Option (Grid 12) := box5382_13_gram24_run32Rows.map Grid.ofRows
private theorem box5382_13_gram24_run32_eq : (box5382_13_gram24_run24.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a896)) = box5382_13_gram24_run32 := by decide +kernel

private def box5382_13_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram24_run32.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130))).map Grid.toRows)
private def box5382_13_gram24_run40 : Option (Grid 12) := box5382_13_gram24_run40Rows.map Grid.ofRows
private theorem box5382_13_gram24_run40_eq : (box5382_13_gram24_run32.bind (run row5382Orientation.signs 8 0x218681949184985393628162835291322130)) = box5382_13_gram24_run40 := by decide +kernel

private def box5382_13_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram24_run40.bind (run row5382Orientation.signs 1 0x2186))).map Grid.toRows)
private def box5382_13_gram24_run48 : Option (Grid 12) := box5382_13_gram24_run48Rows.map Grid.ofRows
private theorem box5382_13_gram24_run48_eq : (box5382_13_gram24_run40.bind (run row5382Orientation.signs 1 0x2186)) = box5382_13_gram24_run48 := by decide +kernel

private theorem box5382_13_gram24_run : box5382_13_gram18_right.bind (run row5382Orientation.signs 49 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5a875a673936298322130a8b785b7a3b7b6a795a765a7b38797a693a632968576a37693768276a6b5b675a67397628762) = box5382_13_gram24_run48 :=
  run_from_eq row5382Orientation.signs 8 41 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5a875a673936298322130a8b785b7a3b7b6a795a765a7b38797a693a632968576a37693768276a6b5b675a67397628762 box5382_13_gram24_run0_eq (run_from_eq row5382Orientation.signs 8 33 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5a875a673936298322130a8b785b7a3b7b6a795a765a7b38797a693a632968576 box5382_13_gram24_run8_eq (run_from_eq row5382Orientation.signs 8 25 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5a875a673936298322130a8b785b7a3b7 box5382_13_gram24_run16_eq (run_from_eq row5382Orientation.signs 8 17 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5 box5382_13_gram24_run24_eq (run_from_eq row5382Orientation.signs 8 9 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a896 box5382_13_gram24_run32_eq (run_from_eq row5382Orientation.signs 8 1 0x218681949184985393628162835291322130 box5382_13_gram24_run40_eq (box5382_13_gram24_run48_eq))))))

def box5382_13_gram24 : Tree 12 := .close 49 0x218681949184985393628162835291322130321085ba85b753b795a7b3a797a6a8963296a3769376a8b587b5a6b576b597a5a875a673936298322130a8b785b7a3b7b6a795a765a7b38797a693a632968576a37693768276a6b5b675a67397628762
private theorem box5382_13_gram24_checked : box5382_13_gram24.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box5382_13_gram24_run (by decide +kernel)

def box5382_13_gram18 : Tree 12 := .split 2 0x76b5b675 6 7 (132171949744341) box5382_13_gram19 box5382_13_gram24
private theorem box5382_13_gram18_checked : box5382_13_gram18.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box5382_13_gram18_run box5382_13_gram18_left_eq box5382_13_gram18_right_eq box5382_13_gram19_checked box5382_13_gram24_checked

private def box5382_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram17_right.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165b07370636053b162b06253b7b6a765a7b3a78576a376a6b576b5b675b26551625062))).map Grid.toRows)
private def box5382_13_gram25_run0 : Option (Grid 12) := box5382_13_gram25_run0Rows.map Grid.ofRows
private theorem box5382_13_gram25_run0_eq : (box5382_13_gram17_right.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165b07370636053b162b06253b7b6a765a7b3a78576a376a6b576b5b675b26551625062)) = box5382_13_gram25_run0 := by decide +kernel

private def box5382_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram25_run0.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165b07370636053b162b06253b7b6a765a7b3a7))).map Grid.toRows)
private def box5382_13_gram25_run8 : Option (Grid 12) := box5382_13_gram25_run8Rows.map Grid.ofRows
private theorem box5382_13_gram25_run8_eq : (box5382_13_gram25_run0.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165b07370636053b162b06253b7b6a765a7b3a7)) = box5382_13_gram25_run8 := by decide +kernel

private def box5382_13_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram25_run8.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165b073))).map Grid.toRows)
private def box5382_13_gram25_run16 : Option (Grid 12) := box5382_13_gram25_run16Rows.map Grid.ofRows
private theorem box5382_13_gram25_run16_eq : (box5382_13_gram25_run8.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165b073)) = box5382_13_gram25_run16 := by decide +kernel

private def box5382_13_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram25_run16.bind (run row5382Orientation.signs 2 0xb310b3a7))).map Grid.toRows)
private def box5382_13_gram25_run24 : Option (Grid 12) := box5382_13_gram25_run24Rows.map Grid.ofRows
private theorem box5382_13_gram25_run24_eq : (box5382_13_gram25_run16.bind (run row5382Orientation.signs 2 0xb310b3a7)) = box5382_13_gram25_run24 := by decide +kernel

private theorem box5382_13_gram25_run : box5382_13_gram17_right.bind (run row5382Orientation.signs 26 0xb310b3a7b387a37687b5a6b576b5b075b165b07370636053b162b06253b7b6a765a7b3a78576a376a6b576b5b675b26551625062) = box5382_13_gram25_run24 :=
  run_from_eq row5382Orientation.signs 8 18 0xb310b3a7b387a37687b5a6b576b5b075b165b07370636053b162b06253b7b6a765a7b3a78576a376a6b576b5b675b26551625062 box5382_13_gram25_run0_eq (run_from_eq row5382Orientation.signs 8 10 0xb310b3a7b387a37687b5a6b576b5b075b165b07370636053b162b06253b7b6a765a7b3a7 box5382_13_gram25_run8_eq (run_from_eq row5382Orientation.signs 8 2 0xb310b3a7b387a37687b5a6b576b5b075b165b073 box5382_13_gram25_run16_eq (box5382_13_gram25_run24_eq)))

def box5382_13_gram25 : Tree 12 := .close 26 0xb310b3a7b387a37687b5a6b576b5b075b165b07370636053b162b06253b7b6a765a7b3a78576a376a6b576b5b675b26551625062
private theorem box5382_13_gram25_checked : box5382_13_gram25.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box5382_13_gram25_run (by decide +kernel)

def box5382_13_gram17 : Tree 12 := .split 7 0xb183a673a3b7b6a7b38770638762 5 6 (68854055361042) box5382_13_gram18 box5382_13_gram25
private theorem box5382_13_gram17_checked : box5382_13_gram17.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box5382_13_gram17_run box5382_13_gram17_left_eq box5382_13_gram17_right_eq box5382_13_gram18_checked box5382_13_gram25_checked

def box5382_13_gram1 : Tree 12 := .split 18 0x603232102130321032612130321032612130321032612130321032612130321076b53261 6 7 (103463841010005) box5382_13_gram2 box5382_13_gram17
private theorem box5382_13_gram1_checked : box5382_13_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_13_gram1_run box5382_13_gram1_left_eq box5382_13_gram1_right_eq box5382_13_gram2_checked box5382_13_gram17_checked

private def box5382_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram0_right.bind (run row5382Orientation.signs 8 0xa095a07590535062a05290529561935150315130531065a7519676b5a295956393625162506260526032326121303210))).map Grid.toRows)
private def box5382_13_gram26_run0 : Option (Grid 12) := box5382_13_gram26_run0Rows.map Grid.ofRows
private theorem box5382_13_gram26_run0_eq : (box5382_13_gram0_right.bind (run row5382Orientation.signs 8 0xa095a07590535062a05290529561935150315130531065a7519676b5a295956393625162506260526032326121303210)) = box5382_13_gram26_run0 := by decide +kernel

private def box5382_13_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram26_run0.bind (run row5382Orientation.signs 8 0xa095a07590535062a05290529561935150315130531065a7519676b5a2959563))).map Grid.toRows)
private def box5382_13_gram26_run8 : Option (Grid 12) := box5382_13_gram26_run8Rows.map Grid.ofRows
private theorem box5382_13_gram26_run8_eq : (box5382_13_gram26_run0.bind (run row5382Orientation.signs 8 0xa095a07590535062a05290529561935150315130531065a7519676b5a2959563)) = box5382_13_gram26_run8 := by decide +kernel

private def box5382_13_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_13_gram26_run8.bind (run row5382Orientation.signs 8 0xa095a07590535062a052905295619351))).map Grid.toRows)
private def box5382_13_gram26_run16 : Option (Grid 12) := box5382_13_gram26_run16Rows.map Grid.ofRows
private theorem box5382_13_gram26_run16_eq : (box5382_13_gram26_run8.bind (run row5382Orientation.signs 8 0xa095a07590535062a052905295619351)) = box5382_13_gram26_run16 := by decide +kernel

private theorem box5382_13_gram26_run : box5382_13_gram0_right.bind (run row5382Orientation.signs 24 0xa095a07590535062a05290529561935150315130531065a7519676b5a295956393625162506260526032326121303210) = box5382_13_gram26_run16 :=
  run_from_eq row5382Orientation.signs 8 16 0xa095a07590535062a05290529561935150315130531065a7519676b5a295956393625162506260526032326121303210 box5382_13_gram26_run0_eq (run_from_eq row5382Orientation.signs 8 8 0xa095a07590535062a05290529561935150315130531065a7519676b5a2959563 box5382_13_gram26_run8_eq (box5382_13_gram26_run16_eq))

def box5382_13_gram26 : Tree 12 := .close 24 0xa095a07590535062a05290529561935150315130531065a7519676b5a295956393625162506260526032326121303210
private theorem box5382_13_gram26_checked : box5382_13_gram26.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_13_gram26_run (by decide +kernel)

def box5382_13_gram0 : Tree 12 := .split 11 0x21303210a29532612130516365723261213051203210 5 6 (113807947509048) box5382_13_gram1 box5382_13_gram26
private theorem box5382_13_gram0_checked : box5382_13_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_13_start = true :=
  Tree.checkToFrom_split_eq box5382_13_gram0_run box5382_13_gram0_left_eq box5382_13_gram0_right_eq box5382_13_gram1_checked box5382_13_gram26_checked

def box5382_13 : CoherenceTree 12 := .box box5382_13_gram0

theorem box5382_13_checked : box5382_13.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5382_13_gram0)
    box5382_13_start_eq box5382_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
