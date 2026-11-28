module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box13.Bounds

/-! # Gram checks for row 5498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5498_13_gram61_run : box5498_13_gram1_right.bind (run row5498Orientation.signs 0 0x0) = box5498_13_gram1_right :=
  run_from_zero row5498Orientation.signs 0 box5498_13_gram1_right

private def box5498_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram1_right 0 0 2 8 (-163640562402262) false).map Grid.toRows)
private def box5498_13_gram61_left : Option (Grid 12) := box5498_13_gram61_leftRows.map Grid.ofRows
private theorem box5498_13_gram61_left_eq : splitChild? row5498Orientation.signs box5498_13_gram1_right 0 0 2 8 (-163640562402262) false = box5498_13_gram61_left := by decide +kernel

private def box5498_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram1_right 0 0 2 8 (-163640562402262) true).map Grid.toRows)
private def box5498_13_gram61_right : Option (Grid 12) := box5498_13_gram61_rightRows.map Grid.ofRows
private theorem box5498_13_gram61_right_eq : splitChild? row5498Orientation.signs box5498_13_gram1_right 0 0 2 8 (-163640562402262) true = box5498_13_gram61_right := by decide +kernel

private def box5498_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram61_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_13_gram62_run0 : Option (Grid 12) := box5498_13_gram62_run0Rows.map Grid.ofRows
private theorem box5498_13_gram62_run0_eq : (box5498_13_gram61_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_13_gram62_run0 := by decide +kernel

private theorem box5498_13_gram62_run : box5498_13_gram61_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_13_gram62_run0 :=
  box5498_13_gram62_run0_eq

private def box5498_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram62_run0 0 0 3 8 (158974129434860) false).map Grid.toRows)
private def box5498_13_gram62_left : Option (Grid 12) := box5498_13_gram62_leftRows.map Grid.ofRows
private theorem box5498_13_gram62_left_eq : splitChild? row5498Orientation.signs box5498_13_gram62_run0 0 0 3 8 (158974129434860) false = box5498_13_gram62_left := by decide +kernel

private def box5498_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram62_run0 0 0 3 8 (158974129434860) true).map Grid.toRows)
private def box5498_13_gram62_right : Option (Grid 12) := box5498_13_gram62_rightRows.map Grid.ofRows
private theorem box5498_13_gram62_right_eq : splitChild? row5498Orientation.signs box5498_13_gram62_run0 0 0 3 8 (158974129434860) true = box5498_13_gram62_right := by decide +kernel

private theorem box5498_13_gram63_run : box5498_13_gram62_left.bind (run row5498Orientation.signs 0 0x0) = box5498_13_gram62_left :=
  run_from_zero row5498Orientation.signs 0 box5498_13_gram62_left

private def box5498_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram62_left 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5498_13_gram63_left : Option (Grid 12) := box5498_13_gram63_leftRows.map Grid.ofRows
private theorem box5498_13_gram63_left_eq : splitChild? row5498Orientation.signs box5498_13_gram62_left 0 0 2 3 (86627610992118) false = box5498_13_gram63_left := by decide +kernel

private def box5498_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram62_left 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5498_13_gram63_right : Option (Grid 12) := box5498_13_gram63_rightRows.map Grid.ofRows
private theorem box5498_13_gram63_right_eq : splitChild? row5498Orientation.signs box5498_13_gram62_left 0 0 2 3 (86627610992118) true = box5498_13_gram63_right := by decide +kernel

private def box5498_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram63_left.bind (run row5498Orientation.signs 8 0x2130b2833261613021306032326161302130603232612130))).map Grid.toRows)
private def box5498_13_gram64_run0 : Option (Grid 12) := box5498_13_gram64_run0Rows.map Grid.ofRows
private theorem box5498_13_gram64_run0_eq : (box5498_13_gram63_left.bind (run row5498Orientation.signs 8 0x2130b2833261613021306032326161302130603232612130)) = box5498_13_gram64_run0 := by decide +kernel

private def box5498_13_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram64_run0.bind (run row5498Orientation.signs 4 0x2130b28332616130))).map Grid.toRows)
private def box5498_13_gram64_run8 : Option (Grid 12) := box5498_13_gram64_run8Rows.map Grid.ofRows
private theorem box5498_13_gram64_run8_eq : (box5498_13_gram64_run0.bind (run row5498Orientation.signs 4 0x2130b28332616130)) = box5498_13_gram64_run8 := by decide +kernel

private theorem box5498_13_gram64_run : box5498_13_gram63_left.bind (run row5498Orientation.signs 12 0x2130b2833261613021306032326161302130603232612130) = box5498_13_gram64_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x2130b2833261613021306032326161302130603232612130 box5498_13_gram64_run0_eq (box5498_13_gram64_run8_eq)

private def box5498_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram64_run8 0 0 2 8 (-186300274118918) false).map Grid.toRows)
private def box5498_13_gram64_left : Option (Grid 12) := box5498_13_gram64_leftRows.map Grid.ofRows
private theorem box5498_13_gram64_left_eq : splitChild? row5498Orientation.signs box5498_13_gram64_run8 0 0 2 8 (-186300274118918) false = box5498_13_gram64_left := by decide +kernel

private def box5498_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram64_run8 0 0 2 8 (-186300274118918) true).map Grid.toRows)
private def box5498_13_gram64_right : Option (Grid 12) := box5498_13_gram64_rightRows.map Grid.ofRows
private theorem box5498_13_gram64_right_eq : splitChild? row5498Orientation.signs box5498_13_gram64_run8 0 0 2 8 (-186300274118918) true = box5498_13_gram64_right := by decide +kernel

private def box5498_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram64_left.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b842b84285b2838163b582658286528632))).map Grid.toRows)
private def box5498_13_gram65_run0 : Option (Grid 12) := box5498_13_gram65_run0Rows.map Grid.ofRows
private theorem box5498_13_gram65_run0_eq : (box5498_13_gram64_left.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b842b84285b2838163b582658286528632)) = box5498_13_gram65_run0 := by decide +kernel

private def box5498_13_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram65_run0.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b8))).map Grid.toRows)
private def box5498_13_gram65_run8 : Option (Grid 12) := box5498_13_gram65_run8Rows.map Grid.ofRows
private theorem box5498_13_gram65_run8_eq : (box5498_13_gram65_run0.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b8)) = box5498_13_gram65_run8 := by decide +kernel

private def box5498_13_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram65_run8.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b05320512042b8b495b385b583506343525387b385))).map Grid.toRows)
private def box5498_13_gram65_run16 : Option (Grid 12) := box5498_13_gram65_run16Rows.map Grid.ofRows
private theorem box5498_13_gram65_run16_eq : (box5498_13_gram65_run8.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b05320512042b8b495b385b583506343525387b385)) = box5498_13_gram65_run16 := by decide +kernel

private def box5498_13_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram65_run16.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b053205120))).map Grid.toRows)
private def box5498_13_gram65_run24 : Option (Grid 12) := box5498_13_gram65_run24Rows.map Grid.ofRows
private theorem box5498_13_gram65_run24_eq : (box5498_13_gram65_run16.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b053205120)) = box5498_13_gram65_run24 := by decide +kernel

private def box5498_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram65_run24.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063))).map Grid.toRows)
private def box5498_13_gram65_run32 : Option (Grid 12) := box5498_13_gram65_run32Rows.map Grid.ofRows
private theorem box5498_13_gram65_run32_eq : (box5498_13_gram65_run24.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063)) = box5498_13_gram65_run32 := by decide +kernel

private def box5498_13_gram65_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram65_run32.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b582435243514231))).map Grid.toRows)
private def box5498_13_gram65_run40 : Option (Grid 12) := box5498_13_gram65_run40Rows.map Grid.ofRows
private theorem box5498_13_gram65_run40_eq : (box5498_13_gram65_run32.bind (run row5498Orientation.signs 8 0x43212130321042b821b6b184b4534253b582435243514231)) = box5498_13_gram65_run40 := by decide +kernel

private def box5498_13_gram65_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram65_run40.bind (run row5498Orientation.signs 4 0x43212130321042b8))).map Grid.toRows)
private def box5498_13_gram65_run48 : Option (Grid 12) := box5498_13_gram65_run48Rows.map Grid.ofRows
private theorem box5498_13_gram65_run48_eq : (box5498_13_gram65_run40.bind (run row5498Orientation.signs 4 0x43212130321042b8)) = box5498_13_gram65_run48 := by decide +kernel

private theorem box5498_13_gram65_run : box5498_13_gram64_left.bind (run row5498Orientation.signs 52 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b842b84285b2838163b582658286528632) = box5498_13_gram65_run48 :=
  run_from_eq row5498Orientation.signs 8 44 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b842b84285b2838163b582658286528632 box5498_13_gram65_run0_eq (run_from_eq row5498Orientation.signs 8 36 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b8 box5498_13_gram65_run8_eq (run_from_eq row5498Orientation.signs 8 28 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b05320512042b8b495b385b583506343525387b385 box5498_13_gram65_run16_eq (run_from_eq row5498Orientation.signs 8 20 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b053205120 box5498_13_gram65_run24_eq (run_from_eq row5498Orientation.signs 8 12 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063 box5498_13_gram65_run32_eq (run_from_eq row5498Orientation.signs 8 4 0x43212130321042b821b6b184b4534253b582435243514231 box5498_13_gram65_run40_eq (box5498_13_gram65_run48_eq))))))

def box5498_13_gram65 : Tree 12 := .close 52 0x43212130321042b821b6b184b4534253b5824352435142315120431042b85387b495b385b5835063b253435251424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b842b84285b2838163b582658286528632
private theorem box5498_13_gram65_checked : box5498_13_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram65_run (by decide +kernel)

private theorem box5498_13_gram66_run : box5498_13_gram64_right.bind (run row5498Orientation.signs 0 0x0) = box5498_13_gram64_right :=
  run_from_zero row5498Orientation.signs 0 box5498_13_gram64_right

private def box5498_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram64_right 0 0 3 8 (137092156546104) false).map Grid.toRows)
private def box5498_13_gram66_left : Option (Grid 12) := box5498_13_gram66_leftRows.map Grid.ofRows
private theorem box5498_13_gram66_left_eq : splitChild? row5498Orientation.signs box5498_13_gram64_right 0 0 3 8 (137092156546104) false = box5498_13_gram66_left := by decide +kernel

private def box5498_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram64_right 0 0 3 8 (137092156546104) true).map Grid.toRows)
private def box5498_13_gram66_right : Option (Grid 12) := box5498_13_gram66_rightRows.map Grid.ofRows
private theorem box5498_13_gram66_right_eq : splitChild? row5498Orientation.signs box5498_13_gram64_right 0 0 3 8 (137092156546104) true = box5498_13_gram66_right := by decide +kernel

private theorem box5498_13_gram67_run : box5498_13_gram66_left.bind (run row5498Orientation.signs 0 0x0) = box5498_13_gram66_left :=
  run_from_zero row5498Orientation.signs 0 box5498_13_gram66_left

private def box5498_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram66_left 0 0 2 3 (71370373839954) false).map Grid.toRows)
private def box5498_13_gram67_left : Option (Grid 12) := box5498_13_gram67_leftRows.map Grid.ofRows
private theorem box5498_13_gram67_left_eq : splitChild? row5498Orientation.signs box5498_13_gram66_left 0 0 2 3 (71370373839954) false = box5498_13_gram67_left := by decide +kernel

private def box5498_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram66_left 0 0 2 3 (71370373839954) true).map Grid.toRows)
private def box5498_13_gram67_right : Option (Grid 12) := box5498_13_gram67_rightRows.map Grid.ofRows
private theorem box5498_13_gram67_right_eq : splitChild? row5498Orientation.signs box5498_13_gram66_left 0 0 2 3 (71370373839954) true = box5498_13_gram67_right := by decide +kernel

private def box5498_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram67_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_13_gram68_run0 : Option (Grid 12) := box5498_13_gram68_run0Rows.map Grid.ofRows
private theorem box5498_13_gram68_run0_eq : (box5498_13_gram67_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_13_gram68_run0 := by decide +kernel

private theorem box5498_13_gram68_run : box5498_13_gram67_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_13_gram68_run0 :=
  box5498_13_gram68_run0_eq

def box5498_13_gram68 : Tree 12 := .close 2 0x32102163
private theorem box5498_13_gram68_checked : box5498_13_gram68.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram68_run (by decide +kernel)

private def box5498_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram67_right.bind (run row5498Orientation.signs 8 0x42b77285b465b57475837483b45364534253754353624352653264314321538774834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130))).map Grid.toRows)
private def box5498_13_gram69_run0 : Option (Grid 12) := box5498_13_gram69_run0Rows.map Grid.ofRows
private theorem box5498_13_gram69_run0_eq : (box5498_13_gram67_right.bind (run row5498Orientation.signs 8 0x42b77285b465b57475837483b45364534253754353624352653264314321538774834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130)) = box5498_13_gram69_run0 := by decide +kernel

private def box5498_13_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram69_run0.bind (run row5498Orientation.signs 8 0x42b77285b465b57475837483b45364534253754353624352653264314321538774834283438175b0b5825362b0625062813264b8))).map Grid.toRows)
private def box5498_13_gram69_run8 : Option (Grid 12) := box5498_13_gram69_run8Rows.map Grid.ofRows
private theorem box5498_13_gram69_run8_eq : (box5498_13_gram69_run0.bind (run row5498Orientation.signs 8 0x42b77285b465b57475837483b45364534253754353624352653264314321538774834283438175b0b5825362b0625062813264b8)) = box5498_13_gram69_run8 := by decide +kernel

private def box5498_13_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram69_run8.bind (run row5498Orientation.signs 8 0x42b77285b465b57475837483b45364534253754353624352653264314321538774834283))).map Grid.toRows)
private def box5498_13_gram69_run16 : Option (Grid 12) := box5498_13_gram69_run16Rows.map Grid.ofRows
private theorem box5498_13_gram69_run16_eq : (box5498_13_gram69_run8.bind (run row5498Orientation.signs 8 0x42b77285b465b57475837483b45364534253754353624352653264314321538774834283)) = box5498_13_gram69_run16 := by decide +kernel

private def box5498_13_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram69_run16.bind (run row5498Orientation.signs 8 0x42b77285b465b57475837483b453645342537543))).map Grid.toRows)
private def box5498_13_gram69_run24 : Option (Grid 12) := box5498_13_gram69_run24Rows.map Grid.ofRows
private theorem box5498_13_gram69_run24_eq : (box5498_13_gram69_run16.bind (run row5498Orientation.signs 8 0x42b77285b465b57475837483b453645342537543)) = box5498_13_gram69_run24 := by decide +kernel

private def box5498_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram69_run24.bind (run row5498Orientation.signs 2 0x42b77285))).map Grid.toRows)
private def box5498_13_gram69_run32 : Option (Grid 12) := box5498_13_gram69_run32Rows.map Grid.ofRows
private theorem box5498_13_gram69_run32_eq : (box5498_13_gram69_run24.bind (run row5498Orientation.signs 2 0x42b77285)) = box5498_13_gram69_run32 := by decide +kernel

private theorem box5498_13_gram69_run : box5498_13_gram67_right.bind (run row5498Orientation.signs 34 0x42b77285b465b57475837483b45364534253754353624352653264314321538774834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130) = box5498_13_gram69_run32 :=
  run_from_eq row5498Orientation.signs 8 26 0x42b77285b465b57475837483b45364534253754353624352653264314321538774834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130 box5498_13_gram69_run0_eq (run_from_eq row5498Orientation.signs 8 18 0x42b77285b465b57475837483b45364534253754353624352653264314321538774834283438175b0b5825362b0625062813264b8 box5498_13_gram69_run8_eq (run_from_eq row5498Orientation.signs 8 10 0x42b77285b465b57475837483b45364534253754353624352653264314321538774834283 box5498_13_gram69_run16_eq (run_from_eq row5498Orientation.signs 8 2 0x42b77285b465b57475837483b453645342537543 box5498_13_gram69_run24_eq (box5498_13_gram69_run32_eq))))

def box5498_13_gram69 : Tree 12 := .close 34 0x42b77285b465b57475837483b45364534253754353624352653264314321538774834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130
private theorem box5498_13_gram69_checked : box5498_13_gram69.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram69_run (by decide +kernel)

def box5498_13_gram67 : Tree 12 := .split 0 0x0 2 3 (71370373839954) box5498_13_gram68 box5498_13_gram69
private theorem box5498_13_gram67_checked : box5498_13_gram67.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram67_run box5498_13_gram67_left_eq box5498_13_gram67_right_eq box5498_13_gram68_checked box5498_13_gram69_checked

private def box5498_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram66_right.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132438172315387728575b0b5838173b582b0625062b3875387b283718365828632))).map Grid.toRows)
private def box5498_13_gram70_run0 : Option (Grid 12) := box5498_13_gram70_run0Rows.map Grid.ofRows
private theorem box5498_13_gram70_run0_eq : (box5498_13_gram66_right.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132438172315387728575b0b5838173b582b0625062b3875387b283718365828632)) = box5498_13_gram70_run0 := by decide +kernel

private def box5498_13_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram70_run0.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132438172315387728575b0b5838173b582))).map Grid.toRows)
private def box5498_13_gram70_run8 : Option (Grid 12) := box5498_13_gram70_run8Rows.map Grid.ofRows
private theorem box5498_13_gram70_run8_eq : (box5498_13_gram70_run0.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132438172315387728575b0b5838173b582)) = box5498_13_gram70_run8 := by decide +kernel

private def box5498_13_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram70_run8.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132))).map Grid.toRows)
private def box5498_13_gram70_run16 : Option (Grid 12) := box5498_13_gram70_run16Rows.map Grid.ofRows
private theorem box5498_13_gram70_run16_eq : (box5498_13_gram70_run8.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132)) = box5498_13_gram70_run16 := by decide +kernel

private theorem box5498_13_gram70_run : box5498_13_gram66_right.bind (run row5498Orientation.signs 24 0x74317421432142b8b495b285b5837132438172315387728575b0b5838173b582b0625062b3875387b283718365828632) = box5498_13_gram70_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x74317421432142b8b495b285b5837132438172315387728575b0b5838173b582b0625062b3875387b283718365828632 box5498_13_gram70_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x74317421432142b8b495b285b5837132438172315387728575b0b5838173b582 box5498_13_gram70_run8_eq (box5498_13_gram70_run16_eq))

def box5498_13_gram70 : Tree 12 := .close 24 0x74317421432142b8b495b285b5837132438172315387728575b0b5838173b582b0625062b3875387b283718365828632
private theorem box5498_13_gram70_checked : box5498_13_gram70.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram70_run (by decide +kernel)

def box5498_13_gram66 : Tree 12 := .split 0 0x0 3 8 (137092156546104) box5498_13_gram67 box5498_13_gram70
private theorem box5498_13_gram66_checked : box5498_13_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram66_run box5498_13_gram66_left_eq box5498_13_gram66_right_eq box5498_13_gram67_checked box5498_13_gram70_checked

def box5498_13_gram64 : Tree 12 := .split 12 0x2130b2833261613021306032326161302130603232612130 2 8 (-186300274118918) box5498_13_gram65 box5498_13_gram66
private theorem box5498_13_gram64_checked : box5498_13_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram64_run box5498_13_gram64_left_eq box5498_13_gram64_right_eq box5498_13_gram65_checked box5498_13_gram66_checked

private def box5498_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram63_right.bind (run row5498Orientation.signs 8 0xb162b0625062603232106582b36286322130321021303210b2832130))).map Grid.toRows)
private def box5498_13_gram71_run0 : Option (Grid 12) := box5498_13_gram71_run0Rows.map Grid.ofRows
private theorem box5498_13_gram71_run0_eq : (box5498_13_gram63_right.bind (run row5498Orientation.signs 8 0xb162b0625062603232106582b36286322130321021303210b2832130)) = box5498_13_gram71_run0 := by decide +kernel

private def box5498_13_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram71_run0.bind (run row5498Orientation.signs 6 0xb162b0625062603232106582))).map Grid.toRows)
private def box5498_13_gram71_run8 : Option (Grid 12) := box5498_13_gram71_run8Rows.map Grid.ofRows
private theorem box5498_13_gram71_run8_eq : (box5498_13_gram71_run0.bind (run row5498Orientation.signs 6 0xb162b0625062603232106582)) = box5498_13_gram71_run8 := by decide +kernel

private theorem box5498_13_gram71_run : box5498_13_gram63_right.bind (run row5498Orientation.signs 14 0xb162b0625062603232106582b36286322130321021303210b2832130) = box5498_13_gram71_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0xb162b0625062603232106582b36286322130321021303210b2832130 box5498_13_gram71_run0_eq (box5498_13_gram71_run8_eq)

private def box5498_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram71_run8 0 0 2 8 (-186300274118918) false).map Grid.toRows)
private def box5498_13_gram71_left : Option (Grid 12) := box5498_13_gram71_leftRows.map Grid.ofRows
private theorem box5498_13_gram71_left_eq : splitChild? row5498Orientation.signs box5498_13_gram71_run8 0 0 2 8 (-186300274118918) false = box5498_13_gram71_left := by decide +kernel

private def box5498_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram71_run8 0 0 2 8 (-186300274118918) true).map Grid.toRows)
private def box5498_13_gram71_right : Option (Grid 12) := box5498_13_gram71_rightRows.map Grid.ofRows
private theorem box5498_13_gram71_right_eq : splitChild? row5498Orientation.signs box5498_13_gram71_run8 0 0 2 8 (-186300274118918) true = box5498_13_gram71_right := by decide +kernel

private def box5498_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram71_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b05387b582b3625362b062438175b0b283b0838163b5826582806286528632))).map Grid.toRows)
private def box5498_13_gram72_run0 : Option (Grid 12) := box5498_13_gram72_run0Rows.map Grid.ofRows
private theorem box5498_13_gram72_run0_eq : (box5498_13_gram71_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b05387b582b3625362b062438175b0b283b0838163b5826582806286528632)) = box5498_13_gram72_run0 := by decide +kernel

private def box5498_13_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram72_run0.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b05387b582b3625362b062438175b0))).map Grid.toRows)
private def box5498_13_gram72_run8 : Option (Grid 12) := box5498_13_gram72_run8Rows.map Grid.ofRows
private theorem box5498_13_gram72_run8_eq : (box5498_13_gram72_run0.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b05387b582b3625362b062438175b0)) = box5498_13_gram72_run8 := by decide +kernel

private def box5498_13_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram72_run8.bind (run row5498Orientation.signs 7 0x324142b8438774b5b583b453b532))).map Grid.toRows)
private def box5498_13_gram72_run16 : Option (Grid 12) := box5498_13_gram72_run16Rows.map Grid.ofRows
private theorem box5498_13_gram72_run16_eq : (box5498_13_gram72_run8.bind (run row5498Orientation.signs 7 0x324142b8438774b5b583b453b532)) = box5498_13_gram72_run16 := by decide +kernel

private theorem box5498_13_gram72_run : box5498_13_gram71_left.bind (run row5498Orientation.signs 23 0x324142b8438774b5b583b453b53275b05387b582b3625362b062438175b0b283b0838163b5826582806286528632) = box5498_13_gram72_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0x324142b8438774b5b583b453b53275b05387b582b3625362b062438175b0b283b0838163b5826582806286528632 box5498_13_gram72_run0_eq (run_from_eq row5498Orientation.signs 8 7 0x324142b8438774b5b583b453b53275b05387b582b3625362b062438175b0 box5498_13_gram72_run8_eq (box5498_13_gram72_run16_eq))

def box5498_13_gram72 : Tree 12 := .close 23 0x324142b8438774b5b583b453b53275b05387b582b3625362b062438175b0b283b0838163b5826582806286528632
private theorem box5498_13_gram72_checked : box5498_13_gram72.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram72_run (by decide +kernel)

private def box5498_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram71_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632))).map Grid.toRows)
private def box5498_13_gram73_run0 : Option (Grid 12) := box5498_13_gram73_run0Rows.map Grid.ofRows
private theorem box5498_13_gram73_run0_eq : (box5498_13_gram71_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632)) = box5498_13_gram73_run0 := by decide +kernel

private theorem box5498_13_gram73_run : box5498_13_gram71_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632) = box5498_13_gram73_run0 :=
  box5498_13_gram73_run0_eq

private def box5498_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram73_run0 0 0 3 8 (137092156546104) false).map Grid.toRows)
private def box5498_13_gram73_left : Option (Grid 12) := box5498_13_gram73_leftRows.map Grid.ofRows
private theorem box5498_13_gram73_left_eq : splitChild? row5498Orientation.signs box5498_13_gram73_run0 0 0 3 8 (137092156546104) false = box5498_13_gram73_left := by decide +kernel

private def box5498_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram73_run0 0 0 3 8 (137092156546104) true).map Grid.toRows)
private def box5498_13_gram73_right : Option (Grid 12) := box5498_13_gram73_rightRows.map Grid.ofRows
private theorem box5498_13_gram73_right_eq : splitChild? row5498Orientation.signs box5498_13_gram73_run0 0 0 3 8 (137092156546104) true = box5498_13_gram73_right := by decide +kernel

private def box5498_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram73_left.bind (run row5498Orientation.signs 8 0x5432432142b8b45343514251532051205063514265324251532051205387506351426532425175b05320512042b8b495b583506365325387))).map Grid.toRows)
private def box5498_13_gram74_run0 : Option (Grid 12) := box5498_13_gram74_run0Rows.map Grid.ofRows
private theorem box5498_13_gram74_run0_eq : (box5498_13_gram73_left.bind (run row5498Orientation.signs 8 0x5432432142b8b45343514251532051205063514265324251532051205387506351426532425175b05320512042b8b495b583506365325387)) = box5498_13_gram74_run0 := by decide +kernel

private def box5498_13_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram74_run0.bind (run row5498Orientation.signs 8 0x5432432142b8b45343514251532051205063514265324251532051205387506351426532425175b0))).map Grid.toRows)
private def box5498_13_gram74_run8 : Option (Grid 12) := box5498_13_gram74_run8Rows.map Grid.ofRows
private theorem box5498_13_gram74_run8_eq : (box5498_13_gram74_run0.bind (run row5498Orientation.signs 8 0x5432432142b8b45343514251532051205063514265324251532051205387506351426532425175b0)) = box5498_13_gram74_run8 := by decide +kernel

private def box5498_13_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram74_run8.bind (run row5498Orientation.signs 8 0x5432432142b8b45343514251532051205063514265324251))).map Grid.toRows)
private def box5498_13_gram74_run16 : Option (Grid 12) := box5498_13_gram74_run16Rows.map Grid.ofRows
private theorem box5498_13_gram74_run16_eq : (box5498_13_gram74_run8.bind (run row5498Orientation.signs 8 0x5432432142b8b45343514251532051205063514265324251)) = box5498_13_gram74_run16 := by decide +kernel

private def box5498_13_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram74_run16.bind (run row5498Orientation.signs 4 0x5432432142b8b453))).map Grid.toRows)
private def box5498_13_gram74_run24 : Option (Grid 12) := box5498_13_gram74_run24Rows.map Grid.ofRows
private theorem box5498_13_gram74_run24_eq : (box5498_13_gram74_run16.bind (run row5498Orientation.signs 4 0x5432432142b8b453)) = box5498_13_gram74_run24 := by decide +kernel

private theorem box5498_13_gram74_run : box5498_13_gram73_left.bind (run row5498Orientation.signs 28 0x5432432142b8b45343514251532051205063514265324251532051205387506351426532425175b05320512042b8b495b583506365325387) = box5498_13_gram74_run24 :=
  run_from_eq row5498Orientation.signs 8 20 0x5432432142b8b45343514251532051205063514265324251532051205387506351426532425175b05320512042b8b495b583506365325387 box5498_13_gram74_run0_eq (run_from_eq row5498Orientation.signs 8 12 0x5432432142b8b45343514251532051205063514265324251532051205387506351426532425175b0 box5498_13_gram74_run8_eq (run_from_eq row5498Orientation.signs 8 4 0x5432432142b8b45343514251532051205063514265324251 box5498_13_gram74_run16_eq (box5498_13_gram74_run24_eq)))

def box5498_13_gram74 : Tree 12 := .close 28 0x5432432142b8b45343514251532051205063514265324251532051205387506351426532425175b05320512042b8b495b583506365325387
private theorem box5498_13_gram74_checked : box5498_13_gram74.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram74_run (by decide +kernel)

private def box5498_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram73_right.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b34283b453b582b362438153b8538781b3b2837183))).map Grid.toRows)
private def box5498_13_gram75_run0 : Option (Grid 12) := box5498_13_gram75_run0Rows.map Grid.ofRows
private theorem box5498_13_gram75_run0_eq : (box5498_13_gram73_right.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b34283b453b582b362438153b8538781b3b2837183)) = box5498_13_gram75_run0 := by decide +kernel

private def box5498_13_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram75_run0.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b34283b453))).map Grid.toRows)
private def box5498_13_gram75_run8 : Option (Grid 12) := box5498_13_gram75_run8Rows.map Grid.ofRows
private theorem box5498_13_gram75_run8_eq : (box5498_13_gram75_run0.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b34283b453)) = box5498_13_gram75_run8 := by decide +kernel

private def box5498_13_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram75_run8.bind (run row5498Orientation.signs 2 0x54324271))).map Grid.toRows)
private def box5498_13_gram75_run16 : Option (Grid 12) := box5498_13_gram75_run16Rows.map Grid.ofRows
private theorem box5498_13_gram75_run16_eq : (box5498_13_gram75_run8.bind (run row5498Orientation.signs 2 0x54324271)) = box5498_13_gram75_run16 := by decide +kernel

private theorem box5498_13_gram75_run : box5498_13_gram73_right.bind (run row5498Orientation.signs 18 0x543242717431432142b85387728575b34283b453b582b362438153b8538781b3b2837183) = box5498_13_gram75_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x543242717431432142b85387728575b34283b453b582b362438153b8538781b3b2837183 box5498_13_gram75_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x543242717431432142b85387728575b34283b453 box5498_13_gram75_run8_eq (box5498_13_gram75_run16_eq))

def box5498_13_gram75 : Tree 12 := .close 18 0x543242717431432142b85387728575b34283b453b582b362438153b8538781b3b2837183
private theorem box5498_13_gram75_checked : box5498_13_gram75.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram75_run (by decide +kernel)

def box5498_13_gram73 : Tree 12 := .split 6 0x75b053625062b58265828632 3 8 (137092156546104) box5498_13_gram74 box5498_13_gram75
private theorem box5498_13_gram73_checked : box5498_13_gram73.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram73_run box5498_13_gram73_left_eq box5498_13_gram73_right_eq box5498_13_gram74_checked box5498_13_gram75_checked

def box5498_13_gram71 : Tree 12 := .split 14 0xb162b0625062603232106582b36286322130321021303210b2832130 2 8 (-186300274118918) box5498_13_gram72 box5498_13_gram73
private theorem box5498_13_gram71_checked : box5498_13_gram71.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram71_run box5498_13_gram71_left_eq box5498_13_gram71_right_eq box5498_13_gram72_checked box5498_13_gram73_checked

def box5498_13_gram63 : Tree 12 := .split 0 0x0 2 3 (86627610992118) box5498_13_gram64 box5498_13_gram71
private theorem box5498_13_gram63_checked : box5498_13_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram63_run box5498_13_gram63_left_eq box5498_13_gram63_right_eq box5498_13_gram64_checked box5498_13_gram71_checked

private def box5498_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram62_right.bind (run row5498Orientation.signs 8 0x54737543432174804280213053b842b843873286b46580b3648365b2b582b562b0628062748143813261863182314031213064b853a7b387a38743873286b283718386738163))).map Grid.toRows)
private def box5498_13_gram76_run0 : Option (Grid 12) := box5498_13_gram76_run0Rows.map Grid.ofRows
private theorem box5498_13_gram76_run0_eq : (box5498_13_gram62_right.bind (run row5498Orientation.signs 8 0x54737543432174804280213053b842b843873286b46580b3648365b2b582b562b0628062748143813261863182314031213064b853a7b387a38743873286b283718386738163)) = box5498_13_gram76_run0 := by decide +kernel

private def box5498_13_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram76_run0.bind (run row5498Orientation.signs 8 0x54737543432174804280213053b842b843873286b46580b3648365b2b582b562b0628062748143813261863182314031213064b853a7))).map Grid.toRows)
private def box5498_13_gram76_run8 : Option (Grid 12) := box5498_13_gram76_run8Rows.map Grid.ofRows
private theorem box5498_13_gram76_run8_eq : (box5498_13_gram76_run0.bind (run row5498Orientation.signs 8 0x54737543432174804280213053b842b843873286b46580b3648365b2b582b562b0628062748143813261863182314031213064b853a7)) = box5498_13_gram76_run8 := by decide +kernel

private def box5498_13_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram76_run8.bind (run row5498Orientation.signs 8 0x54737543432174804280213053b842b843873286b46580b3648365b2b582b562b06280627481))).map Grid.toRows)
private def box5498_13_gram76_run16 : Option (Grid 12) := box5498_13_gram76_run16Rows.map Grid.ofRows
private theorem box5498_13_gram76_run16_eq : (box5498_13_gram76_run8.bind (run row5498Orientation.signs 8 0x54737543432174804280213053b842b843873286b46580b3648365b2b582b562b06280627481)) = box5498_13_gram76_run16 := by decide +kernel

private def box5498_13_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram76_run16.bind (run row5498Orientation.signs 8 0x54737543432174804280213053b842b843873286b465))).map Grid.toRows)
private def box5498_13_gram76_run24 : Option (Grid 12) := box5498_13_gram76_run24Rows.map Grid.ofRows
private theorem box5498_13_gram76_run24_eq : (box5498_13_gram76_run16.bind (run row5498Orientation.signs 8 0x54737543432174804280213053b842b843873286b465)) = box5498_13_gram76_run24 := by decide +kernel

private def box5498_13_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram76_run24.bind (run row5498Orientation.signs 3 0x547375434321))).map Grid.toRows)
private def box5498_13_gram76_run32 : Option (Grid 12) := box5498_13_gram76_run32Rows.map Grid.ofRows
private theorem box5498_13_gram76_run32_eq : (box5498_13_gram76_run24.bind (run row5498Orientation.signs 3 0x547375434321)) = box5498_13_gram76_run32 := by decide +kernel

private theorem box5498_13_gram76_run : box5498_13_gram62_right.bind (run row5498Orientation.signs 35 0x54737543432174804280213053b842b843873286b46580b3648365b2b582b562b0628062748143813261863182314031213064b853a7b387a38743873286b283718386738163) = box5498_13_gram76_run32 :=
  run_from_eq row5498Orientation.signs 8 27 0x54737543432174804280213053b842b843873286b46580b3648365b2b582b562b0628062748143813261863182314031213064b853a7b387a38743873286b283718386738163 box5498_13_gram76_run0_eq (run_from_eq row5498Orientation.signs 8 19 0x54737543432174804280213053b842b843873286b46580b3648365b2b582b562b0628062748143813261863182314031213064b853a7 box5498_13_gram76_run8_eq (run_from_eq row5498Orientation.signs 8 11 0x54737543432174804280213053b842b843873286b46580b3648365b2b582b562b06280627481 box5498_13_gram76_run16_eq (run_from_eq row5498Orientation.signs 8 3 0x54737543432174804280213053b842b843873286b465 box5498_13_gram76_run24_eq (box5498_13_gram76_run32_eq))))

def box5498_13_gram76 : Tree 12 := .close 35 0x54737543432174804280213053b842b843873286b46580b3648365b2b582b562b0628062748143813261863182314031213064b853a7b387a38743873286b283718386738163
private theorem box5498_13_gram76_checked : box5498_13_gram76.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram76_run (by decide +kernel)

def box5498_13_gram62 : Tree 12 := .split 1 0x8652 3 8 (158974129434860) box5498_13_gram63 box5498_13_gram76
private theorem box5498_13_gram62_checked : box5498_13_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram62_run box5498_13_gram62_left_eq box5498_13_gram62_right_eq box5498_13_gram63_checked box5498_13_gram76_checked

private def box5498_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram61_right.bind (run row5498Orientation.signs 1 0x7285))).map Grid.toRows)
private def box5498_13_gram77_run0 : Option (Grid 12) := box5498_13_gram77_run0Rows.map Grid.ofRows
private theorem box5498_13_gram77_run0_eq : (box5498_13_gram61_right.bind (run row5498Orientation.signs 1 0x7285)) = box5498_13_gram77_run0 := by decide +kernel

private theorem box5498_13_gram77_run : box5498_13_gram61_right.bind (run row5498Orientation.signs 1 0x7285) = box5498_13_gram77_run0 :=
  box5498_13_gram77_run0_eq

private def box5498_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram77_run0 0 0 3 8 (158974129434860) false).map Grid.toRows)
private def box5498_13_gram77_left : Option (Grid 12) := box5498_13_gram77_leftRows.map Grid.ofRows
private theorem box5498_13_gram77_left_eq : splitChild? row5498Orientation.signs box5498_13_gram77_run0 0 0 3 8 (158974129434860) false = box5498_13_gram77_left := by decide +kernel

private def box5498_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram77_run0 0 0 3 8 (158974129434860) true).map Grid.toRows)
private def box5498_13_gram77_right : Option (Grid 12) := box5498_13_gram77_rightRows.map Grid.ofRows
private theorem box5498_13_gram77_right_eq : splitChild? row5498Orientation.signs box5498_13_gram77_run0 0 0 3 8 (158974129434860) true = box5498_13_gram77_right := by decide +kernel

private def box5498_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram77_left.bind (run row5498Orientation.signs 2 0x53877183))).map Grid.toRows)
private def box5498_13_gram78_run0 : Option (Grid 12) := box5498_13_gram78_run0Rows.map Grid.ofRows
private theorem box5498_13_gram78_run0_eq : (box5498_13_gram77_left.bind (run row5498Orientation.signs 2 0x53877183)) = box5498_13_gram78_run0 := by decide +kernel

private theorem box5498_13_gram78_run : box5498_13_gram77_left.bind (run row5498Orientation.signs 2 0x53877183) = box5498_13_gram78_run0 :=
  box5498_13_gram78_run0_eq

private def box5498_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram78_run0 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5498_13_gram78_left : Option (Grid 12) := box5498_13_gram78_leftRows.map Grid.ofRows
private theorem box5498_13_gram78_left_eq : splitChild? row5498Orientation.signs box5498_13_gram78_run0 0 0 2 3 (86627610992118) false = box5498_13_gram78_left := by decide +kernel

private def box5498_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram78_run0 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5498_13_gram78_right : Option (Grid 12) := box5498_13_gram78_rightRows.map Grid.ofRows
private theorem box5498_13_gram78_right_eq : splitChild? row5498Orientation.signs box5498_13_gram78_run0 0 0 2 3 (86627610992118) true = box5498_13_gram78_right := by decide +kernel

private def box5498_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram78_left.bind (run row5498Orientation.signs 8 0x213032617231613021306032326161302130603232612130))).map Grid.toRows)
private def box5498_13_gram79_run0 : Option (Grid 12) := box5498_13_gram79_run0Rows.map Grid.ofRows
private theorem box5498_13_gram79_run0_eq : (box5498_13_gram78_left.bind (run row5498Orientation.signs 8 0x213032617231613021306032326161302130603232612130)) = box5498_13_gram79_run0 := by decide +kernel

private def box5498_13_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram79_run0.bind (run row5498Orientation.signs 4 0x2130326172316130))).map Grid.toRows)
private def box5498_13_gram79_run8 : Option (Grid 12) := box5498_13_gram79_run8Rows.map Grid.ofRows
private theorem box5498_13_gram79_run8_eq : (box5498_13_gram79_run0.bind (run row5498Orientation.signs 4 0x2130326172316130)) = box5498_13_gram79_run8 := by decide +kernel

private theorem box5498_13_gram79_run : box5498_13_gram78_left.bind (run row5498Orientation.signs 12 0x213032617231613021306032326161302130603232612130) = box5498_13_gram79_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x213032617231613021306032326161302130603232612130 box5498_13_gram79_run0_eq (box5498_13_gram79_run8_eq)

private def box5498_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram79_run8 0 0 2 8 (-140980850685607) false).map Grid.toRows)
private def box5498_13_gram79_left : Option (Grid 12) := box5498_13_gram79_leftRows.map Grid.ofRows
private theorem box5498_13_gram79_left_eq : splitChild? row5498Orientation.signs box5498_13_gram79_run8 0 0 2 8 (-140980850685607) false = box5498_13_gram79_left := by decide +kernel

private def box5498_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram79_run8 0 0 2 8 (-140980850685607) true).map Grid.toRows)
private def box5498_13_gram79_right : Option (Grid 12) := box5498_13_gram79_rightRows.map Grid.ofRows
private theorem box5498_13_gram79_right_eq : splitChild? row5498Orientation.signs box5498_13_gram79_run8 0 0 2 8 (-140980850685607) true = box5498_13_gram79_right := by decide +kernel

private def box5498_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram79_left.bind (run row5498Orientation.signs 8 0xb763b372b271326172317621b1877285b173754371327285754074834031432153625062438142b8b2864285658281628632))).map Grid.toRows)
private def box5498_13_gram80_run0 : Option (Grid 12) := box5498_13_gram80_run0Rows.map Grid.ofRows
private theorem box5498_13_gram80_run0_eq : (box5498_13_gram79_left.bind (run row5498Orientation.signs 8 0xb763b372b271326172317621b1877285b173754371327285754074834031432153625062438142b8b2864285658281628632)) = box5498_13_gram80_run0 := by decide +kernel

private def box5498_13_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram80_run0.bind (run row5498Orientation.signs 8 0xb763b372b271326172317621b1877285b17375437132728575407483403143215362))).map Grid.toRows)
private def box5498_13_gram80_run8 : Option (Grid 12) := box5498_13_gram80_run8Rows.map Grid.ofRows
private theorem box5498_13_gram80_run8_eq : (box5498_13_gram80_run0.bind (run row5498Orientation.signs 8 0xb763b372b271326172317621b1877285b17375437132728575407483403143215362)) = box5498_13_gram80_run8 := by decide +kernel

private def box5498_13_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram80_run8.bind (run row5498Orientation.signs 8 0xb763b372b271326172317621b1877285b173))).map Grid.toRows)
private def box5498_13_gram80_run16 : Option (Grid 12) := box5498_13_gram80_run16Rows.map Grid.ofRows
private theorem box5498_13_gram80_run16_eq : (box5498_13_gram80_run8.bind (run row5498Orientation.signs 8 0xb763b372b271326172317621b1877285b173)) = box5498_13_gram80_run16 := by decide +kernel

private def box5498_13_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram80_run16.bind (run row5498Orientation.signs 1 0xb763))).map Grid.toRows)
private def box5498_13_gram80_run24 : Option (Grid 12) := box5498_13_gram80_run24Rows.map Grid.ofRows
private theorem box5498_13_gram80_run24_eq : (box5498_13_gram80_run16.bind (run row5498Orientation.signs 1 0xb763)) = box5498_13_gram80_run24 := by decide +kernel

private theorem box5498_13_gram80_run : box5498_13_gram79_left.bind (run row5498Orientation.signs 25 0xb763b372b271326172317621b1877285b173754371327285754074834031432153625062438142b8b2864285658281628632) = box5498_13_gram80_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0xb763b372b271326172317621b1877285b173754371327285754074834031432153625062438142b8b2864285658281628632 box5498_13_gram80_run0_eq (run_from_eq row5498Orientation.signs 8 9 0xb763b372b271326172317621b1877285b17375437132728575407483403143215362 box5498_13_gram80_run8_eq (run_from_eq row5498Orientation.signs 8 1 0xb763b372b271326172317621b1877285b173 box5498_13_gram80_run16_eq (box5498_13_gram80_run24_eq)))

def box5498_13_gram80 : Tree 12 := .close 25 0xb763b372b271326172317621b1877285b173754371327285754074834031432153625062438142b8b2864285658281628632
private theorem box5498_13_gram80_checked : box5498_13_gram80.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram79_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram80_run (by decide +kernel)

private def box5498_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram79_right.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717483b173b17271324381b187b286728581628632))).map Grid.toRows)
private def box5498_13_gram81_run0 : Option (Grid 12) := box5498_13_gram81_run0Rows.map Grid.ofRows
private theorem box5498_13_gram81_run0_eq : (box5498_13_gram79_right.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717483b173b17271324381b187b286728581628632)) = box5498_13_gram81_run0 := by decide +kernel

private def box5498_13_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram81_run0.bind (run row5498Orientation.signs 6 0x21b6b184b471b2717483b173))).map Grid.toRows)
private def box5498_13_gram81_run8 : Option (Grid 12) := box5498_13_gram81_run8Rows.map Grid.ofRows
private theorem box5498_13_gram81_run8_eq : (box5498_13_gram81_run0.bind (run row5498Orientation.signs 6 0x21b6b184b471b2717483b173)) = box5498_13_gram81_run8 := by decide +kernel

private theorem box5498_13_gram81_run : box5498_13_gram79_right.bind (run row5498Orientation.signs 14 0x21b6b184b471b2717483b173b17271324381b187b286728581628632) = box5498_13_gram81_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x21b6b184b471b2717483b173b17271324381b187b286728581628632 box5498_13_gram81_run0_eq (box5498_13_gram81_run8_eq)

def box5498_13_gram81 : Tree 12 := .close 14 0x21b6b184b471b2717483b173b17271324381b187b286728581628632
private theorem box5498_13_gram81_checked : box5498_13_gram81.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram81_run (by decide +kernel)

def box5498_13_gram79 : Tree 12 := .split 12 0x213032617231613021306032326161302130603232612130 2 8 (-140980850685607) box5498_13_gram80 box5498_13_gram81
private theorem box5498_13_gram79_checked : box5498_13_gram79.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram79_run box5498_13_gram79_left_eq box5498_13_gram79_right_eq box5498_13_gram80_checked box5498_13_gram81_checked

private def box5498_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram78_right.bind (run row5498Orientation.signs 8 0x438172312130321081628632213032102130))).map Grid.toRows)
private def box5498_13_gram82_run0 : Option (Grid 12) := box5498_13_gram82_run0Rows.map Grid.ofRows
private theorem box5498_13_gram82_run0_eq : (box5498_13_gram78_right.bind (run row5498Orientation.signs 8 0x438172312130321081628632213032102130)) = box5498_13_gram82_run0 := by decide +kernel

private def box5498_13_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram82_run0.bind (run row5498Orientation.signs 1 0x4381))).map Grid.toRows)
private def box5498_13_gram82_run8 : Option (Grid 12) := box5498_13_gram82_run8Rows.map Grid.ofRows
private theorem box5498_13_gram82_run8_eq : (box5498_13_gram82_run0.bind (run row5498Orientation.signs 1 0x4381)) = box5498_13_gram82_run8 := by decide +kernel

private theorem box5498_13_gram82_run : box5498_13_gram78_right.bind (run row5498Orientation.signs 9 0x438172312130321081628632213032102130) = box5498_13_gram82_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x438172312130321081628632213032102130 box5498_13_gram82_run0_eq (box5498_13_gram82_run8_eq)

private def box5498_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram82_run8 0 0 2 8 (-140980850685607) false).map Grid.toRows)
private def box5498_13_gram82_left : Option (Grid 12) := box5498_13_gram82_leftRows.map Grid.ofRows
private theorem box5498_13_gram82_left_eq : splitChild? row5498Orientation.signs box5498_13_gram82_run8 0 0 2 8 (-140980850685607) false = box5498_13_gram82_left := by decide +kernel

private def box5498_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram82_run8 0 0 2 8 (-140980850685607) true).map Grid.toRows)
private def box5498_13_gram82_right : Option (Grid 12) := box5498_13_gram82_rightRows.map Grid.ofRows
private theorem box5498_13_gram82_right_eq : splitChild? row5498Orientation.signs box5498_13_gram82_run8 0 0 2 8 (-140980850685607) true = box5498_13_gram82_right := by decide +kernel

private def box5498_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram82_left.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582))).map Grid.toRows)
private def box5498_13_gram83_run0 : Option (Grid 12) := box5498_13_gram83_run0Rows.map Grid.ofRows
private theorem box5498_13_gram83_run0_eq : (box5498_13_gram82_left.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582)) = box5498_13_gram83_run0 := by decide +kernel

private def box5498_13_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram83_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b47042304210))).map Grid.toRows)
private def box5498_13_gram83_run8 : Option (Grid 12) := box5498_13_gram83_run8Rows.map Grid.ofRows
private theorem box5498_13_gram83_run8_eq : (box5498_13_gram83_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b47042304210)) = box5498_13_gram83_run8 := by decide +kernel

private def box5498_13_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram83_run8.bind (run row5498Orientation.signs 3 0x543243214230))).map Grid.toRows)
private def box5498_13_gram83_run16 : Option (Grid 12) := box5498_13_gram83_run16Rows.map Grid.ofRows
private theorem box5498_13_gram83_run16_eq : (box5498_13_gram83_run8.bind (run row5498Orientation.signs 3 0x543243214230)) = box5498_13_gram83_run16 := by decide +kernel

private theorem box5498_13_gram83_run : box5498_13_gram82_left.bind (run row5498Orientation.signs 19 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582) = box5498_13_gram83_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582 box5498_13_gram83_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x54324321423042b85387754353424321b47042304210 box5498_13_gram83_run8_eq (box5498_13_gram83_run16_eq))

def box5498_13_gram83 : Tree 12 := .close 19 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582
private theorem box5498_13_gram83_checked : box5498_13_gram83.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram83_run (by decide +kernel)

private def box5498_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram82_right.bind (run row5498Orientation.signs 8 0x3120328772857543724374214321748042304210718353627481803140318321432142b8b286728542856582816280628632))).map Grid.toRows)
private def box5498_13_gram84_run0 : Option (Grid 12) := box5498_13_gram84_run0Rows.map Grid.ofRows
private theorem box5498_13_gram84_run0_eq : (box5498_13_gram82_right.bind (run row5498Orientation.signs 8 0x3120328772857543724374214321748042304210718353627481803140318321432142b8b286728542856582816280628632)) = box5498_13_gram84_run0 := by decide +kernel

private def box5498_13_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram84_run0.bind (run row5498Orientation.signs 8 0x31203287728575437243742143217480423042107183536274818031403183214321))).map Grid.toRows)
private def box5498_13_gram84_run8 : Option (Grid 12) := box5498_13_gram84_run8Rows.map Grid.ofRows
private theorem box5498_13_gram84_run8_eq : (box5498_13_gram84_run0.bind (run row5498Orientation.signs 8 0x31203287728575437243742143217480423042107183536274818031403183214321)) = box5498_13_gram84_run8 := by decide +kernel

private def box5498_13_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram84_run8.bind (run row5498Orientation.signs 8 0x312032877285754372437421432174804230))).map Grid.toRows)
private def box5498_13_gram84_run16 : Option (Grid 12) := box5498_13_gram84_run16Rows.map Grid.ofRows
private theorem box5498_13_gram84_run16_eq : (box5498_13_gram84_run8.bind (run row5498Orientation.signs 8 0x312032877285754372437421432174804230)) = box5498_13_gram84_run16 := by decide +kernel

private def box5498_13_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram84_run16.bind (run row5498Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5498_13_gram84_run24 : Option (Grid 12) := box5498_13_gram84_run24Rows.map Grid.ofRows
private theorem box5498_13_gram84_run24_eq : (box5498_13_gram84_run16.bind (run row5498Orientation.signs 1 0x3120)) = box5498_13_gram84_run24 := by decide +kernel

private theorem box5498_13_gram84_run : box5498_13_gram82_right.bind (run row5498Orientation.signs 25 0x3120328772857543724374214321748042304210718353627481803140318321432142b8b286728542856582816280628632) = box5498_13_gram84_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0x3120328772857543724374214321748042304210718353627481803140318321432142b8b286728542856582816280628632 box5498_13_gram84_run0_eq (run_from_eq row5498Orientation.signs 8 9 0x31203287728575437243742143217480423042107183536274818031403183214321 box5498_13_gram84_run8_eq (run_from_eq row5498Orientation.signs 8 1 0x312032877285754372437421432174804230 box5498_13_gram84_run16_eq (box5498_13_gram84_run24_eq)))

def box5498_13_gram84 : Tree 12 := .close 25 0x3120328772857543724374214321748042304210718353627481803140318321432142b8b286728542856582816280628632
private theorem box5498_13_gram84_checked : box5498_13_gram84.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram84_run (by decide +kernel)

def box5498_13_gram82 : Tree 12 := .split 9 0x438172312130321081628632213032102130 2 8 (-140980850685607) box5498_13_gram83 box5498_13_gram84
private theorem box5498_13_gram82_checked : box5498_13_gram82.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram78_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram82_run box5498_13_gram82_left_eq box5498_13_gram82_right_eq box5498_13_gram83_checked box5498_13_gram84_checked

def box5498_13_gram78 : Tree 12 := .split 2 0x53877183 2 3 (86627610992118) box5498_13_gram79 box5498_13_gram82
private theorem box5498_13_gram78_checked : box5498_13_gram78.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram78_run box5498_13_gram78_left_eq box5498_13_gram78_right_eq box5498_13_gram79_checked box5498_13_gram82_checked

private def box5498_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram77_right.bind (run row5498Orientation.signs 8 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b65386b184b0746173716340317480b470438786b376b380b3b083b06274814381726180314031b3874387b28371838163))).map Grid.toRows)
private def box5498_13_gram85_run0 : Option (Grid 12) := box5498_13_gram85_run0Rows.map Grid.ofRows
private theorem box5498_13_gram85_run0_eq : (box5498_13_gram77_right.bind (run row5498Orientation.signs 8 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b65386b184b0746173716340317480b470438786b376b380b3b083b06274814381726180314031b3874387b28371838163)) = box5498_13_gram85_run0 := by decide +kernel

private def box5498_13_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram85_run0.bind (run row5498Orientation.signs 8 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b65386b184b0746173716340317480b470438786b376b380b3b083b06274814381))).map Grid.toRows)
private def box5498_13_gram85_run8 : Option (Grid 12) := box5498_13_gram85_run8Rows.map Grid.ofRows
private theorem box5498_13_gram85_run8_eq : (box5498_13_gram85_run0.bind (run row5498Orientation.signs 8 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b65386b184b0746173716340317480b470438786b376b380b3b083b06274814381)) = box5498_13_gram85_run8 := by decide +kernel

private def box5498_13_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram85_run8.bind (run row5498Orientation.signs 8 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b65386b184b0746173716340317480b470))).map Grid.toRows)
private def box5498_13_gram85_run16 : Option (Grid 12) := box5498_13_gram85_run16Rows.map Grid.ofRows
private theorem box5498_13_gram85_run16_eq : (box5498_13_gram85_run8.bind (run row5498Orientation.signs 8 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b65386b184b0746173716340317480b470)) = box5498_13_gram85_run16 := by decide +kernel

private def box5498_13_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram85_run16.bind (run row5498Orientation.signs 8 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b6))).map Grid.toRows)
private def box5498_13_gram85_run24 : Option (Grid 12) := box5498_13_gram85_run24Rows.map Grid.ofRows
private theorem box5498_13_gram85_run24_eq : (box5498_13_gram85_run16.bind (run row5498Orientation.signs 8 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b6)) = box5498_13_gram85_run24 := by decide +kernel

private def box5498_13_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram85_run24.bind (run row5498Orientation.signs 8 0x705440b375437043b0627542534250424271b26132613241403174214321))).map Grid.toRows)
private def box5498_13_gram85_run32 : Option (Grid 12) := box5498_13_gram85_run32Rows.map Grid.ofRows
private theorem box5498_13_gram85_run32_eq : (box5498_13_gram85_run24.bind (run row5498Orientation.signs 8 0x705440b375437043b0627542534250424271b26132613241403174214321)) = box5498_13_gram85_run32 := by decide +kernel

private def box5498_13_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram85_run32.bind (run row5498Orientation.signs 7 0x705440b375437043b06275425342))).map Grid.toRows)
private def box5498_13_gram85_run40 : Option (Grid 12) := box5498_13_gram85_run40Rows.map Grid.ofRows
private theorem box5498_13_gram85_run40_eq : (box5498_13_gram85_run32.bind (run row5498Orientation.signs 7 0x705440b375437043b06275425342)) = box5498_13_gram85_run40 := by decide +kernel

private theorem box5498_13_gram85_run : box5498_13_gram77_right.bind (run row5498Orientation.signs 47 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b65386b184b0746173716340317480b470438786b376b380b3b083b06274814381726180314031b3874387b28371838163) = box5498_13_gram85_run40 :=
  run_from_eq row5498Orientation.signs 8 39 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b65386b184b0746173716340317480b470438786b376b380b3b083b06274814381726180314031b3874387b28371838163 box5498_13_gram85_run0_eq (run_from_eq row5498Orientation.signs 8 31 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b65386b184b0746173716340317480b470438786b376b380b3b083b06274814381 box5498_13_gram85_run8_eq (run_from_eq row5498Orientation.signs 8 23 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b65386b184b0746173716340317480b470 box5498_13_gram85_run16_eq (run_from_eq row5498Orientation.signs 8 15 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b6 box5498_13_gram85_run24_eq (run_from_eq row5498Orientation.signs 8 7 0x705440b375437043b0627542534250424271b26132613241403174214321 box5498_13_gram85_run32_eq (box5498_13_gram85_run40_eq)))))

def box5498_13_gram85 : Tree 12 := .close 47 0x705440b375437043b0627542534250424271b261326132414031742143217480b13021304210321042b8438721b65386b184b0746173716340317480b470438786b376b380b3b083b06274814381726180314031b3874387b28371838163
private theorem box5498_13_gram85_checked : box5498_13_gram85.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram85_run (by decide +kernel)

def box5498_13_gram77 : Tree 12 := .split 1 0x7285 3 8 (158974129434860) box5498_13_gram78 box5498_13_gram85
private theorem box5498_13_gram77_checked : box5498_13_gram77.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram77_run box5498_13_gram77_left_eq box5498_13_gram77_right_eq box5498_13_gram78_checked box5498_13_gram85_checked

def box5498_13_gram61 : Tree 12 := .split 0 0x0 2 8 (-163640562402262) box5498_13_gram62 box5498_13_gram77
theorem box5498_13_gram61_checked : box5498_13_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram61_run box5498_13_gram61_left_eq box5498_13_gram61_right_eq box5498_13_gram62_checked box5498_13_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
