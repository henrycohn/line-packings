module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box12.Bounds

/-! # Gram checks for row 5498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5498_12_gram59_run : box5498_12_gram1_right.bind (run row5498Orientation.signs 0 0x0) = box5498_12_gram1_right :=
  run_from_zero row5498Orientation.signs 0 box5498_12_gram1_right

private def box5498_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram1_right 0 0 2 8 (-163089952817595) false).map Grid.toRows)
private def box5498_12_gram59_left : Option (Grid 12) := box5498_12_gram59_leftRows.map Grid.ofRows
private theorem box5498_12_gram59_left_eq : splitChild? row5498Orientation.signs box5498_12_gram1_right 0 0 2 8 (-163089952817595) false = box5498_12_gram59_left := by decide +kernel

private def box5498_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram1_right 0 0 2 8 (-163089952817595) true).map Grid.toRows)
private def box5498_12_gram59_right : Option (Grid 12) := box5498_12_gram59_rightRows.map Grid.ofRows
private theorem box5498_12_gram59_right_eq : splitChild? row5498Orientation.signs box5498_12_gram1_right 0 0 2 8 (-163089952817595) true = box5498_12_gram59_right := by decide +kernel

private def box5498_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram59_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_12_gram60_run0 : Option (Grid 12) := box5498_12_gram60_run0Rows.map Grid.ofRows
private theorem box5498_12_gram60_run0_eq : (box5498_12_gram59_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_12_gram60_run0 := by decide +kernel

private theorem box5498_12_gram60_run : box5498_12_gram59_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_12_gram60_run0 :=
  box5498_12_gram60_run0_eq

private def box5498_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram60_run0 0 0 3 8 (159407277986785) false).map Grid.toRows)
private def box5498_12_gram60_left : Option (Grid 12) := box5498_12_gram60_leftRows.map Grid.ofRows
private theorem box5498_12_gram60_left_eq : splitChild? row5498Orientation.signs box5498_12_gram60_run0 0 0 3 8 (159407277986785) false = box5498_12_gram60_left := by decide +kernel

private def box5498_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram60_run0 0 0 3 8 (159407277986785) true).map Grid.toRows)
private def box5498_12_gram60_right : Option (Grid 12) := box5498_12_gram60_rightRows.map Grid.ofRows
private theorem box5498_12_gram60_right_eq : splitChild? row5498Orientation.signs box5498_12_gram60_run0 0 0 3 8 (159407277986785) true = box5498_12_gram60_right := by decide +kernel

private theorem box5498_12_gram61_run : box5498_12_gram60_left.bind (run row5498Orientation.signs 0 0x0) = box5498_12_gram60_left :=
  run_from_zero row5498Orientation.signs 0 box5498_12_gram60_left

private def box5498_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram60_left 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5498_12_gram61_left : Option (Grid 12) := box5498_12_gram61_leftRows.map Grid.ofRows
private theorem box5498_12_gram61_left_eq : splitChild? row5498Orientation.signs box5498_12_gram60_left 0 0 2 3 (85844007689691) false = box5498_12_gram61_left := by decide +kernel

private def box5498_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram60_left 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5498_12_gram61_right : Option (Grid 12) := box5498_12_gram61_rightRows.map Grid.ofRows
private theorem box5498_12_gram61_right_eq : splitChild? row5498Orientation.signs box5498_12_gram60_left 0 0 2 3 (85844007689691) true = box5498_12_gram61_right := by decide +kernel

private def box5498_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram61_left.bind (run row5498Orientation.signs 8 0x2130b2833261613021306032326161302130603232612130))).map Grid.toRows)
private def box5498_12_gram62_run0 : Option (Grid 12) := box5498_12_gram62_run0Rows.map Grid.ofRows
private theorem box5498_12_gram62_run0_eq : (box5498_12_gram61_left.bind (run row5498Orientation.signs 8 0x2130b2833261613021306032326161302130603232612130)) = box5498_12_gram62_run0 := by decide +kernel

private def box5498_12_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram62_run0.bind (run row5498Orientation.signs 4 0x2130b28332616130))).map Grid.toRows)
private def box5498_12_gram62_run8 : Option (Grid 12) := box5498_12_gram62_run8Rows.map Grid.ofRows
private theorem box5498_12_gram62_run8_eq : (box5498_12_gram62_run0.bind (run row5498Orientation.signs 4 0x2130b28332616130)) = box5498_12_gram62_run8 := by decide +kernel

private theorem box5498_12_gram62_run : box5498_12_gram61_left.bind (run row5498Orientation.signs 12 0x2130b2833261613021306032326161302130603232612130) = box5498_12_gram62_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x2130b2833261613021306032326161302130603232612130 box5498_12_gram62_run0_eq (box5498_12_gram62_run8_eq)

private def box5498_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram62_run8 0 0 2 8 (-185840251373118) false).map Grid.toRows)
private def box5498_12_gram62_left : Option (Grid 12) := box5498_12_gram62_leftRows.map Grid.ofRows
private theorem box5498_12_gram62_left_eq : splitChild? row5498Orientation.signs box5498_12_gram62_run8 0 0 2 8 (-185840251373118) false = box5498_12_gram62_left := by decide +kernel

private def box5498_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram62_run8 0 0 2 8 (-185840251373118) true).map Grid.toRows)
private def box5498_12_gram62_right : Option (Grid 12) := box5498_12_gram62_rightRows.map Grid.ofRows
private theorem box5498_12_gram62_right_eq : splitChild? row5498Orientation.signs box5498_12_gram62_run8 0 0 2 8 (-185840251373118) true = box5498_12_gram62_right := by decide +kernel

private def box5498_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram62_left.bind (run row5498Orientation.signs 8 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b842b8b2838163b582658286528632))).map Grid.toRows)
private def box5498_12_gram63_run0 : Option (Grid 12) := box5498_12_gram63_run0Rows.map Grid.ofRows
private theorem box5498_12_gram63_run0_eq : (box5498_12_gram62_left.bind (run row5498Orientation.signs 8 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b842b8b2838163b582658286528632)) = box5498_12_gram63_run0 := by decide +kernel

private def box5498_12_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram63_run0.bind (run row5498Orientation.signs 8 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b06250625142))).map Grid.toRows)
private def box5498_12_gram63_run8 : Option (Grid 12) := box5498_12_gram63_run8Rows.map Grid.ofRows
private theorem box5498_12_gram63_run8_eq : (box5498_12_gram63_run0.bind (run row5498Orientation.signs 8 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b06250625142)) = box5498_12_gram63_run8 := by decide +kernel

private def box5498_12_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram63_run8.bind (run row5498Orientation.signs 8 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320512042b8b495b385b583506343525387))).map Grid.toRows)
private def box5498_12_gram63_run16 : Option (Grid 12) := box5498_12_gram63_run16Rows.map Grid.ofRows
private theorem box5498_12_gram63_run16_eq : (box5498_12_gram63_run8.bind (run row5498Orientation.signs 8 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320512042b8b495b385b583506343525387)) = box5498_12_gram63_run16 := by decide +kernel

private def box5498_12_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram63_run16.bind (run row5498Orientation.signs 8 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320))).map Grid.toRows)
private def box5498_12_gram63_run24 : Option (Grid 12) := box5498_12_gram63_run24Rows.map Grid.ofRows
private theorem box5498_12_gram63_run24_eq : (box5498_12_gram63_run16.bind (run row5498Orientation.signs 8 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320)) = box5498_12_gram63_run24 := by decide +kernel

private def box5498_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram63_run24.bind (run row5498Orientation.signs 8 0x312021b6b184b453b582435243515320512043105387b385b583))).map Grid.toRows)
private def box5498_12_gram63_run32 : Option (Grid 12) := box5498_12_gram63_run32Rows.map Grid.ofRows
private theorem box5498_12_gram63_run32_eq : (box5498_12_gram63_run24.bind (run row5498Orientation.signs 8 0x312021b6b184b453b582435243515320512043105387b385b583)) = box5498_12_gram63_run32 := by decide +kernel

private def box5498_12_gram63_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram63_run32.bind (run row5498Orientation.signs 5 0x312021b6b184b453b582))).map Grid.toRows)
private def box5498_12_gram63_run40 : Option (Grid 12) := box5498_12_gram63_run40Rows.map Grid.ofRows
private theorem box5498_12_gram63_run40_eq : (box5498_12_gram63_run32.bind (run row5498Orientation.signs 5 0x312021b6b184b453b582)) = box5498_12_gram63_run40 := by decide +kernel

private theorem box5498_12_gram63_run : box5498_12_gram62_left.bind (run row5498Orientation.signs 45 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b842b8b2838163b582658286528632) = box5498_12_gram63_run40 :=
  run_from_eq row5498Orientation.signs 8 37 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b842b8b2838163b582658286528632 box5498_12_gram63_run0_eq (run_from_eq row5498Orientation.signs 8 29 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b06250625142 box5498_12_gram63_run8_eq (run_from_eq row5498Orientation.signs 8 21 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320512042b8b495b385b583506343525387 box5498_12_gram63_run16_eq (run_from_eq row5498Orientation.signs 8 13 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320 box5498_12_gram63_run24_eq (run_from_eq row5498Orientation.signs 8 5 0x312021b6b184b453b582435243515320512043105387b385b583 box5498_12_gram63_run32_eq (box5498_12_gram63_run40_eq)))))

def box5498_12_gram63 : Tree 12 := .close 45 0x312021b6b184b453b582435243515320512043105387b385b5835063b253425351424251403175b05320512042b8b495b385b583506343525387b38575b05387b5825362b0625062514275b842b8b2838163b582658286528632
private theorem box5498_12_gram63_checked : box5498_12_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box5498_12_gram63_run (by decide +kernel)

private theorem box5498_12_gram64_run : box5498_12_gram62_right.bind (run row5498Orientation.signs 0 0x0) = box5498_12_gram62_right :=
  run_from_zero row5498Orientation.signs 0 box5498_12_gram62_right

private def box5498_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram62_right 0 0 3 8 (137270758569730) false).map Grid.toRows)
private def box5498_12_gram64_left : Option (Grid 12) := box5498_12_gram64_leftRows.map Grid.ofRows
private theorem box5498_12_gram64_left_eq : splitChild? row5498Orientation.signs box5498_12_gram62_right 0 0 3 8 (137270758569730) false = box5498_12_gram64_left := by decide +kernel

private def box5498_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram62_right 0 0 3 8 (137270758569730) true).map Grid.toRows)
private def box5498_12_gram64_right : Option (Grid 12) := box5498_12_gram64_rightRows.map Grid.ofRows
private theorem box5498_12_gram64_right_eq : splitChild? row5498Orientation.signs box5498_12_gram62_right 0 0 3 8 (137270758569730) true = box5498_12_gram64_right := by decide +kernel

private theorem box5498_12_gram65_run : box5498_12_gram64_left.bind (run row5498Orientation.signs 0 0x0) = box5498_12_gram64_left :=
  run_from_zero row5498Orientation.signs 0 box5498_12_gram64_left

private def box5498_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram64_left 0 0 2 3 (70534743491905) false).map Grid.toRows)
private def box5498_12_gram65_left : Option (Grid 12) := box5498_12_gram65_leftRows.map Grid.ofRows
private theorem box5498_12_gram65_left_eq : splitChild? row5498Orientation.signs box5498_12_gram64_left 0 0 2 3 (70534743491905) false = box5498_12_gram65_left := by decide +kernel

private def box5498_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram64_left 0 0 2 3 (70534743491905) true).map Grid.toRows)
private def box5498_12_gram65_right : Option (Grid 12) := box5498_12_gram65_rightRows.map Grid.ofRows
private theorem box5498_12_gram65_right_eq : splitChild? row5498Orientation.signs box5498_12_gram64_left 0 0 2 3 (70534743491905) true = box5498_12_gram65_right := by decide +kernel

private def box5498_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram65_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_12_gram66_run0 : Option (Grid 12) := box5498_12_gram66_run0Rows.map Grid.ofRows
private theorem box5498_12_gram66_run0_eq : (box5498_12_gram65_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_12_gram66_run0 := by decide +kernel

private theorem box5498_12_gram66_run : box5498_12_gram65_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_12_gram66_run0 :=
  box5498_12_gram66_run0_eq

def box5498_12_gram66 : Tree 12 := .close 2 0x32102163
private theorem box5498_12_gram66_checked : box5498_12_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box5498_12_gram66_run (by decide +kernel)

private def box5498_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram65_right.bind (run row5498Orientation.signs 8 0x42b77285b284b27475837483b453425375435362435243215387728574834283438175b0b582b0625062813242b8b283658281628632603272312130))).map Grid.toRows)
private def box5498_12_gram67_run0 : Option (Grid 12) := box5498_12_gram67_run0Rows.map Grid.ofRows
private theorem box5498_12_gram67_run0_eq : (box5498_12_gram65_right.bind (run row5498Orientation.signs 8 0x42b77285b284b27475837483b453425375435362435243215387728574834283438175b0b582b0625062813242b8b283658281628632603272312130)) = box5498_12_gram67_run0 := by decide +kernel

private def box5498_12_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram67_run0.bind (run row5498Orientation.signs 8 0x42b77285b284b27475837483b453425375435362435243215387728574834283438175b0b582b06250628132))).map Grid.toRows)
private def box5498_12_gram67_run8 : Option (Grid 12) := box5498_12_gram67_run8Rows.map Grid.ofRows
private theorem box5498_12_gram67_run8_eq : (box5498_12_gram67_run0.bind (run row5498Orientation.signs 8 0x42b77285b284b27475837483b453425375435362435243215387728574834283438175b0b582b06250628132)) = box5498_12_gram67_run8 := by decide +kernel

private def box5498_12_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram67_run8.bind (run row5498Orientation.signs 8 0x42b77285b284b27475837483b4534253754353624352432153877285))).map Grid.toRows)
private def box5498_12_gram67_run16 : Option (Grid 12) := box5498_12_gram67_run16Rows.map Grid.ofRows
private theorem box5498_12_gram67_run16_eq : (box5498_12_gram67_run8.bind (run row5498Orientation.signs 8 0x42b77285b284b27475837483b4534253754353624352432153877285)) = box5498_12_gram67_run16 := by decide +kernel

private def box5498_12_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram67_run16.bind (run row5498Orientation.signs 6 0x42b77285b284b27475837483))).map Grid.toRows)
private def box5498_12_gram67_run24 : Option (Grid 12) := box5498_12_gram67_run24Rows.map Grid.ofRows
private theorem box5498_12_gram67_run24_eq : (box5498_12_gram67_run16.bind (run row5498Orientation.signs 6 0x42b77285b284b27475837483)) = box5498_12_gram67_run24 := by decide +kernel

private theorem box5498_12_gram67_run : box5498_12_gram65_right.bind (run row5498Orientation.signs 30 0x42b77285b284b27475837483b453425375435362435243215387728574834283438175b0b582b0625062813242b8b283658281628632603272312130) = box5498_12_gram67_run24 :=
  run_from_eq row5498Orientation.signs 8 22 0x42b77285b284b27475837483b453425375435362435243215387728574834283438175b0b582b0625062813242b8b283658281628632603272312130 box5498_12_gram67_run0_eq (run_from_eq row5498Orientation.signs 8 14 0x42b77285b284b27475837483b453425375435362435243215387728574834283438175b0b582b06250628132 box5498_12_gram67_run8_eq (run_from_eq row5498Orientation.signs 8 6 0x42b77285b284b27475837483b4534253754353624352432153877285 box5498_12_gram67_run16_eq (box5498_12_gram67_run24_eq)))

def box5498_12_gram67 : Tree 12 := .close 30 0x42b77285b284b27475837483b453425375435362435243215387728574834283438175b0b582b0625062813242b8b283658281628632603272312130
private theorem box5498_12_gram67_checked : box5498_12_gram67.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram67_run (by decide +kernel)

def box5498_12_gram65 : Tree 12 := .split 0 0x0 2 3 (70534743491905) box5498_12_gram66 box5498_12_gram67
private theorem box5498_12_gram65_checked : box5498_12_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box5498_12_gram65_run box5498_12_gram65_left_eq box5498_12_gram65_right_eq box5498_12_gram66_checked box5498_12_gram67_checked

private def box5498_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram64_right.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132438153877285723175b0b5838173b582b0625062b3875387b283718365828632))).map Grid.toRows)
private def box5498_12_gram68_run0 : Option (Grid 12) := box5498_12_gram68_run0Rows.map Grid.ofRows
private theorem box5498_12_gram68_run0_eq : (box5498_12_gram64_right.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132438153877285723175b0b5838173b582b0625062b3875387b283718365828632)) = box5498_12_gram68_run0 := by decide +kernel

private def box5498_12_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram68_run0.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132438153877285723175b0b5838173b582))).map Grid.toRows)
private def box5498_12_gram68_run8 : Option (Grid 12) := box5498_12_gram68_run8Rows.map Grid.ofRows
private theorem box5498_12_gram68_run8_eq : (box5498_12_gram68_run0.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132438153877285723175b0b5838173b582)) = box5498_12_gram68_run8 := by decide +kernel

private def box5498_12_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram68_run8.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132))).map Grid.toRows)
private def box5498_12_gram68_run16 : Option (Grid 12) := box5498_12_gram68_run16Rows.map Grid.ofRows
private theorem box5498_12_gram68_run16_eq : (box5498_12_gram68_run8.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b285b5837132)) = box5498_12_gram68_run16 := by decide +kernel

private theorem box5498_12_gram68_run : box5498_12_gram64_right.bind (run row5498Orientation.signs 24 0x74317421432142b8b495b285b5837132438153877285723175b0b5838173b582b0625062b3875387b283718365828632) = box5498_12_gram68_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x74317421432142b8b495b285b5837132438153877285723175b0b5838173b582b0625062b3875387b283718365828632 box5498_12_gram68_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x74317421432142b8b495b285b5837132438153877285723175b0b5838173b582 box5498_12_gram68_run8_eq (box5498_12_gram68_run16_eq))

def box5498_12_gram68 : Tree 12 := .close 24 0x74317421432142b8b495b285b5837132438153877285723175b0b5838173b582b0625062b3875387b283718365828632
private theorem box5498_12_gram68_checked : box5498_12_gram68.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram68_run (by decide +kernel)

def box5498_12_gram64 : Tree 12 := .split 0 0x0 3 8 (137270758569730) box5498_12_gram65 box5498_12_gram68
private theorem box5498_12_gram64_checked : box5498_12_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box5498_12_gram64_run box5498_12_gram64_left_eq box5498_12_gram64_right_eq box5498_12_gram65_checked box5498_12_gram68_checked

def box5498_12_gram62 : Tree 12 := .split 12 0x2130b2833261613021306032326161302130603232612130 2 8 (-185840251373118) box5498_12_gram63 box5498_12_gram64
private theorem box5498_12_gram62_checked : box5498_12_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box5498_12_gram62_run box5498_12_gram62_left_eq box5498_12_gram62_right_eq box5498_12_gram63_checked box5498_12_gram64_checked

private def box5498_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram61_right.bind (run row5498Orientation.signs 8 0x3210b362b162b06250626132603221303210213032106582863221303210b2832130))).map Grid.toRows)
private def box5498_12_gram69_run0 : Option (Grid 12) := box5498_12_gram69_run0Rows.map Grid.ofRows
private theorem box5498_12_gram69_run0_eq : (box5498_12_gram61_right.bind (run row5498Orientation.signs 8 0x3210b362b162b06250626132603221303210213032106582863221303210b2832130)) = box5498_12_gram69_run0 := by decide +kernel

private def box5498_12_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram69_run0.bind (run row5498Orientation.signs 8 0x3210b362b162b06250626132603221303210))).map Grid.toRows)
private def box5498_12_gram69_run8 : Option (Grid 12) := box5498_12_gram69_run8Rows.map Grid.ofRows
private theorem box5498_12_gram69_run8_eq : (box5498_12_gram69_run0.bind (run row5498Orientation.signs 8 0x3210b362b162b06250626132603221303210)) = box5498_12_gram69_run8 := by decide +kernel

private def box5498_12_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram69_run8.bind (run row5498Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5498_12_gram69_run16 : Option (Grid 12) := box5498_12_gram69_run16Rows.map Grid.ofRows
private theorem box5498_12_gram69_run16_eq : (box5498_12_gram69_run8.bind (run row5498Orientation.signs 1 0x3210)) = box5498_12_gram69_run16 := by decide +kernel

private theorem box5498_12_gram69_run : box5498_12_gram61_right.bind (run row5498Orientation.signs 17 0x3210b362b162b06250626132603221303210213032106582863221303210b2832130) = box5498_12_gram69_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x3210b362b162b06250626132603221303210213032106582863221303210b2832130 box5498_12_gram69_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x3210b362b162b06250626132603221303210 box5498_12_gram69_run8_eq (box5498_12_gram69_run16_eq))

private def box5498_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram69_run16 0 0 2 8 (-185840251373118) false).map Grid.toRows)
private def box5498_12_gram69_left : Option (Grid 12) := box5498_12_gram69_leftRows.map Grid.ofRows
private theorem box5498_12_gram69_left_eq : splitChild? row5498Orientation.signs box5498_12_gram69_run16 0 0 2 8 (-185840251373118) false = box5498_12_gram69_left := by decide +kernel

private def box5498_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram69_run16 0 0 2 8 (-185840251373118) true).map Grid.toRows)
private def box5498_12_gram69_right : Option (Grid 12) := box5498_12_gram69_rightRows.map Grid.ofRows
private theorem box5498_12_gram69_right_eq : splitChild? row5498Orientation.signs box5498_12_gram69_run16 0 0 2 8 (-185840251373118) true = box5498_12_gram69_right := by decide +kernel

private def box5498_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram69_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b05387b3625362b062438175b0b283b0838163b5826582806286528632))).map Grid.toRows)
private def box5498_12_gram70_run0 : Option (Grid 12) := box5498_12_gram70_run0Rows.map Grid.ofRows
private theorem box5498_12_gram70_run0_eq : (box5498_12_gram69_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b05387b3625362b062438175b0b283b0838163b5826582806286528632)) = box5498_12_gram70_run0 := by decide +kernel

private def box5498_12_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram70_run0.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b05387b3625362b062438175b0))).map Grid.toRows)
private def box5498_12_gram70_run8 : Option (Grid 12) := box5498_12_gram70_run8Rows.map Grid.ofRows
private theorem box5498_12_gram70_run8_eq : (box5498_12_gram70_run0.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b05387b3625362b062438175b0)) = box5498_12_gram70_run8 := by decide +kernel

private def box5498_12_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram70_run8.bind (run row5498Orientation.signs 6 0x324142b8438774b5b583b453))).map Grid.toRows)
private def box5498_12_gram70_run16 : Option (Grid 12) := box5498_12_gram70_run16Rows.map Grid.ofRows
private theorem box5498_12_gram70_run16_eq : (box5498_12_gram70_run8.bind (run row5498Orientation.signs 6 0x324142b8438774b5b583b453)) = box5498_12_gram70_run16 := by decide +kernel

private theorem box5498_12_gram70_run : box5498_12_gram69_left.bind (run row5498Orientation.signs 22 0x324142b8438774b5b583b453b53275b05387b3625362b062438175b0b283b0838163b5826582806286528632) = box5498_12_gram70_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0x324142b8438774b5b583b453b53275b05387b3625362b062438175b0b283b0838163b5826582806286528632 box5498_12_gram70_run0_eq (run_from_eq row5498Orientation.signs 8 6 0x324142b8438774b5b583b453b53275b05387b3625362b062438175b0 box5498_12_gram70_run8_eq (box5498_12_gram70_run16_eq))

def box5498_12_gram70 : Tree 12 := .close 22 0x324142b8438774b5b583b453b53275b05387b3625362b062438175b0b283b0838163b5826582806286528632
private theorem box5498_12_gram70_checked : box5498_12_gram70.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box5498_12_gram70_run (by decide +kernel)

private def box5498_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram69_right.bind (run row5498Orientation.signs 8 0x75b053625062514242b8b582658281628632))).map Grid.toRows)
private def box5498_12_gram71_run0 : Option (Grid 12) := box5498_12_gram71_run0Rows.map Grid.ofRows
private theorem box5498_12_gram71_run0_eq : (box5498_12_gram69_right.bind (run row5498Orientation.signs 8 0x75b053625062514242b8b582658281628632)) = box5498_12_gram71_run0 := by decide +kernel

private def box5498_12_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram71_run0.bind (run row5498Orientation.signs 1 0x75b0))).map Grid.toRows)
private def box5498_12_gram71_run8 : Option (Grid 12) := box5498_12_gram71_run8Rows.map Grid.ofRows
private theorem box5498_12_gram71_run8_eq : (box5498_12_gram71_run0.bind (run row5498Orientation.signs 1 0x75b0)) = box5498_12_gram71_run8 := by decide +kernel

private theorem box5498_12_gram71_run : box5498_12_gram69_right.bind (run row5498Orientation.signs 9 0x75b053625062514242b8b582658281628632) = box5498_12_gram71_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x75b053625062514242b8b582658281628632 box5498_12_gram71_run0_eq (box5498_12_gram71_run8_eq)

private def box5498_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram71_run8 0 0 3 8 (137270758569730) false).map Grid.toRows)
private def box5498_12_gram71_left : Option (Grid 12) := box5498_12_gram71_leftRows.map Grid.ofRows
private theorem box5498_12_gram71_left_eq : splitChild? row5498Orientation.signs box5498_12_gram71_run8 0 0 3 8 (137270758569730) false = box5498_12_gram71_left := by decide +kernel

private def box5498_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram71_run8 0 0 3 8 (137270758569730) true).map Grid.toRows)
private def box5498_12_gram71_right : Option (Grid 12) := box5498_12_gram71_rightRows.map Grid.ofRows
private theorem box5498_12_gram71_right_eq : splitChild? row5498Orientation.signs box5498_12_gram71_run8 0 0 3 8 (137270758569730) true = box5498_12_gram71_right := by decide +kernel

private def box5498_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram71_left.bind (run row5498Orientation.signs 8 0x62b1b261b184b2747483b4534253435153205120538772855063506251426532425175b05320512042b8b495b5835063653272615387))).map Grid.toRows)
private def box5498_12_gram72_run0 : Option (Grid 12) := box5498_12_gram72_run0Rows.map Grid.ofRows
private theorem box5498_12_gram72_run0_eq : (box5498_12_gram71_left.bind (run row5498Orientation.signs 8 0x62b1b261b184b2747483b4534253435153205120538772855063506251426532425175b05320512042b8b495b5835063653272615387)) = box5498_12_gram72_run0 := by decide +kernel

private def box5498_12_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram72_run0.bind (run row5498Orientation.signs 8 0x62b1b261b184b2747483b4534253435153205120538772855063506251426532425175b05320))).map Grid.toRows)
private def box5498_12_gram72_run8 : Option (Grid 12) := box5498_12_gram72_run8Rows.map Grid.ofRows
private theorem box5498_12_gram72_run8_eq : (box5498_12_gram72_run0.bind (run row5498Orientation.signs 8 0x62b1b261b184b2747483b4534253435153205120538772855063506251426532425175b05320)) = box5498_12_gram72_run8 := by decide +kernel

private def box5498_12_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram72_run8.bind (run row5498Orientation.signs 8 0x62b1b261b184b2747483b45342534351532051205387))).map Grid.toRows)
private def box5498_12_gram72_run16 : Option (Grid 12) := box5498_12_gram72_run16Rows.map Grid.ofRows
private theorem box5498_12_gram72_run16_eq : (box5498_12_gram72_run8.bind (run row5498Orientation.signs 8 0x62b1b261b184b2747483b45342534351532051205387)) = box5498_12_gram72_run16 := by decide +kernel

private def box5498_12_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram72_run16.bind (run row5498Orientation.signs 3 0x62b1b261b184))).map Grid.toRows)
private def box5498_12_gram72_run24 : Option (Grid 12) := box5498_12_gram72_run24Rows.map Grid.ofRows
private theorem box5498_12_gram72_run24_eq : (box5498_12_gram72_run16.bind (run row5498Orientation.signs 3 0x62b1b261b184)) = box5498_12_gram72_run24 := by decide +kernel

private theorem box5498_12_gram72_run : box5498_12_gram71_left.bind (run row5498Orientation.signs 27 0x62b1b261b184b2747483b4534253435153205120538772855063506251426532425175b05320512042b8b495b5835063653272615387) = box5498_12_gram72_run24 :=
  run_from_eq row5498Orientation.signs 8 19 0x62b1b261b184b2747483b4534253435153205120538772855063506251426532425175b05320512042b8b495b5835063653272615387 box5498_12_gram72_run0_eq (run_from_eq row5498Orientation.signs 8 11 0x62b1b261b184b2747483b4534253435153205120538772855063506251426532425175b05320 box5498_12_gram72_run8_eq (run_from_eq row5498Orientation.signs 8 3 0x62b1b261b184b2747483b45342534351532051205387 box5498_12_gram72_run16_eq (box5498_12_gram72_run24_eq)))

def box5498_12_gram72 : Tree 12 := .close 27 0x62b1b261b184b2747483b4534253435153205120538772855063506251426532425175b05320512042b8b495b5835063653272615387
private theorem box5498_12_gram72_checked : box5498_12_gram72.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box5498_12_gram72_run (by decide +kernel)

private def box5498_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram71_right.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b3b5834283b453b582b362438153b8538781b3b2837183))).map Grid.toRows)
private def box5498_12_gram73_run0 : Option (Grid 12) := box5498_12_gram73_run0Rows.map Grid.ofRows
private theorem box5498_12_gram73_run0_eq : (box5498_12_gram71_right.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b3b5834283b453b582b362438153b8538781b3b2837183)) = box5498_12_gram73_run0 := by decide +kernel

private def box5498_12_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram73_run0.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b3b5834283b453))).map Grid.toRows)
private def box5498_12_gram73_run8 : Option (Grid 12) := box5498_12_gram73_run8Rows.map Grid.ofRows
private theorem box5498_12_gram73_run8_eq : (box5498_12_gram73_run0.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b3b5834283b453)) = box5498_12_gram73_run8 := by decide +kernel

private def box5498_12_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram73_run8.bind (run row5498Orientation.signs 3 0x543242717431))).map Grid.toRows)
private def box5498_12_gram73_run16 : Option (Grid 12) := box5498_12_gram73_run16Rows.map Grid.ofRows
private theorem box5498_12_gram73_run16_eq : (box5498_12_gram73_run8.bind (run row5498Orientation.signs 3 0x543242717431)) = box5498_12_gram73_run16 := by decide +kernel

private theorem box5498_12_gram73_run : box5498_12_gram71_right.bind (run row5498Orientation.signs 19 0x543242717431432142b85387728575b3b5834283b453b582b362438153b8538781b3b2837183) = box5498_12_gram73_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x543242717431432142b85387728575b3b5834283b453b582b362438153b8538781b3b2837183 box5498_12_gram73_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x543242717431432142b85387728575b3b5834283b453 box5498_12_gram73_run8_eq (box5498_12_gram73_run16_eq))

def box5498_12_gram73 : Tree 12 := .close 19 0x543242717431432142b85387728575b3b5834283b453b582b362438153b8538781b3b2837183
private theorem box5498_12_gram73_checked : box5498_12_gram73.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram73_run (by decide +kernel)

def box5498_12_gram71 : Tree 12 := .split 9 0x75b053625062514242b8b582658281628632 3 8 (137270758569730) box5498_12_gram72 box5498_12_gram73
private theorem box5498_12_gram71_checked : box5498_12_gram71.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram69_right = true :=
  Tree.checkToFrom_split_eq box5498_12_gram71_run box5498_12_gram71_left_eq box5498_12_gram71_right_eq box5498_12_gram72_checked box5498_12_gram73_checked

def box5498_12_gram69 : Tree 12 := .split 17 0x3210b362b162b06250626132603221303210213032106582863221303210b2832130 2 8 (-185840251373118) box5498_12_gram70 box5498_12_gram71
private theorem box5498_12_gram69_checked : box5498_12_gram69.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box5498_12_gram69_run box5498_12_gram69_left_eq box5498_12_gram69_right_eq box5498_12_gram70_checked box5498_12_gram71_checked

def box5498_12_gram61 : Tree 12 := .split 0 0x0 2 3 (85844007689691) box5498_12_gram62 box5498_12_gram69
private theorem box5498_12_gram61_checked : box5498_12_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box5498_12_gram61_run box5498_12_gram61_left_eq box5498_12_gram61_right_eq box5498_12_gram62_checked box5498_12_gram69_checked

private def box5498_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram60_right.bind (run row5498Orientation.signs 8 0x40b770b47043b0624031b4807480b470431040b74387b49580b3b283b562b062806274813261863182314031b3874387b28371838163))).map Grid.toRows)
private def box5498_12_gram74_run0 : Option (Grid 12) := box5498_12_gram74_run0Rows.map Grid.ofRows
private theorem box5498_12_gram74_run0_eq : (box5498_12_gram60_right.bind (run row5498Orientation.signs 8 0x40b770b47043b0624031b4807480b470431040b74387b49580b3b283b562b062806274813261863182314031b3874387b28371838163)) = box5498_12_gram74_run0 := by decide +kernel

private def box5498_12_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram74_run0.bind (run row5498Orientation.signs 8 0x40b770b47043b0624031b4807480b470431040b74387b49580b3b283b562b062806274813261))).map Grid.toRows)
private def box5498_12_gram74_run8 : Option (Grid 12) := box5498_12_gram74_run8Rows.map Grid.ofRows
private theorem box5498_12_gram74_run8_eq : (box5498_12_gram74_run0.bind (run row5498Orientation.signs 8 0x40b770b47043b0624031b4807480b470431040b74387b49580b3b283b562b062806274813261)) = box5498_12_gram74_run8 := by decide +kernel

private def box5498_12_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram74_run8.bind (run row5498Orientation.signs 8 0x40b770b47043b0624031b4807480b470431040b74387))).map Grid.toRows)
private def box5498_12_gram74_run16 : Option (Grid 12) := box5498_12_gram74_run16Rows.map Grid.ofRows
private theorem box5498_12_gram74_run16_eq : (box5498_12_gram74_run8.bind (run row5498Orientation.signs 8 0x40b770b47043b0624031b4807480b470431040b74387)) = box5498_12_gram74_run16 := by decide +kernel

private def box5498_12_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram74_run16.bind (run row5498Orientation.signs 3 0x40b770b47043))).map Grid.toRows)
private def box5498_12_gram74_run24 : Option (Grid 12) := box5498_12_gram74_run24Rows.map Grid.ofRows
private theorem box5498_12_gram74_run24_eq : (box5498_12_gram74_run16.bind (run row5498Orientation.signs 3 0x40b770b47043)) = box5498_12_gram74_run24 := by decide +kernel

private theorem box5498_12_gram74_run : box5498_12_gram60_right.bind (run row5498Orientation.signs 27 0x40b770b47043b0624031b4807480b470431040b74387b49580b3b283b562b062806274813261863182314031b3874387b28371838163) = box5498_12_gram74_run24 :=
  run_from_eq row5498Orientation.signs 8 19 0x40b770b47043b0624031b4807480b470431040b74387b49580b3b283b562b062806274813261863182314031b3874387b28371838163 box5498_12_gram74_run0_eq (run_from_eq row5498Orientation.signs 8 11 0x40b770b47043b0624031b4807480b470431040b74387b49580b3b283b562b062806274813261 box5498_12_gram74_run8_eq (run_from_eq row5498Orientation.signs 8 3 0x40b770b47043b0624031b4807480b470431040b74387 box5498_12_gram74_run16_eq (box5498_12_gram74_run24_eq)))

def box5498_12_gram74 : Tree 12 := .close 27 0x40b770b47043b0624031b4807480b470431040b74387b49580b3b283b562b062806274813261863182314031b3874387b28371838163
private theorem box5498_12_gram74_checked : box5498_12_gram74.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram74_run (by decide +kernel)

def box5498_12_gram60 : Tree 12 := .split 1 0x8652 3 8 (159407277986785) box5498_12_gram61 box5498_12_gram74
private theorem box5498_12_gram60_checked : box5498_12_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box5498_12_gram60_run box5498_12_gram60_left_eq box5498_12_gram60_right_eq box5498_12_gram61_checked box5498_12_gram74_checked

private theorem box5498_12_gram75_run : box5498_12_gram59_right.bind (run row5498Orientation.signs 0 0x0) = box5498_12_gram59_right :=
  run_from_zero row5498Orientation.signs 0 box5498_12_gram59_right

private def box5498_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram59_right 0 0 3 8 (159407277986785) false).map Grid.toRows)
private def box5498_12_gram75_left : Option (Grid 12) := box5498_12_gram75_leftRows.map Grid.ofRows
private theorem box5498_12_gram75_left_eq : splitChild? row5498Orientation.signs box5498_12_gram59_right 0 0 3 8 (159407277986785) false = box5498_12_gram75_left := by decide +kernel

private def box5498_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram59_right 0 0 3 8 (159407277986785) true).map Grid.toRows)
private def box5498_12_gram75_right : Option (Grid 12) := box5498_12_gram75_rightRows.map Grid.ofRows
private theorem box5498_12_gram75_right_eq : splitChild? row5498Orientation.signs box5498_12_gram59_right 0 0 3 8 (159407277986785) true = box5498_12_gram75_right := by decide +kernel

private def box5498_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram75_left.bind (run row5498Orientation.signs 2 0x53877183))).map Grid.toRows)
private def box5498_12_gram76_run0 : Option (Grid 12) := box5498_12_gram76_run0Rows.map Grid.ofRows
private theorem box5498_12_gram76_run0_eq : (box5498_12_gram75_left.bind (run row5498Orientation.signs 2 0x53877183)) = box5498_12_gram76_run0 := by decide +kernel

private theorem box5498_12_gram76_run : box5498_12_gram75_left.bind (run row5498Orientation.signs 2 0x53877183) = box5498_12_gram76_run0 :=
  box5498_12_gram76_run0_eq

private def box5498_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram76_run0 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5498_12_gram76_left : Option (Grid 12) := box5498_12_gram76_leftRows.map Grid.ofRows
private theorem box5498_12_gram76_left_eq : splitChild? row5498Orientation.signs box5498_12_gram76_run0 0 0 2 3 (85844007689691) false = box5498_12_gram76_left := by decide +kernel

private def box5498_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram76_run0 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5498_12_gram76_right : Option (Grid 12) := box5498_12_gram76_rightRows.map Grid.ofRows
private theorem box5498_12_gram76_right_eq : splitChild? row5498Orientation.signs box5498_12_gram76_run0 0 0 2 3 (85844007689691) true = box5498_12_gram76_right := by decide +kernel

private def box5498_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram76_left.bind (run row5498Orientation.signs 8 0x4381816221308632326172316130213060323261613021306032))).map Grid.toRows)
private def box5498_12_gram77_run0 : Option (Grid 12) := box5498_12_gram77_run0Rows.map Grid.ofRows
private theorem box5498_12_gram77_run0_eq : (box5498_12_gram76_left.bind (run row5498Orientation.signs 8 0x4381816221308632326172316130213060323261613021306032)) = box5498_12_gram77_run0 := by decide +kernel

private def box5498_12_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram77_run0.bind (run row5498Orientation.signs 5 0x43818162213086323261))).map Grid.toRows)
private def box5498_12_gram77_run8 : Option (Grid 12) := box5498_12_gram77_run8Rows.map Grid.ofRows
private theorem box5498_12_gram77_run8_eq : (box5498_12_gram77_run0.bind (run row5498Orientation.signs 5 0x43818162213086323261)) = box5498_12_gram77_run8 := by decide +kernel

private theorem box5498_12_gram77_run : box5498_12_gram76_left.bind (run row5498Orientation.signs 13 0x4381816221308632326172316130213060323261613021306032) = box5498_12_gram77_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x4381816221308632326172316130213060323261613021306032 box5498_12_gram77_run0_eq (box5498_12_gram77_run8_eq)

private def box5498_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram77_run8 0 0 2 8 (-140339654262072) false).map Grid.toRows)
private def box5498_12_gram77_left : Option (Grid 12) := box5498_12_gram77_leftRows.map Grid.ofRows
private theorem box5498_12_gram77_left_eq : splitChild? row5498Orientation.signs box5498_12_gram77_run8 0 0 2 8 (-140339654262072) false = box5498_12_gram77_left := by decide +kernel

private def box5498_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram77_run8 0 0 2 8 (-140339654262072) true).map Grid.toRows)
private def box5498_12_gram77_right : Option (Grid 12) := box5498_12_gram77_rightRows.map Grid.ofRows
private theorem box5498_12_gram77_right_eq : splitChild? row5498Orientation.signs box5498_12_gram77_run8 0 0 2 8 (-140339654262072) true = box5498_12_gram77_right := by decide +kernel

private def box5498_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram77_left.bind (run row5498Orientation.signs 8 0xb763b372b271726176217285b1737543713253877285754074834031432153625062438142b8b2864285658281628632))).map Grid.toRows)
private def box5498_12_gram78_run0 : Option (Grid 12) := box5498_12_gram78_run0Rows.map Grid.ofRows
private theorem box5498_12_gram78_run0_eq : (box5498_12_gram77_left.bind (run row5498Orientation.signs 8 0xb763b372b271726176217285b1737543713253877285754074834031432153625062438142b8b2864285658281628632)) = box5498_12_gram78_run0 := by decide +kernel

private def box5498_12_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram78_run0.bind (run row5498Orientation.signs 8 0xb763b372b271726176217285b173754371325387728575407483403143215362))).map Grid.toRows)
private def box5498_12_gram78_run8 : Option (Grid 12) := box5498_12_gram78_run8Rows.map Grid.ofRows
private theorem box5498_12_gram78_run8_eq : (box5498_12_gram78_run0.bind (run row5498Orientation.signs 8 0xb763b372b271726176217285b173754371325387728575407483403143215362)) = box5498_12_gram78_run8 := by decide +kernel

private def box5498_12_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram78_run8.bind (run row5498Orientation.signs 8 0xb763b372b271726176217285b1737543))).map Grid.toRows)
private def box5498_12_gram78_run16 : Option (Grid 12) := box5498_12_gram78_run16Rows.map Grid.ofRows
private theorem box5498_12_gram78_run16_eq : (box5498_12_gram78_run8.bind (run row5498Orientation.signs 8 0xb763b372b271726176217285b1737543)) = box5498_12_gram78_run16 := by decide +kernel

private theorem box5498_12_gram78_run : box5498_12_gram77_left.bind (run row5498Orientation.signs 24 0xb763b372b271726176217285b1737543713253877285754074834031432153625062438142b8b2864285658281628632) = box5498_12_gram78_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0xb763b372b271726176217285b1737543713253877285754074834031432153625062438142b8b2864285658281628632 box5498_12_gram78_run0_eq (run_from_eq row5498Orientation.signs 8 8 0xb763b372b271726176217285b173754371325387728575407483403143215362 box5498_12_gram78_run8_eq (box5498_12_gram78_run16_eq))

def box5498_12_gram78 : Tree 12 := .close 24 0xb763b372b271726176217285b1737543713253877285754074834031432153625062438142b8b2864285658281628632
private theorem box5498_12_gram78_checked : box5498_12_gram78.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box5498_12_gram78_run (by decide +kernel)

private def box5498_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram77_right.bind (run row5498Orientation.signs 8 0x745374b2748253824382b47283724372534242717241748042107132748180314031432142b8b28672854285816280628632))).map Grid.toRows)
private def box5498_12_gram79_run0 : Option (Grid 12) := box5498_12_gram79_run0Rows.map Grid.ofRows
private theorem box5498_12_gram79_run0_eq : (box5498_12_gram77_right.bind (run row5498Orientation.signs 8 0x745374b2748253824382b47283724372534242717241748042107132748180314031432142b8b28672854285816280628632)) = box5498_12_gram79_run0 := by decide +kernel

private def box5498_12_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram79_run0.bind (run row5498Orientation.signs 8 0x745374b2748253824382b47283724372534242717241748042107132748180314031))).map Grid.toRows)
private def box5498_12_gram79_run8 : Option (Grid 12) := box5498_12_gram79_run8Rows.map Grid.ofRows
private theorem box5498_12_gram79_run8_eq : (box5498_12_gram79_run0.bind (run row5498Orientation.signs 8 0x745374b2748253824382b47283724372534242717241748042107132748180314031)) = box5498_12_gram79_run8 := by decide +kernel

private def box5498_12_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram79_run8.bind (run row5498Orientation.signs 8 0x745374b2748253824382b472837243725342))).map Grid.toRows)
private def box5498_12_gram79_run16 : Option (Grid 12) := box5498_12_gram79_run16Rows.map Grid.ofRows
private theorem box5498_12_gram79_run16_eq : (box5498_12_gram79_run8.bind (run row5498Orientation.signs 8 0x745374b2748253824382b472837243725342)) = box5498_12_gram79_run16 := by decide +kernel

private def box5498_12_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram79_run16.bind (run row5498Orientation.signs 1 0x7453))).map Grid.toRows)
private def box5498_12_gram79_run24 : Option (Grid 12) := box5498_12_gram79_run24Rows.map Grid.ofRows
private theorem box5498_12_gram79_run24_eq : (box5498_12_gram79_run16.bind (run row5498Orientation.signs 1 0x7453)) = box5498_12_gram79_run24 := by decide +kernel

private theorem box5498_12_gram79_run : box5498_12_gram77_right.bind (run row5498Orientation.signs 25 0x745374b2748253824382b47283724372534242717241748042107132748180314031432142b8b28672854285816280628632) = box5498_12_gram79_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0x745374b2748253824382b47283724372534242717241748042107132748180314031432142b8b28672854285816280628632 box5498_12_gram79_run0_eq (run_from_eq row5498Orientation.signs 8 9 0x745374b2748253824382b47283724372534242717241748042107132748180314031 box5498_12_gram79_run8_eq (run_from_eq row5498Orientation.signs 8 1 0x745374b2748253824382b472837243725342 box5498_12_gram79_run16_eq (box5498_12_gram79_run24_eq)))

def box5498_12_gram79 : Tree 12 := .close 25 0x745374b2748253824382b47283724372534242717241748042107132748180314031432142b8b28672854285816280628632
private theorem box5498_12_gram79_checked : box5498_12_gram79.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram79_run (by decide +kernel)

def box5498_12_gram77 : Tree 12 := .split 13 0x4381816221308632326172316130213060323261613021306032 2 8 (-140339654262072) box5498_12_gram78 box5498_12_gram79
private theorem box5498_12_gram77_checked : box5498_12_gram77.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram76_left = true :=
  Tree.checkToFrom_split_eq box5498_12_gram77_run box5498_12_gram77_left_eq box5498_12_gram77_right_eq box5498_12_gram78_checked box5498_12_gram79_checked

private def box5498_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram76_right.bind (run row5498Orientation.signs 8 0x403143818162863221303210213032102130))).map Grid.toRows)
private def box5498_12_gram80_run0 : Option (Grid 12) := box5498_12_gram80_run0Rows.map Grid.ofRows
private theorem box5498_12_gram80_run0_eq : (box5498_12_gram76_right.bind (run row5498Orientation.signs 8 0x403143818162863221303210213032102130)) = box5498_12_gram80_run0 := by decide +kernel

private def box5498_12_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram80_run0.bind (run row5498Orientation.signs 1 0x4031))).map Grid.toRows)
private def box5498_12_gram80_run8 : Option (Grid 12) := box5498_12_gram80_run8Rows.map Grid.ofRows
private theorem box5498_12_gram80_run8_eq : (box5498_12_gram80_run0.bind (run row5498Orientation.signs 1 0x4031)) = box5498_12_gram80_run8 := by decide +kernel

private theorem box5498_12_gram80_run : box5498_12_gram76_right.bind (run row5498Orientation.signs 9 0x403143818162863221303210213032102130) = box5498_12_gram80_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x403143818162863221303210213032102130 box5498_12_gram80_run0_eq (box5498_12_gram80_run8_eq)

private def box5498_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram80_run8 0 0 2 8 (-140339654262072) false).map Grid.toRows)
private def box5498_12_gram80_left : Option (Grid 12) := box5498_12_gram80_leftRows.map Grid.ofRows
private theorem box5498_12_gram80_left_eq : splitChild? row5498Orientation.signs box5498_12_gram80_run8 0 0 2 8 (-140339654262072) false = box5498_12_gram80_left := by decide +kernel

private def box5498_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram80_run8 0 0 2 8 (-140339654262072) true).map Grid.toRows)
private def box5498_12_gram80_right : Option (Grid 12) := box5498_12_gram80_rightRows.map Grid.ofRows
private theorem box5498_12_gram80_right_eq : splitChild? row5498Orientation.signs box5498_12_gram80_run8 0 0 2 8 (-140339654262072) true = box5498_12_gram80_right := by decide +kernel

private def box5498_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram80_left.bind (run row5498Orientation.signs 8 0x54324321423042b8538775434321b470748342835362b0624031432142b8b28365824210))).map Grid.toRows)
private def box5498_12_gram81_run0 : Option (Grid 12) := box5498_12_gram81_run0Rows.map Grid.ofRows
private theorem box5498_12_gram81_run0_eq : (box5498_12_gram80_left.bind (run row5498Orientation.signs 8 0x54324321423042b8538775434321b470748342835362b0624031432142b8b28365824210)) = box5498_12_gram81_run0 := by decide +kernel

private def box5498_12_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram81_run0.bind (run row5498Orientation.signs 8 0x54324321423042b8538775434321b47074834283))).map Grid.toRows)
private def box5498_12_gram81_run8 : Option (Grid 12) := box5498_12_gram81_run8Rows.map Grid.ofRows
private theorem box5498_12_gram81_run8_eq : (box5498_12_gram81_run0.bind (run row5498Orientation.signs 8 0x54324321423042b8538775434321b47074834283)) = box5498_12_gram81_run8 := by decide +kernel

private def box5498_12_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram81_run8.bind (run row5498Orientation.signs 2 0x54324321))).map Grid.toRows)
private def box5498_12_gram81_run16 : Option (Grid 12) := box5498_12_gram81_run16Rows.map Grid.ofRows
private theorem box5498_12_gram81_run16_eq : (box5498_12_gram81_run8.bind (run row5498Orientation.signs 2 0x54324321)) = box5498_12_gram81_run16 := by decide +kernel

private theorem box5498_12_gram81_run : box5498_12_gram80_left.bind (run row5498Orientation.signs 18 0x54324321423042b8538775434321b470748342835362b0624031432142b8b28365824210) = box5498_12_gram81_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x54324321423042b8538775434321b470748342835362b0624031432142b8b28365824210 box5498_12_gram81_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x54324321423042b8538775434321b47074834283 box5498_12_gram81_run8_eq (box5498_12_gram81_run16_eq))

def box5498_12_gram81 : Tree 12 := .close 18 0x54324321423042b8538775434321b470748342835362b0624031432142b8b28365824210
private theorem box5498_12_gram81_checked : box5498_12_gram81.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram80_left = true :=
  Tree.checkToFrom_close_eq box5498_12_gram81_run (by decide +kernel)

private def box5498_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram80_right.bind (run row5498Orientation.signs 8 0x7285754372435342742143217480423042b8b4957285b57474837183803140318321432142b8b2868162806286324210))).map Grid.toRows)
private def box5498_12_gram82_run0 : Option (Grid 12) := box5498_12_gram82_run0Rows.map Grid.ofRows
private theorem box5498_12_gram82_run0_eq : (box5498_12_gram80_right.bind (run row5498Orientation.signs 8 0x7285754372435342742143217480423042b8b4957285b57474837183803140318321432142b8b2868162806286324210)) = box5498_12_gram82_run0 := by decide +kernel

private def box5498_12_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram82_run0.bind (run row5498Orientation.signs 8 0x7285754372435342742143217480423042b8b4957285b5747483718380314031))).map Grid.toRows)
private def box5498_12_gram82_run8 : Option (Grid 12) := box5498_12_gram82_run8Rows.map Grid.ofRows
private theorem box5498_12_gram82_run8_eq : (box5498_12_gram82_run0.bind (run row5498Orientation.signs 8 0x7285754372435342742143217480423042b8b4957285b5747483718380314031)) = box5498_12_gram82_run8 := by decide +kernel

private def box5498_12_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram82_run8.bind (run row5498Orientation.signs 8 0x72857543724353427421432174804230))).map Grid.toRows)
private def box5498_12_gram82_run16 : Option (Grid 12) := box5498_12_gram82_run16Rows.map Grid.ofRows
private theorem box5498_12_gram82_run16_eq : (box5498_12_gram82_run8.bind (run row5498Orientation.signs 8 0x72857543724353427421432174804230)) = box5498_12_gram82_run16 := by decide +kernel

private theorem box5498_12_gram82_run : box5498_12_gram80_right.bind (run row5498Orientation.signs 24 0x7285754372435342742143217480423042b8b4957285b57474837183803140318321432142b8b2868162806286324210) = box5498_12_gram82_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x7285754372435342742143217480423042b8b4957285b57474837183803140318321432142b8b2868162806286324210 box5498_12_gram82_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x7285754372435342742143217480423042b8b4957285b5747483718380314031 box5498_12_gram82_run8_eq (box5498_12_gram82_run16_eq))

def box5498_12_gram82 : Tree 12 := .close 24 0x7285754372435342742143217480423042b8b4957285b57474837183803140318321432142b8b2868162806286324210
private theorem box5498_12_gram82_checked : box5498_12_gram82.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram82_run (by decide +kernel)

def box5498_12_gram80 : Tree 12 := .split 9 0x403143818162863221303210213032102130 2 8 (-140339654262072) box5498_12_gram81 box5498_12_gram82
private theorem box5498_12_gram80_checked : box5498_12_gram80.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram76_right = true :=
  Tree.checkToFrom_split_eq box5498_12_gram80_run box5498_12_gram80_left_eq box5498_12_gram80_right_eq box5498_12_gram81_checked box5498_12_gram82_checked

def box5498_12_gram76 : Tree 12 := .split 2 0x53877183 2 3 (85844007689691) box5498_12_gram77 box5498_12_gram80
private theorem box5498_12_gram76_checked : box5498_12_gram76.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box5498_12_gram76_run box5498_12_gram76_left_eq box5498_12_gram76_right_eq box5498_12_gram77_checked box5498_12_gram80_checked

private def box5498_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram75_right.bind (run row5498Orientation.signs 8 0x6032326132412130321042b8438721b6b184b283617332617480b47076b380b36173b062748180314031b3874387b28371838163))).map Grid.toRows)
private def box5498_12_gram83_run0 : Option (Grid 12) := box5498_12_gram83_run0Rows.map Grid.ofRows
private theorem box5498_12_gram83_run0_eq : (box5498_12_gram75_right.bind (run row5498Orientation.signs 8 0x6032326132412130321042b8438721b6b184b283617332617480b47076b380b36173b062748180314031b3874387b28371838163)) = box5498_12_gram83_run0 := by decide +kernel

private def box5498_12_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram83_run0.bind (run row5498Orientation.signs 8 0x6032326132412130321042b8438721b6b184b283617332617480b47076b380b36173b062))).map Grid.toRows)
private def box5498_12_gram83_run8 : Option (Grid 12) := box5498_12_gram83_run8Rows.map Grid.ofRows
private theorem box5498_12_gram83_run8_eq : (box5498_12_gram83_run0.bind (run row5498Orientation.signs 8 0x6032326132412130321042b8438721b6b184b283617332617480b47076b380b36173b062)) = box5498_12_gram83_run8 := by decide +kernel

private def box5498_12_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram83_run8.bind (run row5498Orientation.signs 8 0x6032326132412130321042b8438721b6b184b283))).map Grid.toRows)
private def box5498_12_gram83_run16 : Option (Grid 12) := box5498_12_gram83_run16Rows.map Grid.ofRows
private theorem box5498_12_gram83_run16_eq : (box5498_12_gram83_run8.bind (run row5498Orientation.signs 8 0x6032326132412130321042b8438721b6b184b283)) = box5498_12_gram83_run16 := by decide +kernel

private def box5498_12_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram83_run16.bind (run row5498Orientation.signs 2 0x60323261))).map Grid.toRows)
private def box5498_12_gram83_run24 : Option (Grid 12) := box5498_12_gram83_run24Rows.map Grid.ofRows
private theorem box5498_12_gram83_run24_eq : (box5498_12_gram83_run16.bind (run row5498Orientation.signs 2 0x60323261)) = box5498_12_gram83_run24 := by decide +kernel

private theorem box5498_12_gram83_run : box5498_12_gram75_right.bind (run row5498Orientation.signs 26 0x6032326132412130321042b8438721b6b184b283617332617480b47076b380b36173b062748180314031b3874387b28371838163) = box5498_12_gram83_run24 :=
  run_from_eq row5498Orientation.signs 8 18 0x6032326132412130321042b8438721b6b184b283617332617480b47076b380b36173b062748180314031b3874387b28371838163 box5498_12_gram83_run0_eq (run_from_eq row5498Orientation.signs 8 10 0x6032326132412130321042b8438721b6b184b283617332617480b47076b380b36173b062 box5498_12_gram83_run8_eq (run_from_eq row5498Orientation.signs 8 2 0x6032326132412130321042b8438721b6b184b283 box5498_12_gram83_run16_eq (box5498_12_gram83_run24_eq)))

def box5498_12_gram83 : Tree 12 := .close 26 0x6032326132412130321042b8438721b6b184b283617332617480b47076b380b36173b062748180314031b3874387b28371838163
private theorem box5498_12_gram83_checked : box5498_12_gram83.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram83_run (by decide +kernel)

def box5498_12_gram75 : Tree 12 := .split 0 0x0 3 8 (159407277986785) box5498_12_gram76 box5498_12_gram83
private theorem box5498_12_gram75_checked : box5498_12_gram75.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box5498_12_gram75_run box5498_12_gram75_left_eq box5498_12_gram75_right_eq box5498_12_gram76_checked box5498_12_gram83_checked

def box5498_12_gram59 : Tree 12 := .split 0 0x0 2 8 (-163089952817595) box5498_12_gram60 box5498_12_gram75
theorem box5498_12_gram59_checked : box5498_12_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_12_gram59_run box5498_12_gram59_left_eq box5498_12_gram59_right_eq box5498_12_gram60_checked box5498_12_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
