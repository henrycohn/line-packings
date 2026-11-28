module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box14.Bounds

/-! # Gram checks for row 5498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5498_14_gram63_run : box5498_14_gram1_right.bind (run row5498Orientation.signs 0 0x0) = box5498_14_gram1_right :=
  run_from_zero row5498Orientation.signs 0 box5498_14_gram1_right

private def box5498_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram1_right 0 0 2 8 (-164191656871557) false).map Grid.toRows)
private def box5498_14_gram63_left : Option (Grid 12) := box5498_14_gram63_leftRows.map Grid.ofRows
private theorem box5498_14_gram63_left_eq : splitChild? row5498Orientation.signs box5498_14_gram1_right 0 0 2 8 (-164191656871557) false = box5498_14_gram63_left := by decide +kernel

private def box5498_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram1_right 0 0 2 8 (-164191656871557) true).map Grid.toRows)
private def box5498_14_gram63_right : Option (Grid 12) := box5498_14_gram63_rightRows.map Grid.ofRows
private theorem box5498_14_gram63_right_eq : splitChild? row5498Orientation.signs box5498_14_gram1_right 0 0 2 8 (-164191656871557) true = box5498_14_gram63_right := by decide +kernel

private def box5498_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram63_left.bind (run row5498Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box5498_14_gram64_run0 : Option (Grid 12) := box5498_14_gram64_run0Rows.map Grid.ofRows
private theorem box5498_14_gram64_run0_eq : (box5498_14_gram63_left.bind (run row5498Orientation.signs 2 0x42858652)) = box5498_14_gram64_run0 := by decide +kernel

private theorem box5498_14_gram64_run : box5498_14_gram63_left.bind (run row5498Orientation.signs 2 0x42858652) = box5498_14_gram64_run0 :=
  box5498_14_gram64_run0_eq

private def box5498_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram64_run0 0 0 3 8 (158531125408841) false).map Grid.toRows)
private def box5498_14_gram64_left : Option (Grid 12) := box5498_14_gram64_leftRows.map Grid.ofRows
private theorem box5498_14_gram64_left_eq : splitChild? row5498Orientation.signs box5498_14_gram64_run0 0 0 3 8 (158531125408841) false = box5498_14_gram64_left := by decide +kernel

private def box5498_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram64_run0 0 0 3 8 (158531125408841) true).map Grid.toRows)
private def box5498_14_gram64_right : Option (Grid 12) := box5498_14_gram64_rightRows.map Grid.ofRows
private theorem box5498_14_gram64_right_eq : splitChild? row5498Orientation.signs box5498_14_gram64_run0 0 0 3 8 (158531125408841) true = box5498_14_gram64_right := by decide +kernel

private theorem box5498_14_gram65_run : box5498_14_gram64_left.bind (run row5498Orientation.signs 0 0x0) = box5498_14_gram64_left :=
  run_from_zero row5498Orientation.signs 0 box5498_14_gram64_left

private def box5498_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram64_left 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5498_14_gram65_left : Option (Grid 12) := box5498_14_gram65_leftRows.map Grid.ofRows
private theorem box5498_14_gram65_left_eq : splitChild? row5498Orientation.signs box5498_14_gram64_left 0 0 2 3 (87413832829098) false = box5498_14_gram65_left := by decide +kernel

private def box5498_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram64_left 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5498_14_gram65_right : Option (Grid 12) := box5498_14_gram65_rightRows.map Grid.ofRows
private theorem box5498_14_gram65_right_eq : splitChild? row5498Orientation.signs box5498_14_gram64_left 0 0 2 3 (87413832829098) true = box5498_14_gram65_right := by decide +kernel

private def box5498_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram65_left.bind (run row5498Orientation.signs 8 0x21303261613021306032326161302130603232612130))).map Grid.toRows)
private def box5498_14_gram66_run0 : Option (Grid 12) := box5498_14_gram66_run0Rows.map Grid.ofRows
private theorem box5498_14_gram66_run0_eq : (box5498_14_gram65_left.bind (run row5498Orientation.signs 8 0x21303261613021306032326161302130603232612130)) = box5498_14_gram66_run0 := by decide +kernel

private def box5498_14_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram66_run0.bind (run row5498Orientation.signs 3 0x213032616130))).map Grid.toRows)
private def box5498_14_gram66_run8 : Option (Grid 12) := box5498_14_gram66_run8Rows.map Grid.ofRows
private theorem box5498_14_gram66_run8_eq : (box5498_14_gram66_run0.bind (run row5498Orientation.signs 3 0x213032616130)) = box5498_14_gram66_run8 := by decide +kernel

private theorem box5498_14_gram66_run : box5498_14_gram65_left.bind (run row5498Orientation.signs 11 0x21303261613021306032326161302130603232612130) = box5498_14_gram66_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x21303261613021306032326161302130603232612130 box5498_14_gram66_run0_eq (box5498_14_gram66_run8_eq)

private def box5498_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram66_run8 0 0 2 8 (-186760539307032) false).map Grid.toRows)
private def box5498_14_gram66_left : Option (Grid 12) := box5498_14_gram66_leftRows.map Grid.ofRows
private theorem box5498_14_gram66_left_eq : splitChild? row5498Orientation.signs box5498_14_gram66_run8 0 0 2 8 (-186760539307032) false = box5498_14_gram66_left := by decide +kernel

private def box5498_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram66_run8 0 0 2 8 (-186760539307032) true).map Grid.toRows)
private def box5498_14_gram66_right : Option (Grid 12) := box5498_14_gram66_rightRows.map Grid.ofRows
private theorem box5498_14_gram66_right_eq : splitChild? row5498Orientation.signs box5498_14_gram66_run8 0 0 2 8 (-186760539307032) true = box5498_14_gram66_right := by decide +kernel

private def box5498_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram66_left.bind (run row5498Orientation.signs 8 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b583425343525142403175b042b8b495b385b58350634352538775b0b5825362b0625062438142b8b3864285b2838163658286528632))).map Grid.toRows)
private def box5498_14_gram67_run0 : Option (Grid 12) := box5498_14_gram67_run0Rows.map Grid.ofRows
private theorem box5498_14_gram67_run0_eq : (box5498_14_gram66_left.bind (run row5498Orientation.signs 8 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b583425343525142403175b042b8b495b385b58350634352538775b0b5825362b0625062438142b8b3864285b2838163658286528632)) = box5498_14_gram67_run0 := by decide +kernel

private def box5498_14_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram67_run0.bind (run row5498Orientation.signs 8 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b583425343525142403175b042b8b495b385b58350634352538775b0b5825362b06250624381))).map Grid.toRows)
private def box5498_14_gram67_run8 : Option (Grid 12) := box5498_14_gram67_run8Rows.map Grid.ofRows
private theorem box5498_14_gram67_run8_eq : (box5498_14_gram67_run0.bind (run row5498Orientation.signs 8 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b583425343525142403175b042b8b495b385b58350634352538775b0b5825362b06250624381)) = box5498_14_gram67_run8 := by decide +kernel

private def box5498_14_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram67_run8.bind (run row5498Orientation.signs 8 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b583425343525142403175b042b8b495b385b5835063))).map Grid.toRows)
private def box5498_14_gram67_run16 : Option (Grid 12) := box5498_14_gram67_run16Rows.map Grid.ofRows
private theorem box5498_14_gram67_run16_eq : (box5498_14_gram67_run8.bind (run row5498Orientation.signs 8 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b583425343525142403175b042b8b495b385b5835063)) = box5498_14_gram67_run16 := by decide +kernel

private def box5498_14_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram67_run16.bind (run row5498Orientation.signs 8 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b58342534352))).map Grid.toRows)
private def box5498_14_gram67_run24 : Option (Grid 12) := box5498_14_gram67_run24Rows.map Grid.ofRows
private theorem box5498_14_gram67_run24_eq : (box5498_14_gram67_run16.bind (run row5498Orientation.signs 8 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b58342534352)) = box5498_14_gram67_run24 := by decide +kernel

private def box5498_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram67_run24.bind (run row5498Orientation.signs 8 0x642164b842b8b465865342535362654264514351423164205120))).map Grid.toRows)
private def box5498_14_gram67_run32 : Option (Grid 12) := box5498_14_gram67_run32Rows.map Grid.ofRows
private theorem box5498_14_gram67_run32_eq : (box5498_14_gram67_run24.bind (run row5498Orientation.signs 8 0x642164b842b8b465865342535362654264514351423164205120)) = box5498_14_gram67_run32 := by decide +kernel

private def box5498_14_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram67_run32.bind (run row5498Orientation.signs 5 0x642164b842b8b4658653))).map Grid.toRows)
private def box5498_14_gram67_run40 : Option (Grid 12) := box5498_14_gram67_run40Rows.map Grid.ofRows
private theorem box5498_14_gram67_run40_eq : (box5498_14_gram67_run32.bind (run row5498Orientation.signs 5 0x642164b842b8b4658653)) = box5498_14_gram67_run40 := by decide +kernel

private theorem box5498_14_gram67_run : box5498_14_gram66_left.bind (run row5498Orientation.signs 45 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b583425343525142403175b042b8b495b385b58350634352538775b0b5825362b0625062438142b8b3864285b2838163658286528632) = box5498_14_gram67_run40 :=
  run_from_eq row5498Orientation.signs 8 37 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b583425343525142403175b042b8b495b385b58350634352538775b0b5825362b0625062438142b8b3864285b2838163658286528632 box5498_14_gram67_run0_eq (run_from_eq row5498Orientation.signs 8 29 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b583425343525142403175b042b8b495b385b58350634352538775b0b5825362b06250624381 box5498_14_gram67_run8_eq (run_from_eq row5498Orientation.signs 8 21 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b583425343525142403175b042b8b495b385b5835063 box5498_14_gram67_run16_eq (run_from_eq row5498Orientation.signs 8 13 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b58342534352 box5498_14_gram67_run24_eq (run_from_eq row5498Orientation.signs 8 5 0x642164b842b8b465865342535362654264514351423164205120 box5498_14_gram67_run32_eq (box5498_14_gram67_run40_eq)))))

def box5498_14_gram67 : Tree 12 := .close 45 0x642164b842b8b465865342535362654264514351423164205120431064b842b85387b495b583425343525142403175b042b8b495b385b58350634352538775b0b5825362b0625062438142b8b3864285b2838163658286528632
private theorem box5498_14_gram67_checked : box5498_14_gram67.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram67_run (by decide +kernel)

private theorem box5498_14_gram68_run : box5498_14_gram66_right.bind (run row5498Orientation.signs 0 0x0) = box5498_14_gram66_right :=
  run_from_zero row5498Orientation.signs 0 box5498_14_gram66_right

private def box5498_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram66_right 0 0 3 8 (136905664883819) false).map Grid.toRows)
private def box5498_14_gram68_left : Option (Grid 12) := box5498_14_gram68_leftRows.map Grid.ofRows
private theorem box5498_14_gram68_left_eq : splitChild? row5498Orientation.signs box5498_14_gram66_right 0 0 3 8 (136905664883819) false = box5498_14_gram68_left := by decide +kernel

private def box5498_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram66_right 0 0 3 8 (136905664883819) true).map Grid.toRows)
private def box5498_14_gram68_right : Option (Grid 12) := box5498_14_gram68_rightRows.map Grid.ofRows
private theorem box5498_14_gram68_right_eq : splitChild? row5498Orientation.signs box5498_14_gram66_right 0 0 3 8 (136905664883819) true = box5498_14_gram68_right := by decide +kernel

private theorem box5498_14_gram69_run : box5498_14_gram68_left.bind (run row5498Orientation.signs 0 0x0) = box5498_14_gram68_left :=
  run_from_zero row5498Orientation.signs 0 box5498_14_gram68_left

private def box5498_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram68_left 0 0 2 3 (72208355570816) false).map Grid.toRows)
private def box5498_14_gram69_left : Option (Grid 12) := box5498_14_gram69_leftRows.map Grid.ofRows
private theorem box5498_14_gram69_left_eq : splitChild? row5498Orientation.signs box5498_14_gram68_left 0 0 2 3 (72208355570816) false = box5498_14_gram69_left := by decide +kernel

private def box5498_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram68_left 0 0 2 3 (72208355570816) true).map Grid.toRows)
private def box5498_14_gram69_right : Option (Grid 12) := box5498_14_gram69_rightRows.map Grid.ofRows
private theorem box5498_14_gram69_right_eq : splitChild? row5498Orientation.signs box5498_14_gram68_left 0 0 2 3 (72208355570816) true = box5498_14_gram69_right := by decide +kernel

private def box5498_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram69_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_14_gram70_run0 : Option (Grid 12) := box5498_14_gram70_run0Rows.map Grid.ofRows
private theorem box5498_14_gram70_run0_eq : (box5498_14_gram69_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_14_gram70_run0 := by decide +kernel

private theorem box5498_14_gram70_run : box5498_14_gram69_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_14_gram70_run0 :=
  box5498_14_gram70_run0_eq

def box5498_14_gram70 : Tree 12 := .close 2 0x32102163
private theorem box5498_14_gram70_checked : box5498_14_gram70.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram70_run (by decide +kernel)

private def box5498_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram69_right.bind (run row5498Orientation.signs 8 0x21b6b184b453815261525132435153205120b385506353626532538775b0b5825362b0625062514242b8b2836582863260322130))).map Grid.toRows)
private def box5498_14_gram71_run0 : Option (Grid 12) := box5498_14_gram71_run0Rows.map Grid.ofRows
private theorem box5498_14_gram71_run0_eq : (box5498_14_gram69_right.bind (run row5498Orientation.signs 8 0x21b6b184b453815261525132435153205120b385506353626532538775b0b5825362b0625062514242b8b2836582863260322130)) = box5498_14_gram71_run0 := by decide +kernel

private def box5498_14_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram71_run0.bind (run row5498Orientation.signs 8 0x21b6b184b453815261525132435153205120b385506353626532538775b0b5825362b062))).map Grid.toRows)
private def box5498_14_gram71_run8 : Option (Grid 12) := box5498_14_gram71_run8Rows.map Grid.ofRows
private theorem box5498_14_gram71_run8_eq : (box5498_14_gram71_run0.bind (run row5498Orientation.signs 8 0x21b6b184b453815261525132435153205120b385506353626532538775b0b5825362b062)) = box5498_14_gram71_run8 := by decide +kernel

private def box5498_14_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram71_run8.bind (run row5498Orientation.signs 8 0x21b6b184b453815261525132435153205120b385))).map Grid.toRows)
private def box5498_14_gram71_run16 : Option (Grid 12) := box5498_14_gram71_run16Rows.map Grid.ofRows
private theorem box5498_14_gram71_run16_eq : (box5498_14_gram71_run8.bind (run row5498Orientation.signs 8 0x21b6b184b453815261525132435153205120b385)) = box5498_14_gram71_run16 := by decide +kernel

private def box5498_14_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram71_run16.bind (run row5498Orientation.signs 2 0x21b6b184))).map Grid.toRows)
private def box5498_14_gram71_run24 : Option (Grid 12) := box5498_14_gram71_run24Rows.map Grid.ofRows
private theorem box5498_14_gram71_run24_eq : (box5498_14_gram71_run16.bind (run row5498Orientation.signs 2 0x21b6b184)) = box5498_14_gram71_run24 := by decide +kernel

private theorem box5498_14_gram71_run : box5498_14_gram69_right.bind (run row5498Orientation.signs 26 0x21b6b184b453815261525132435153205120b385506353626532538775b0b5825362b0625062514242b8b2836582863260322130) = box5498_14_gram71_run24 :=
  run_from_eq row5498Orientation.signs 8 18 0x21b6b184b453815261525132435153205120b385506353626532538775b0b5825362b0625062514242b8b2836582863260322130 box5498_14_gram71_run0_eq (run_from_eq row5498Orientation.signs 8 10 0x21b6b184b453815261525132435153205120b385506353626532538775b0b5825362b062 box5498_14_gram71_run8_eq (run_from_eq row5498Orientation.signs 8 2 0x21b6b184b453815261525132435153205120b385 box5498_14_gram71_run16_eq (box5498_14_gram71_run24_eq)))

def box5498_14_gram71 : Tree 12 := .close 26 0x21b6b184b453815261525132435153205120b385506353626532538775b0b5825362b0625062514242b8b2836582863260322130
private theorem box5498_14_gram71_checked : box5498_14_gram71.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram71_run (by decide +kernel)

def box5498_14_gram69 : Tree 12 := .split 0 0x0 2 3 (72208355570816) box5498_14_gram70 box5498_14_gram71
private theorem box5498_14_gram69_checked : box5498_14_gram69.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram68_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram69_run box5498_14_gram69_left_eq box5498_14_gram69_right_eq box5498_14_gram70_checked box5498_14_gram71_checked

private def box5498_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram68_right.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b2857285b583758371324381723175b053877285b583817375b053b85387b582b0625062b387b283718365828632))).map Grid.toRows)
private def box5498_14_gram72_run0 : Option (Grid 12) := box5498_14_gram72_run0Rows.map Grid.ofRows
private theorem box5498_14_gram72_run0_eq : (box5498_14_gram68_right.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b2857285b583758371324381723175b053877285b583817375b053b85387b582b0625062b387b283718365828632)) = box5498_14_gram72_run0 := by decide +kernel

private def box5498_14_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram72_run0.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b2857285b583758371324381723175b053877285b583817375b053b85387))).map Grid.toRows)
private def box5498_14_gram72_run8 : Option (Grid 12) := box5498_14_gram72_run8Rows.map Grid.ofRows
private theorem box5498_14_gram72_run8_eq : (box5498_14_gram72_run0.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b2857285b583758371324381723175b053877285b583817375b053b85387)) = box5498_14_gram72_run8 := by decide +kernel

private def box5498_14_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram72_run8.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b2857285b5837583713243817231))).map Grid.toRows)
private def box5498_14_gram72_run16 : Option (Grid 12) := box5498_14_gram72_run16Rows.map Grid.ofRows
private theorem box5498_14_gram72_run16_eq : (box5498_14_gram72_run8.bind (run row5498Orientation.signs 8 0x74317421432142b8b495b2857285b5837583713243817231)) = box5498_14_gram72_run16 := by decide +kernel

private def box5498_14_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram72_run16.bind (run row5498Orientation.signs 4 0x74317421432142b8))).map Grid.toRows)
private def box5498_14_gram72_run24 : Option (Grid 12) := box5498_14_gram72_run24Rows.map Grid.ofRows
private theorem box5498_14_gram72_run24_eq : (box5498_14_gram72_run16.bind (run row5498Orientation.signs 4 0x74317421432142b8)) = box5498_14_gram72_run24 := by decide +kernel

private theorem box5498_14_gram72_run : box5498_14_gram68_right.bind (run row5498Orientation.signs 28 0x74317421432142b8b495b2857285b583758371324381723175b053877285b583817375b053b85387b582b0625062b387b283718365828632) = box5498_14_gram72_run24 :=
  run_from_eq row5498Orientation.signs 8 20 0x74317421432142b8b495b2857285b583758371324381723175b053877285b583817375b053b85387b582b0625062b387b283718365828632 box5498_14_gram72_run0_eq (run_from_eq row5498Orientation.signs 8 12 0x74317421432142b8b495b2857285b583758371324381723175b053877285b583817375b053b85387 box5498_14_gram72_run8_eq (run_from_eq row5498Orientation.signs 8 4 0x74317421432142b8b495b2857285b5837583713243817231 box5498_14_gram72_run16_eq (box5498_14_gram72_run24_eq)))

def box5498_14_gram72 : Tree 12 := .close 28 0x74317421432142b8b495b2857285b583758371324381723175b053877285b583817375b053b85387b582b0625062b387b283718365828632
private theorem box5498_14_gram72_checked : box5498_14_gram72.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram72_run (by decide +kernel)

def box5498_14_gram68 : Tree 12 := .split 0 0x0 3 8 (136905664883819) box5498_14_gram69 box5498_14_gram72
private theorem box5498_14_gram68_checked : box5498_14_gram68.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram68_run box5498_14_gram68_left_eq box5498_14_gram68_right_eq box5498_14_gram69_checked box5498_14_gram72_checked

def box5498_14_gram66 : Tree 12 := .split 11 0x21303261613021306032326161302130603232612130 2 8 (-186760539307032) box5498_14_gram67 box5498_14_gram68
private theorem box5498_14_gram66_checked : box5498_14_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram66_run box5498_14_gram66_left_eq box5498_14_gram66_right_eq box5498_14_gram67_checked box5498_14_gram68_checked

private def box5498_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram65_right.bind (run row5498Orientation.signs 8 0xb162b0625062603232106582b36286322130321021303210b2832130))).map Grid.toRows)
private def box5498_14_gram73_run0 : Option (Grid 12) := box5498_14_gram73_run0Rows.map Grid.ofRows
private theorem box5498_14_gram73_run0_eq : (box5498_14_gram65_right.bind (run row5498Orientation.signs 8 0xb162b0625062603232106582b36286322130321021303210b2832130)) = box5498_14_gram73_run0 := by decide +kernel

private def box5498_14_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram73_run0.bind (run row5498Orientation.signs 6 0xb162b0625062603232106582))).map Grid.toRows)
private def box5498_14_gram73_run8 : Option (Grid 12) := box5498_14_gram73_run8Rows.map Grid.ofRows
private theorem box5498_14_gram73_run8_eq : (box5498_14_gram73_run0.bind (run row5498Orientation.signs 6 0xb162b0625062603232106582)) = box5498_14_gram73_run8 := by decide +kernel

private theorem box5498_14_gram73_run : box5498_14_gram65_right.bind (run row5498Orientation.signs 14 0xb162b0625062603232106582b36286322130321021303210b2832130) = box5498_14_gram73_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0xb162b0625062603232106582b36286322130321021303210b2832130 box5498_14_gram73_run0_eq (box5498_14_gram73_run8_eq)

private def box5498_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram73_run8 0 0 2 8 (-186760539307032) false).map Grid.toRows)
private def box5498_14_gram73_left : Option (Grid 12) := box5498_14_gram73_leftRows.map Grid.ofRows
private theorem box5498_14_gram73_left_eq : splitChild? row5498Orientation.signs box5498_14_gram73_run8 0 0 2 8 (-186760539307032) false = box5498_14_gram73_left := by decide +kernel

private def box5498_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram73_run8 0 0 2 8 (-186760539307032) true).map Grid.toRows)
private def box5498_14_gram73_right : Option (Grid 12) := box5498_14_gram73_rightRows.map Grid.ofRows
private theorem box5498_14_gram73_right_eq : splitChild? row5498Orientation.signs box5498_14_gram73_run8 0 0 2 8 (-186760539307032) true = box5498_14_gram73_right := by decide +kernel

private def box5498_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram73_left.bind (run row5498Orientation.signs 8 0x21b6b154b453b3625142b53261323241512042b850b75387438774b5b184b583b453b53275b05387b582b3625362b0625062438175b0b283b0838163b5826582806286528632))).map Grid.toRows)
private def box5498_14_gram74_run0 : Option (Grid 12) := box5498_14_gram74_run0Rows.map Grid.ofRows
private theorem box5498_14_gram74_run0_eq : (box5498_14_gram73_left.bind (run row5498Orientation.signs 8 0x21b6b154b453b3625142b53261323241512042b850b75387438774b5b184b583b453b53275b05387b582b3625362b0625062438175b0b283b0838163b5826582806286528632)) = box5498_14_gram74_run0 := by decide +kernel

private def box5498_14_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram74_run0.bind (run row5498Orientation.signs 8 0x21b6b154b453b3625142b53261323241512042b850b75387438774b5b184b583b453b53275b05387b582b3625362b0625062438175b0))).map Grid.toRows)
private def box5498_14_gram74_run8 : Option (Grid 12) := box5498_14_gram74_run8Rows.map Grid.ofRows
private theorem box5498_14_gram74_run8_eq : (box5498_14_gram74_run0.bind (run row5498Orientation.signs 8 0x21b6b154b453b3625142b53261323241512042b850b75387438774b5b184b583b453b53275b05387b582b3625362b0625062438175b0)) = box5498_14_gram74_run8 := by decide +kernel

private def box5498_14_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram74_run8.bind (run row5498Orientation.signs 8 0x21b6b154b453b3625142b53261323241512042b850b75387438774b5b184b583b453b53275b0))).map Grid.toRows)
private def box5498_14_gram74_run16 : Option (Grid 12) := box5498_14_gram74_run16Rows.map Grid.ofRows
private theorem box5498_14_gram74_run16_eq : (box5498_14_gram74_run8.bind (run row5498Orientation.signs 8 0x21b6b154b453b3625142b53261323241512042b850b75387438774b5b184b583b453b53275b0)) = box5498_14_gram74_run16 := by decide +kernel

private def box5498_14_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram74_run16.bind (run row5498Orientation.signs 8 0x21b6b154b453b3625142b53261323241512042b850b7))).map Grid.toRows)
private def box5498_14_gram74_run24 : Option (Grid 12) := box5498_14_gram74_run24Rows.map Grid.ofRows
private theorem box5498_14_gram74_run24_eq : (box5498_14_gram74_run16.bind (run row5498Orientation.signs 8 0x21b6b154b453b3625142b53261323241512042b850b7)) = box5498_14_gram74_run24 := by decide +kernel

private def box5498_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram74_run24.bind (run row5498Orientation.signs 3 0x21b6b154b453))).map Grid.toRows)
private def box5498_14_gram74_run32 : Option (Grid 12) := box5498_14_gram74_run32Rows.map Grid.ofRows
private theorem box5498_14_gram74_run32_eq : (box5498_14_gram74_run24.bind (run row5498Orientation.signs 3 0x21b6b154b453)) = box5498_14_gram74_run32 := by decide +kernel

private theorem box5498_14_gram74_run : box5498_14_gram73_left.bind (run row5498Orientation.signs 35 0x21b6b154b453b3625142b53261323241512042b850b75387438774b5b184b583b453b53275b05387b582b3625362b0625062438175b0b283b0838163b5826582806286528632) = box5498_14_gram74_run32 :=
  run_from_eq row5498Orientation.signs 8 27 0x21b6b154b453b3625142b53261323241512042b850b75387438774b5b184b583b453b53275b05387b582b3625362b0625062438175b0b283b0838163b5826582806286528632 box5498_14_gram74_run0_eq (run_from_eq row5498Orientation.signs 8 19 0x21b6b154b453b3625142b53261323241512042b850b75387438774b5b184b583b453b53275b05387b582b3625362b0625062438175b0 box5498_14_gram74_run8_eq (run_from_eq row5498Orientation.signs 8 11 0x21b6b154b453b3625142b53261323241512042b850b75387438774b5b184b583b453b53275b0 box5498_14_gram74_run16_eq (run_from_eq row5498Orientation.signs 8 3 0x21b6b154b453b3625142b53261323241512042b850b7 box5498_14_gram74_run24_eq (box5498_14_gram74_run32_eq))))

def box5498_14_gram74 : Tree 12 := .close 35 0x21b6b154b453b3625142b53261323241512042b850b75387438774b5b184b583b453b53275b05387b582b3625362b0625062438175b0b283b0838163b5826582806286528632
private theorem box5498_14_gram74_checked : box5498_14_gram74.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram74_run (by decide +kernel)

private def box5498_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram73_right.bind (run row5498Orientation.signs 5 0x75b05062b58265828632))).map Grid.toRows)
private def box5498_14_gram75_run0 : Option (Grid 12) := box5498_14_gram75_run0Rows.map Grid.ofRows
private theorem box5498_14_gram75_run0_eq : (box5498_14_gram73_right.bind (run row5498Orientation.signs 5 0x75b05062b58265828632)) = box5498_14_gram75_run0 := by decide +kernel

private theorem box5498_14_gram75_run : box5498_14_gram73_right.bind (run row5498Orientation.signs 5 0x75b05062b58265828632) = box5498_14_gram75_run0 :=
  box5498_14_gram75_run0_eq

private def box5498_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram75_run0 0 0 3 8 (136905664883819) false).map Grid.toRows)
private def box5498_14_gram75_left : Option (Grid 12) := box5498_14_gram75_leftRows.map Grid.ofRows
private theorem box5498_14_gram75_left_eq : splitChild? row5498Orientation.signs box5498_14_gram75_run0 0 0 3 8 (136905664883819) false = box5498_14_gram75_left := by decide +kernel

private def box5498_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram75_run0 0 0 3 8 (136905664883819) true).map Grid.toRows)
private def box5498_14_gram75_right : Option (Grid 12) := box5498_14_gram75_rightRows.map Grid.ofRows
private theorem box5498_14_gram75_right_eq : splitChild? row5498Orientation.signs box5498_14_gram75_run0 0 0 3 8 (136905664883819) true = box5498_14_gram75_right := by decide +kernel

private def box5498_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram75_left.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532402153205063653242515320512050635362506251426532538775b042b8b495b58353625387))).map Grid.toRows)
private def box5498_14_gram76_run0 : Option (Grid 12) := box5498_14_gram76_run0Rows.map Grid.ofRows
private theorem box5498_14_gram76_run0_eq : (box5498_14_gram75_left.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532402153205063653242515320512050635362506251426532538775b042b8b495b58353625387)) = box5498_14_gram76_run0 := by decide +kernel

private def box5498_14_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram76_run0.bind (run row5498Orientation.signs 8 0x5432432142b8b45343514251532051204310506350625142653240215320506365324251532051205063536250625142))).map Grid.toRows)
private def box5498_14_gram76_run8 : Option (Grid 12) := box5498_14_gram76_run8Rows.map Grid.ofRows
private theorem box5498_14_gram76_run8_eq : (box5498_14_gram76_run0.bind (run row5498Orientation.signs 8 0x5432432142b8b45343514251532051204310506350625142653240215320506365324251532051205063536250625142)) = box5498_14_gram76_run8 := by decide +kernel

private def box5498_14_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram76_run8.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532402153205063))).map Grid.toRows)
private def box5498_14_gram76_run16 : Option (Grid 12) := box5498_14_gram76_run16Rows.map Grid.ofRows
private theorem box5498_14_gram76_run16_eq : (box5498_14_gram76_run8.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532402153205063)) = box5498_14_gram76_run16 := by decide +kernel

private def box5498_14_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram76_run16.bind (run row5498Orientation.signs 8 0x5432432142b8b4534351425153205120))).map Grid.toRows)
private def box5498_14_gram76_run24 : Option (Grid 12) := box5498_14_gram76_run24Rows.map Grid.ofRows
private theorem box5498_14_gram76_run24_eq : (box5498_14_gram76_run16.bind (run row5498Orientation.signs 8 0x5432432142b8b4534351425153205120)) = box5498_14_gram76_run24 := by decide +kernel

private theorem box5498_14_gram76_run : box5498_14_gram75_left.bind (run row5498Orientation.signs 32 0x5432432142b8b453435142515320512043105063506251426532402153205063653242515320512050635362506251426532538775b042b8b495b58353625387) = box5498_14_gram76_run24 :=
  run_from_eq row5498Orientation.signs 8 24 0x5432432142b8b453435142515320512043105063506251426532402153205063653242515320512050635362506251426532538775b042b8b495b58353625387 box5498_14_gram76_run0_eq (run_from_eq row5498Orientation.signs 8 16 0x5432432142b8b45343514251532051204310506350625142653240215320506365324251532051205063536250625142 box5498_14_gram76_run8_eq (run_from_eq row5498Orientation.signs 8 8 0x5432432142b8b453435142515320512043105063506251426532402153205063 box5498_14_gram76_run16_eq (box5498_14_gram76_run24_eq)))

def box5498_14_gram76 : Tree 12 := .close 32 0x5432432142b8b453435142515320512043105063506251426532402153205063653242515320512050635362506251426532538775b042b8b495b58353625387
private theorem box5498_14_gram76_checked : box5498_14_gram76.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram75_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram76_run (by decide +kernel)

private def box5498_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram75_right.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b3b453b582b362438153b8538781b3b2837183))).map Grid.toRows)
private def box5498_14_gram77_run0 : Option (Grid 12) := box5498_14_gram77_run0Rows.map Grid.ofRows
private theorem box5498_14_gram77_run0_eq : (box5498_14_gram75_right.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b3b453b582b362438153b8538781b3b2837183)) = box5498_14_gram77_run0 := by decide +kernel

private def box5498_14_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram77_run0.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b3b453))).map Grid.toRows)
private def box5498_14_gram77_run8 : Option (Grid 12) := box5498_14_gram77_run8Rows.map Grid.ofRows
private theorem box5498_14_gram77_run8_eq : (box5498_14_gram77_run0.bind (run row5498Orientation.signs 8 0x543242717431432142b85387728575b3b453)) = box5498_14_gram77_run8 := by decide +kernel

private def box5498_14_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram77_run8.bind (run row5498Orientation.signs 1 0x5432))).map Grid.toRows)
private def box5498_14_gram77_run16 : Option (Grid 12) := box5498_14_gram77_run16Rows.map Grid.ofRows
private theorem box5498_14_gram77_run16_eq : (box5498_14_gram77_run8.bind (run row5498Orientation.signs 1 0x5432)) = box5498_14_gram77_run16 := by decide +kernel

private theorem box5498_14_gram77_run : box5498_14_gram75_right.bind (run row5498Orientation.signs 17 0x543242717431432142b85387728575b3b453b582b362438153b8538781b3b2837183) = box5498_14_gram77_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x543242717431432142b85387728575b3b453b582b362438153b8538781b3b2837183 box5498_14_gram77_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x543242717431432142b85387728575b3b453 box5498_14_gram77_run8_eq (box5498_14_gram77_run16_eq))

def box5498_14_gram77 : Tree 12 := .close 17 0x543242717431432142b85387728575b3b453b582b362438153b8538781b3b2837183
private theorem box5498_14_gram77_checked : box5498_14_gram77.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram77_run (by decide +kernel)

def box5498_14_gram75 : Tree 12 := .split 5 0x75b05062b58265828632 3 8 (136905664883819) box5498_14_gram76 box5498_14_gram77
private theorem box5498_14_gram75_checked : box5498_14_gram75.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram75_run box5498_14_gram75_left_eq box5498_14_gram75_right_eq box5498_14_gram76_checked box5498_14_gram77_checked

def box5498_14_gram73 : Tree 12 := .split 14 0xb162b0625062603232106582b36286322130321021303210b2832130 2 8 (-186760539307032) box5498_14_gram74 box5498_14_gram75
private theorem box5498_14_gram73_checked : box5498_14_gram73.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram73_run box5498_14_gram73_left_eq box5498_14_gram73_right_eq box5498_14_gram74_checked box5498_14_gram75_checked

def box5498_14_gram65 : Tree 12 := .split 0 0x0 2 3 (87413832829098) box5498_14_gram66 box5498_14_gram73
private theorem box5498_14_gram65_checked : box5498_14_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram65_run box5498_14_gram65_left_eq box5498_14_gram65_right_eq box5498_14_gram66_checked box5498_14_gram73_checked

private def box5498_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram64_right.bind (run row5498Orientation.signs 8 0x304140b840b74387b46580b3648365b2b582b562b062806274814381823164b8b387b283718386738163))).map Grid.toRows)
private def box5498_14_gram78_run0 : Option (Grid 12) := box5498_14_gram78_run0Rows.map Grid.ofRows
private theorem box5498_14_gram78_run0_eq : (box5498_14_gram64_right.bind (run row5498Orientation.signs 8 0x304140b840b74387b46580b3648365b2b582b562b062806274814381823164b8b387b283718386738163)) = box5498_14_gram78_run0 := by decide +kernel

private def box5498_14_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram78_run0.bind (run row5498Orientation.signs 8 0x304140b840b74387b46580b3648365b2b582b562b06280627481))).map Grid.toRows)
private def box5498_14_gram78_run8 : Option (Grid 12) := box5498_14_gram78_run8Rows.map Grid.ofRows
private theorem box5498_14_gram78_run8_eq : (box5498_14_gram78_run0.bind (run row5498Orientation.signs 8 0x304140b840b74387b46580b3648365b2b582b562b06280627481)) = box5498_14_gram78_run8 := by decide +kernel

private def box5498_14_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram78_run8.bind (run row5498Orientation.signs 5 0x304140b840b74387b465))).map Grid.toRows)
private def box5498_14_gram78_run16 : Option (Grid 12) := box5498_14_gram78_run16Rows.map Grid.ofRows
private theorem box5498_14_gram78_run16_eq : (box5498_14_gram78_run8.bind (run row5498Orientation.signs 5 0x304140b840b74387b465)) = box5498_14_gram78_run16 := by decide +kernel

private theorem box5498_14_gram78_run : box5498_14_gram64_right.bind (run row5498Orientation.signs 21 0x304140b840b74387b46580b3648365b2b582b562b062806274814381823164b8b387b283718386738163) = box5498_14_gram78_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x304140b840b74387b46580b3648365b2b582b562b062806274814381823164b8b387b283718386738163 box5498_14_gram78_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x304140b840b74387b46580b3648365b2b582b562b06280627481 box5498_14_gram78_run8_eq (box5498_14_gram78_run16_eq))

def box5498_14_gram78 : Tree 12 := .close 21 0x304140b840b74387b46580b3648365b2b582b562b062806274814381823164b8b387b283718386738163
private theorem box5498_14_gram78_checked : box5498_14_gram78.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram78_run (by decide +kernel)

def box5498_14_gram64 : Tree 12 := .split 2 0x42858652 3 8 (158531125408841) box5498_14_gram65 box5498_14_gram78
private theorem box5498_14_gram64_checked : box5498_14_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram64_run box5498_14_gram64_left_eq box5498_14_gram64_right_eq box5498_14_gram65_checked box5498_14_gram78_checked

private theorem box5498_14_gram79_run : box5498_14_gram63_right.bind (run row5498Orientation.signs 0 0x0) = box5498_14_gram63_right :=
  run_from_zero row5498Orientation.signs 0 box5498_14_gram63_right

private def box5498_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram63_right 0 0 3 8 (158531125408841) false).map Grid.toRows)
private def box5498_14_gram79_left : Option (Grid 12) := box5498_14_gram79_leftRows.map Grid.ofRows
private theorem box5498_14_gram79_left_eq : splitChild? row5498Orientation.signs box5498_14_gram63_right 0 0 3 8 (158531125408841) false = box5498_14_gram79_left := by decide +kernel

private def box5498_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram63_right 0 0 3 8 (158531125408841) true).map Grid.toRows)
private def box5498_14_gram79_right : Option (Grid 12) := box5498_14_gram79_rightRows.map Grid.ofRows
private theorem box5498_14_gram79_right_eq : splitChild? row5498Orientation.signs box5498_14_gram63_right 0 0 3 8 (158531125408841) true = box5498_14_gram79_right := by decide +kernel

private def box5498_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram79_left.bind (run row5498Orientation.signs 2 0x53877183))).map Grid.toRows)
private def box5498_14_gram80_run0 : Option (Grid 12) := box5498_14_gram80_run0Rows.map Grid.ofRows
private theorem box5498_14_gram80_run0_eq : (box5498_14_gram79_left.bind (run row5498Orientation.signs 2 0x53877183)) = box5498_14_gram80_run0 := by decide +kernel

private theorem box5498_14_gram80_run : box5498_14_gram79_left.bind (run row5498Orientation.signs 2 0x53877183) = box5498_14_gram80_run0 :=
  box5498_14_gram80_run0_eq

private def box5498_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram80_run0 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5498_14_gram80_left : Option (Grid 12) := box5498_14_gram80_leftRows.map Grid.ofRows
private theorem box5498_14_gram80_left_eq : splitChild? row5498Orientation.signs box5498_14_gram80_run0 0 0 2 3 (87413832829098) false = box5498_14_gram80_left := by decide +kernel

private def box5498_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram80_run0 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5498_14_gram80_right : Option (Grid 12) := box5498_14_gram80_rightRows.map Grid.ofRows
private theorem box5498_14_gram80_right_eq : splitChild? row5498Orientation.signs box5498_14_gram80_run0 0 0 2 3 (87413832829098) true = box5498_14_gram80_right := by decide +kernel

private def box5498_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram80_left.bind (run row5498Orientation.signs 8 0x3261723161302130603232616130213060323261613021306032326161302163603232612130))).map Grid.toRows)
private def box5498_14_gram81_run0 : Option (Grid 12) := box5498_14_gram81_run0Rows.map Grid.ofRows
private theorem box5498_14_gram81_run0_eq : (box5498_14_gram80_left.bind (run row5498Orientation.signs 8 0x3261723161302130603232616130213060323261613021306032326161302163603232612130)) = box5498_14_gram81_run0 := by decide +kernel

private def box5498_14_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram81_run0.bind (run row5498Orientation.signs 8 0x32617231613021306032326161302130603232616130))).map Grid.toRows)
private def box5498_14_gram81_run8 : Option (Grid 12) := box5498_14_gram81_run8Rows.map Grid.ofRows
private theorem box5498_14_gram81_run8_eq : (box5498_14_gram81_run0.bind (run row5498Orientation.signs 8 0x32617231613021306032326161302130603232616130)) = box5498_14_gram81_run8 := by decide +kernel

private def box5498_14_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram81_run8.bind (run row5498Orientation.signs 3 0x326172316130))).map Grid.toRows)
private def box5498_14_gram81_run16 : Option (Grid 12) := box5498_14_gram81_run16Rows.map Grid.ofRows
private theorem box5498_14_gram81_run16_eq : (box5498_14_gram81_run8.bind (run row5498Orientation.signs 3 0x326172316130)) = box5498_14_gram81_run16 := by decide +kernel

private theorem box5498_14_gram81_run : box5498_14_gram80_left.bind (run row5498Orientation.signs 19 0x3261723161302130603232616130213060323261613021306032326161302163603232612130) = box5498_14_gram81_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x3261723161302130603232616130213060323261613021306032326161302163603232612130 box5498_14_gram81_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x32617231613021306032326161302130603232616130 box5498_14_gram81_run8_eq (box5498_14_gram81_run16_eq))

private def box5498_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram81_run16 0 0 2 8 (-141622774436083) false).map Grid.toRows)
private def box5498_14_gram81_left : Option (Grid 12) := box5498_14_gram81_leftRows.map Grid.ofRows
private theorem box5498_14_gram81_left_eq : splitChild? row5498Orientation.signs box5498_14_gram81_run16 0 0 2 8 (-141622774436083) false = box5498_14_gram81_left := by decide +kernel

private def box5498_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram81_run16 0 0 2 8 (-141622774436083) true).map Grid.toRows)
private def box5498_14_gram81_right : Option (Grid 12) := box5498_14_gram81_rightRows.map Grid.ofRows
private theorem box5498_14_gram81_right_eq : splitChild? row5498Orientation.signs box5498_14_gram81_run16 0 0 2 8 (-141622774436083) true = box5498_14_gram81_right := by decide +kernel

private def box5498_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram81_left.bind (run row5498Orientation.signs 8 0xb7427432b2714271326172417431432142b8b18772854283b1736173754371324321b47042b85387728574834283754340314321b47074834283403143215362b062438142b8b2864285658281628632))).map Grid.toRows)
private def box5498_14_gram82_run0 : Option (Grid 12) := box5498_14_gram82_run0Rows.map Grid.ofRows
private theorem box5498_14_gram82_run0_eq : (box5498_14_gram81_left.bind (run row5498Orientation.signs 8 0xb7427432b2714271326172417431432142b8b18772854283b1736173754371324321b47042b85387728574834283754340314321b47074834283403143215362b062438142b8b2864285658281628632)) = box5498_14_gram82_run0 := by decide +kernel

private def box5498_14_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram82_run0.bind (run row5498Orientation.signs 8 0xb7427432b2714271326172417431432142b8b18772854283b1736173754371324321b47042b85387728574834283754340314321b47074834283403143215362))).map Grid.toRows)
private def box5498_14_gram82_run8 : Option (Grid 12) := box5498_14_gram82_run8Rows.map Grid.ofRows
private theorem box5498_14_gram82_run8_eq : (box5498_14_gram82_run0.bind (run row5498Orientation.signs 8 0xb7427432b2714271326172417431432142b8b18772854283b1736173754371324321b47042b85387728574834283754340314321b47074834283403143215362)) = box5498_14_gram82_run8 := by decide +kernel

private def box5498_14_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram82_run8.bind (run row5498Orientation.signs 8 0xb7427432b2714271326172417431432142b8b18772854283b1736173754371324321b47042b853877285748342837543))).map Grid.toRows)
private def box5498_14_gram82_run16 : Option (Grid 12) := box5498_14_gram82_run16Rows.map Grid.ofRows
private theorem box5498_14_gram82_run16_eq : (box5498_14_gram82_run8.bind (run row5498Orientation.signs 8 0xb7427432b2714271326172417431432142b8b18772854283b1736173754371324321b47042b853877285748342837543)) = box5498_14_gram82_run16 := by decide +kernel

private def box5498_14_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram82_run16.bind (run row5498Orientation.signs 8 0xb7427432b2714271326172417431432142b8b18772854283b173617375437132))).map Grid.toRows)
private def box5498_14_gram82_run24 : Option (Grid 12) := box5498_14_gram82_run24Rows.map Grid.ofRows
private theorem box5498_14_gram82_run24_eq : (box5498_14_gram82_run16.bind (run row5498Orientation.signs 8 0xb7427432b2714271326172417431432142b8b18772854283b173617375437132)) = box5498_14_gram82_run24 := by decide +kernel

private def box5498_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram82_run24.bind (run row5498Orientation.signs 8 0xb7427432b27142713261724174314321))).map Grid.toRows)
private def box5498_14_gram82_run32 : Option (Grid 12) := box5498_14_gram82_run32Rows.map Grid.ofRows
private theorem box5498_14_gram82_run32_eq : (box5498_14_gram82_run24.bind (run row5498Orientation.signs 8 0xb7427432b27142713261724174314321)) = box5498_14_gram82_run32 := by decide +kernel

private theorem box5498_14_gram82_run : box5498_14_gram81_left.bind (run row5498Orientation.signs 40 0xb7427432b2714271326172417431432142b8b18772854283b1736173754371324321b47042b85387728574834283754340314321b47074834283403143215362b062438142b8b2864285658281628632) = box5498_14_gram82_run32 :=
  run_from_eq row5498Orientation.signs 8 32 0xb7427432b2714271326172417431432142b8b18772854283b1736173754371324321b47042b85387728574834283754340314321b47074834283403143215362b062438142b8b2864285658281628632 box5498_14_gram82_run0_eq (run_from_eq row5498Orientation.signs 8 24 0xb7427432b2714271326172417431432142b8b18772854283b1736173754371324321b47042b85387728574834283754340314321b47074834283403143215362 box5498_14_gram82_run8_eq (run_from_eq row5498Orientation.signs 8 16 0xb7427432b2714271326172417431432142b8b18772854283b1736173754371324321b47042b853877285748342837543 box5498_14_gram82_run16_eq (run_from_eq row5498Orientation.signs 8 8 0xb7427432b2714271326172417431432142b8b18772854283b173617375437132 box5498_14_gram82_run24_eq (box5498_14_gram82_run32_eq))))

def box5498_14_gram82 : Tree 12 := .close 40 0xb7427432b2714271326172417431432142b8b18772854283b1736173754371324321b47042b85387728574834283754340314321b47074834283403143215362b062438142b8b2864285658281628632
private theorem box5498_14_gram82_checked : box5498_14_gram82.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram81_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram82_run (by decide +kernel)

private def box5498_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram81_right.bind (run row5498Orientation.signs 8 0x321021b6b184b471b2717483b173b172b16271324381b2867285b18281628632))).map Grid.toRows)
private def box5498_14_gram83_run0 : Option (Grid 12) := box5498_14_gram83_run0Rows.map Grid.ofRows
private theorem box5498_14_gram83_run0_eq : (box5498_14_gram81_right.bind (run row5498Orientation.signs 8 0x321021b6b184b471b2717483b173b172b16271324381b2867285b18281628632)) = box5498_14_gram83_run0 := by decide +kernel

private def box5498_14_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram83_run0.bind (run row5498Orientation.signs 8 0x321021b6b184b471b2717483b173b172))).map Grid.toRows)
private def box5498_14_gram83_run8 : Option (Grid 12) := box5498_14_gram83_run8Rows.map Grid.ofRows
private theorem box5498_14_gram83_run8_eq : (box5498_14_gram83_run0.bind (run row5498Orientation.signs 8 0x321021b6b184b471b2717483b173b172)) = box5498_14_gram83_run8 := by decide +kernel

private theorem box5498_14_gram83_run : box5498_14_gram81_right.bind (run row5498Orientation.signs 16 0x321021b6b184b471b2717483b173b172b16271324381b2867285b18281628632) = box5498_14_gram83_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x321021b6b184b471b2717483b173b172b16271324381b2867285b18281628632 box5498_14_gram83_run0_eq (box5498_14_gram83_run8_eq)

def box5498_14_gram83 : Tree 12 := .close 16 0x321021b6b184b471b2717483b173b172b16271324381b2867285b18281628632
private theorem box5498_14_gram83_checked : box5498_14_gram83.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram81_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram83_run (by decide +kernel)

def box5498_14_gram81 : Tree 12 := .split 19 0x3261723161302130603232616130213060323261613021306032326161302163603232612130 2 8 (-141622774436083) box5498_14_gram82 box5498_14_gram83
private theorem box5498_14_gram81_checked : box5498_14_gram81.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram81_run box5498_14_gram81_left_eq box5498_14_gram81_right_eq box5498_14_gram82_checked box5498_14_gram83_checked

private def box5498_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram80_right.bind (run row5498Orientation.signs 8 0x4031603243817231321081628632213032102130))).map Grid.toRows)
private def box5498_14_gram84_run0 : Option (Grid 12) := box5498_14_gram84_run0Rows.map Grid.ofRows
private theorem box5498_14_gram84_run0_eq : (box5498_14_gram80_right.bind (run row5498Orientation.signs 8 0x4031603243817231321081628632213032102130)) = box5498_14_gram84_run0 := by decide +kernel

private def box5498_14_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram84_run0.bind (run row5498Orientation.signs 2 0x40316032))).map Grid.toRows)
private def box5498_14_gram84_run8 : Option (Grid 12) := box5498_14_gram84_run8Rows.map Grid.ofRows
private theorem box5498_14_gram84_run8_eq : (box5498_14_gram84_run0.bind (run row5498Orientation.signs 2 0x40316032)) = box5498_14_gram84_run8 := by decide +kernel

private theorem box5498_14_gram84_run : box5498_14_gram80_right.bind (run row5498Orientation.signs 10 0x4031603243817231321081628632213032102130) = box5498_14_gram84_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x4031603243817231321081628632213032102130 box5498_14_gram84_run0_eq (box5498_14_gram84_run8_eq)

private def box5498_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram84_run8 0 0 2 8 (-141622774436083) false).map Grid.toRows)
private def box5498_14_gram84_left : Option (Grid 12) := box5498_14_gram84_leftRows.map Grid.ofRows
private theorem box5498_14_gram84_left_eq : splitChild? row5498Orientation.signs box5498_14_gram84_run8 0 0 2 8 (-141622774436083) false = box5498_14_gram84_left := by decide +kernel

private def box5498_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram84_run8 0 0 2 8 (-141622774436083) true).map Grid.toRows)
private def box5498_14_gram84_right : Option (Grid 12) := box5498_14_gram84_rightRows.map Grid.ofRows
private theorem box5498_14_gram84_right_eq : splitChild? row5498Orientation.signs box5498_14_gram84_run8 0 0 2 8 (-141622774436083) true = box5498_14_gram84_right := by decide +kernel

private def box5498_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram84_left.bind (run row5498Orientation.signs 8 0x543242b8538775434321b4704230748342835362b0624031432142b8b283658286324210))).map Grid.toRows)
private def box5498_14_gram85_run0 : Option (Grid 12) := box5498_14_gram85_run0Rows.map Grid.ofRows
private theorem box5498_14_gram85_run0_eq : (box5498_14_gram84_left.bind (run row5498Orientation.signs 8 0x543242b8538775434321b4704230748342835362b0624031432142b8b283658286324210)) = box5498_14_gram85_run0 := by decide +kernel

private def box5498_14_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram85_run0.bind (run row5498Orientation.signs 8 0x543242b8538775434321b4704230748342835362))).map Grid.toRows)
private def box5498_14_gram85_run8 : Option (Grid 12) := box5498_14_gram85_run8Rows.map Grid.ofRows
private theorem box5498_14_gram85_run8_eq : (box5498_14_gram85_run0.bind (run row5498Orientation.signs 8 0x543242b8538775434321b4704230748342835362)) = box5498_14_gram85_run8 := by decide +kernel

private def box5498_14_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram85_run8.bind (run row5498Orientation.signs 2 0x543242b8))).map Grid.toRows)
private def box5498_14_gram85_run16 : Option (Grid 12) := box5498_14_gram85_run16Rows.map Grid.ofRows
private theorem box5498_14_gram85_run16_eq : (box5498_14_gram85_run8.bind (run row5498Orientation.signs 2 0x543242b8)) = box5498_14_gram85_run16 := by decide +kernel

private theorem box5498_14_gram85_run : box5498_14_gram84_left.bind (run row5498Orientation.signs 18 0x543242b8538775434321b4704230748342835362b0624031432142b8b283658286324210) = box5498_14_gram85_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x543242b8538775434321b4704230748342835362b0624031432142b8b283658286324210 box5498_14_gram85_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x543242b8538775434321b4704230748342835362 box5498_14_gram85_run8_eq (box5498_14_gram85_run16_eq))

def box5498_14_gram85 : Tree 12 := .close 18 0x543242b8538775434321b4704230748342835362b0624031432142b8b283658286324210
private theorem box5498_14_gram85_checked : box5498_14_gram85.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram85_run (by decide +kernel)

private def box5498_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram84_right.bind (run row5498Orientation.signs 8 0x82414270213042b83287728575437243b4725342403143217480423074834283536280314031432142b8b28672858062863281324210))).map Grid.toRows)
private def box5498_14_gram86_run0 : Option (Grid 12) := box5498_14_gram86_run0Rows.map Grid.ofRows
private theorem box5498_14_gram86_run0_eq : (box5498_14_gram84_right.bind (run row5498Orientation.signs 8 0x82414270213042b83287728575437243b4725342403143217480423074834283536280314031432142b8b28672858062863281324210)) = box5498_14_gram86_run0 := by decide +kernel

private def box5498_14_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram86_run0.bind (run row5498Orientation.signs 8 0x82414270213042b83287728575437243b4725342403143217480423074834283536280314031))).map Grid.toRows)
private def box5498_14_gram86_run8 : Option (Grid 12) := box5498_14_gram86_run8Rows.map Grid.ofRows
private theorem box5498_14_gram86_run8_eq : (box5498_14_gram86_run0.bind (run row5498Orientation.signs 8 0x82414270213042b83287728575437243b4725342403143217480423074834283536280314031)) = box5498_14_gram86_run8 := by decide +kernel

private def box5498_14_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram86_run8.bind (run row5498Orientation.signs 8 0x82414270213042b83287728575437243b47253424031))).map Grid.toRows)
private def box5498_14_gram86_run16 : Option (Grid 12) := box5498_14_gram86_run16Rows.map Grid.ofRows
private theorem box5498_14_gram86_run16_eq : (box5498_14_gram86_run8.bind (run row5498Orientation.signs 8 0x82414270213042b83287728575437243b47253424031)) = box5498_14_gram86_run16 := by decide +kernel

private def box5498_14_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram86_run16.bind (run row5498Orientation.signs 3 0x824142702130))).map Grid.toRows)
private def box5498_14_gram86_run24 : Option (Grid 12) := box5498_14_gram86_run24Rows.map Grid.ofRows
private theorem box5498_14_gram86_run24_eq : (box5498_14_gram86_run16.bind (run row5498Orientation.signs 3 0x824142702130)) = box5498_14_gram86_run24 := by decide +kernel

private theorem box5498_14_gram86_run : box5498_14_gram84_right.bind (run row5498Orientation.signs 27 0x82414270213042b83287728575437243b4725342403143217480423074834283536280314031432142b8b28672858062863281324210) = box5498_14_gram86_run24 :=
  run_from_eq row5498Orientation.signs 8 19 0x82414270213042b83287728575437243b4725342403143217480423074834283536280314031432142b8b28672858062863281324210 box5498_14_gram86_run0_eq (run_from_eq row5498Orientation.signs 8 11 0x82414270213042b83287728575437243b4725342403143217480423074834283536280314031 box5498_14_gram86_run8_eq (run_from_eq row5498Orientation.signs 8 3 0x82414270213042b83287728575437243b47253424031 box5498_14_gram86_run16_eq (box5498_14_gram86_run24_eq)))

def box5498_14_gram86 : Tree 12 := .close 27 0x82414270213042b83287728575437243b4725342403143217480423074834283536280314031432142b8b28672858062863281324210
private theorem box5498_14_gram86_checked : box5498_14_gram86.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram86_run (by decide +kernel)

def box5498_14_gram84 : Tree 12 := .split 10 0x4031603243817231321081628632213032102130 2 8 (-141622774436083) box5498_14_gram85 box5498_14_gram86
private theorem box5498_14_gram84_checked : box5498_14_gram84.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram84_run box5498_14_gram84_left_eq box5498_14_gram84_right_eq box5498_14_gram85_checked box5498_14_gram86_checked

def box5498_14_gram80 : Tree 12 := .split 2 0x53877183 2 3 (87413832829098) box5498_14_gram81 box5498_14_gram84
private theorem box5498_14_gram80_checked : box5498_14_gram80.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram80_run box5498_14_gram80_left_eq box5498_14_gram80_right_eq box5498_14_gram81_checked box5498_14_gram84_checked

private def box5498_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram79_right.bind (run row5498Orientation.signs 8 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480b47053a7a38743875386a8b386b376b380b361736582b062748143817261863180314031b387a3874387b28371838163))).map Grid.toRows)
private def box5498_14_gram87_run0 : Option (Grid 12) := box5498_14_gram87_run0Rows.map Grid.ofRows
private theorem box5498_14_gram87_run0_eq : (box5498_14_gram79_right.bind (run row5498Orientation.signs 8 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480b47053a7a38743875386a8b386b376b380b361736582b062748143817261863180314031b387a3874387b28371838163)) = box5498_14_gram87_run0 := by decide +kernel

private def box5498_14_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram87_run0.bind (run row5498Orientation.signs 8 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480b47053a7a38743875386a8b386b376b380b361736582b0627481438172618631))).map Grid.toRows)
private def box5498_14_gram87_run8 : Option (Grid 12) := box5498_14_gram87_run8Rows.map Grid.ofRows
private theorem box5498_14_gram87_run8_eq : (box5498_14_gram87_run0.bind (run row5498Orientation.signs 8 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480b47053a7a38743875386a8b386b376b380b361736582b0627481438172618631)) = box5498_14_gram87_run8 := by decide +kernel

private def box5498_14_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram87_run8.bind (run row5498Orientation.signs 8 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480b47053a7a38743875386a8b386b376b3))).map Grid.toRows)
private def box5498_14_gram87_run16 : Option (Grid 12) := box5498_14_gram87_run16Rows.map Grid.ofRows
private theorem box5498_14_gram87_run16_eq : (box5498_14_gram87_run8.bind (run row5498Orientation.signs 8 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480b47053a7a38743875386a8b386b376b3)) = box5498_14_gram87_run16 := by decide +kernel

private def box5498_14_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram87_run16.bind (run row5498Orientation.signs 8 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480))).map Grid.toRows)
private def box5498_14_gram87_run24 : Option (Grid 12) := box5498_14_gram87_run24Rows.map Grid.ofRows
private theorem box5498_14_gram87_run24_eq : (box5498_14_gram87_run16.bind (run row5498Orientation.signs 8 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480)) = box5498_14_gram87_run24 := by decide +kernel

private def box5498_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram87_run24.bind (run row5498Orientation.signs 8 0x1073704340727142704242714031742143217480324021304320421042b840b7))).map Grid.toRows)
private def box5498_14_gram87_run32 : Option (Grid 12) := box5498_14_gram87_run32Rows.map Grid.ofRows
private theorem box5498_14_gram87_run32_eq : (box5498_14_gram87_run24.bind (run row5498Orientation.signs 8 0x1073704340727142704242714031742143217480324021304320421042b840b7)) = box5498_14_gram87_run32 := by decide +kernel

private def box5498_14_gram87_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram87_run32.bind (run row5498Orientation.signs 8 0x10737043407271427042427140317421))).map Grid.toRows)
private def box5498_14_gram87_run40 : Option (Grid 12) := box5498_14_gram87_run40Rows.map Grid.ofRows
private theorem box5498_14_gram87_run40_eq : (box5498_14_gram87_run32.bind (run row5498Orientation.signs 8 0x10737043407271427042427140317421)) = box5498_14_gram87_run40 := by decide +kernel

private theorem box5498_14_gram87_run : box5498_14_gram79_right.bind (run row5498Orientation.signs 48 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480b47053a7a38743875386a8b386b376b380b361736582b062748143817261863180314031b387a3874387b28371838163) = box5498_14_gram87_run40 :=
  run_from_eq row5498Orientation.signs 8 40 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480b47053a7a38743875386a8b386b376b380b361736582b062748143817261863180314031b387a3874387b28371838163 box5498_14_gram87_run0_eq (run_from_eq row5498Orientation.signs 8 32 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480b47053a7a38743875386a8b386b376b380b361736582b0627481438172618631 box5498_14_gram87_run8_eq (run_from_eq row5498Orientation.signs 8 24 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480b47053a7a38743875386a8b386b376b3 box5498_14_gram87_run16_eq (run_from_eq row5498Orientation.signs 8 16 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480 box5498_14_gram87_run24_eq (run_from_eq row5498Orientation.signs 8 8 0x1073704340727142704242714031742143217480324021304320421042b840b7 box5498_14_gram87_run32_eq (box5498_14_gram87_run40_eq)))))

def box5498_14_gram87 : Tree 12 := .close 48 0x1073704340727142704242714031742143217480324021304320421042b840b743877285b28371637543326140317480b47053a7a38743875386a8b386b376b380b361736582b062748143817261863180314031b387a3874387b28371838163
private theorem box5498_14_gram87_checked : box5498_14_gram87.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram87_run (by decide +kernel)

def box5498_14_gram79 : Tree 12 := .split 0 0x0 3 8 (158531125408841) box5498_14_gram80 box5498_14_gram87
private theorem box5498_14_gram79_checked : box5498_14_gram79.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram79_run box5498_14_gram79_left_eq box5498_14_gram79_right_eq box5498_14_gram80_checked box5498_14_gram87_checked

def box5498_14_gram63 : Tree 12 := .split 0 0x0 2 8 (-164191656871557) box5498_14_gram64 box5498_14_gram79
theorem box5498_14_gram63_checked : box5498_14_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram63_run box5498_14_gram63_left_eq box5498_14_gram63_right_eq box5498_14_gram64_checked box5498_14_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
