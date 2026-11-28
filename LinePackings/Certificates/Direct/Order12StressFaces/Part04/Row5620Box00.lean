module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5620_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box5620_0_start : Option (Grid 12) := box5620_0_startRows.map Grid.ofRows
private theorem box5620_0_start_eq : (some (angleStart row5620Pattern row5620Cuts (203787883138514, 204157319045446))) = box5620_0_start := by decide +kernel

private def box5620_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_start.bind (run row5620Orientation.signs 8 0x326121303210326121303261213032102130321072a5a295748332612130))).map Grid.toRows)
private def box5620_0_gram0_run0 : Option (Grid 12) := box5620_0_gram0_run0Rows.map Grid.ofRows
private theorem box5620_0_gram0_run0_eq : (box5620_0_start.bind (run row5620Orientation.signs 8 0x326121303210326121303261213032102130321072a5a295748332612130)) = box5620_0_gram0_run0 := by decide +kernel

private def box5620_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram0_run0.bind (run row5620Orientation.signs 7 0x3261213032103261213032612130))).map Grid.toRows)
private def box5620_0_gram0_run8 : Option (Grid 12) := box5620_0_gram0_run8Rows.map Grid.ofRows
private theorem box5620_0_gram0_run8_eq : (box5620_0_gram0_run0.bind (run row5620Orientation.signs 7 0x3261213032103261213032612130)) = box5620_0_gram0_run8 := by decide +kernel

private theorem box5620_0_gram0_run : box5620_0_start.bind (run row5620Orientation.signs 15 0x326121303210326121303261213032102130321072a5a295748332612130) = box5620_0_gram0_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x326121303210326121303261213032102130321072a5a295748332612130 box5620_0_gram0_run0_eq (box5620_0_gram0_run8_eq)

private def box5620_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram0_run8 0 0 7 9 (-108883598559678) false).map Grid.toRows)
private def box5620_0_gram0_left : Option (Grid 12) := box5620_0_gram0_leftRows.map Grid.ofRows
private theorem box5620_0_gram0_left_eq : splitChild? row5620Orientation.signs box5620_0_gram0_run8 0 0 7 9 (-108883598559678) false = box5620_0_gram0_left := by decide +kernel

private def box5620_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram0_run8 0 0 7 9 (-108883598559678) true).map Grid.toRows)
private def box5620_0_gram0_right : Option (Grid 12) := box5620_0_gram0_rightRows.map Grid.ofRows
private theorem box5620_0_gram0_right_eq : splitChild? row5620Orientation.signs box5620_0_gram0_run8 0 0 7 9 (-108883598559678) true = box5620_0_gram0_right := by decide +kernel

private def box5620_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram0_left.bind (run row5620Orientation.signs 8 0x506260323210213032103261723021303210326121303210326121303210))).map Grid.toRows)
private def box5620_0_gram1_run0 : Option (Grid 12) := box5620_0_gram1_run0Rows.map Grid.ofRows
private theorem box5620_0_gram1_run0_eq : (box5620_0_gram0_left.bind (run row5620Orientation.signs 8 0x506260323210213032103261723021303210326121303210326121303210)) = box5620_0_gram1_run0 := by decide +kernel

private def box5620_0_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram1_run0.bind (run row5620Orientation.signs 7 0x5062603232102130321032617230))).map Grid.toRows)
private def box5620_0_gram1_run8 : Option (Grid 12) := box5620_0_gram1_run8Rows.map Grid.ofRows
private theorem box5620_0_gram1_run8_eq : (box5620_0_gram1_run0.bind (run row5620Orientation.signs 7 0x5062603232102130321032617230)) = box5620_0_gram1_run8 := by decide +kernel

private theorem box5620_0_gram1_run : box5620_0_gram0_left.bind (run row5620Orientation.signs 15 0x506260323210213032103261723021303210326121303210326121303210) = box5620_0_gram1_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x506260323210213032103261723021303210326121303210326121303210 box5620_0_gram1_run0_eq (box5620_0_gram1_run8_eq)

private def box5620_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram1_run8 0 0 1 9 (104174294742136) false).map Grid.toRows)
private def box5620_0_gram1_left : Option (Grid 12) := box5620_0_gram1_leftRows.map Grid.ofRows
private theorem box5620_0_gram1_left_eq : splitChild? row5620Orientation.signs box5620_0_gram1_run8 0 0 1 9 (104174294742136) false = box5620_0_gram1_left := by decide +kernel

private def box5620_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram1_run8 0 0 1 9 (104174294742136) true).map Grid.toRows)
private def box5620_0_gram1_right : Option (Grid 12) := box5620_0_gram1_rightRows.map Grid.ofRows
private theorem box5620_0_gram1_right_eq : splitChild? row5620Orientation.signs box5620_0_gram1_run8 0 0 1 9 (104174294742136) true = box5620_0_gram1_right := by decide +kernel

private def box5620_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram1_left.bind (run row5620Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5620_0_gram2_run0 : Option (Grid 12) := box5620_0_gram2_run0Rows.map Grid.ofRows
private theorem box5620_0_gram2_run0_eq : (box5620_0_gram1_left.bind (run row5620Orientation.signs 1 0x9321)) = box5620_0_gram2_run0 := by decide +kernel

private theorem box5620_0_gram2_run : box5620_0_gram1_left.bind (run row5620Orientation.signs 1 0x9321) = box5620_0_gram2_run0 :=
  box5620_0_gram2_run0_eq

private def box5620_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram2_run0 0 0 3 9 (-131604161701542) false).map Grid.toRows)
private def box5620_0_gram2_left : Option (Grid 12) := box5620_0_gram2_leftRows.map Grid.ofRows
private theorem box5620_0_gram2_left_eq : splitChild? row5620Orientation.signs box5620_0_gram2_run0 0 0 3 9 (-131604161701542) false = box5620_0_gram2_left := by decide +kernel

private def box5620_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram2_run0 0 0 3 9 (-131604161701542) true).map Grid.toRows)
private def box5620_0_gram2_right : Option (Grid 12) := box5620_0_gram2_rightRows.map Grid.ofRows
private theorem box5620_0_gram2_right_eq : splitChild? row5620Orientation.signs box5620_0_gram2_run0 0 0 3 9 (-131604161701542) true = box5620_0_gram2_right := by decide +kernel

private def box5620_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
private def box5620_0_gram3_run0 : Option (Grid 12) := box5620_0_gram3_run0Rows.map Grid.ofRows
private theorem box5620_0_gram3_run0_eq : (box5620_0_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_0_gram3_run0 := by decide +kernel

private theorem box5620_0_gram3_run : box5620_0_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_0_gram3_run0 :=
  box5620_0_gram3_run0_eq

private def box5620_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram3_run0 0 0 7 9 (-156520458802562) false).map Grid.toRows)
private def box5620_0_gram3_left : Option (Grid 12) := box5620_0_gram3_leftRows.map Grid.ofRows
private theorem box5620_0_gram3_left_eq : splitChild? row5620Orientation.signs box5620_0_gram3_run0 0 0 7 9 (-156520458802562) false = box5620_0_gram3_left := by decide +kernel

private def box5620_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram3_run0 0 0 7 9 (-156520458802562) true).map Grid.toRows)
private def box5620_0_gram3_right : Option (Grid 12) := box5620_0_gram3_rightRows.map Grid.ofRows
private theorem box5620_0_gram3_right_eq : splitChild? row5620Orientation.signs box5620_0_gram3_run0 0 0 7 9 (-156520458802562) true = box5620_0_gram3_right := by decide +kernel

private def box5620_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram3_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_0_gram4_run0 : Option (Grid 12) := box5620_0_gram4_run0Rows.map Grid.ofRows
private theorem box5620_0_gram4_run0_eq : (box5620_0_gram3_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_0_gram4_run0 := by decide +kernel

private theorem box5620_0_gram4_run : box5620_0_gram3_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_0_gram4_run0 :=
  box5620_0_gram4_run0_eq

private def box5620_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram4_run0 0 0 1 9 (58892086408023) false).map Grid.toRows)
private def box5620_0_gram4_left : Option (Grid 12) := box5620_0_gram4_leftRows.map Grid.ofRows
private theorem box5620_0_gram4_left_eq : splitChild? row5620Orientation.signs box5620_0_gram4_run0 0 0 1 9 (58892086408023) false = box5620_0_gram4_left := by decide +kernel

private def box5620_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram4_run0 0 0 1 9 (58892086408023) true).map Grid.toRows)
private def box5620_0_gram4_right : Option (Grid 12) := box5620_0_gram4_rightRows.map Grid.ofRows
private theorem box5620_0_gram4_right_eq : splitChild? row5620Orientation.signs box5620_0_gram4_run0 0 0 1 9 (58892086408023) true = box5620_0_gram4_right := by decide +kernel

private def box5620_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram4_left.bind (run row5620Orientation.signs 4 0x7231719272a99261))).map Grid.toRows)
private def box5620_0_gram5_run0 : Option (Grid 12) := box5620_0_gram5_run0Rows.map Grid.ofRows
private theorem box5620_0_gram5_run0_eq : (box5620_0_gram4_left.bind (run row5620Orientation.signs 4 0x7231719272a99261)) = box5620_0_gram5_run0 := by decide +kernel

private theorem box5620_0_gram5_run : box5620_0_gram4_left.bind (run row5620Orientation.signs 4 0x7231719272a99261) = box5620_0_gram5_run0 :=
  box5620_0_gram5_run0_eq

private def box5620_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram5_run0 0 0 3 9 (-167880740373494) false).map Grid.toRows)
private def box5620_0_gram5_left : Option (Grid 12) := box5620_0_gram5_leftRows.map Grid.ofRows
private theorem box5620_0_gram5_left_eq : splitChild? row5620Orientation.signs box5620_0_gram5_run0 0 0 3 9 (-167880740373494) false = box5620_0_gram5_left := by decide +kernel

private def box5620_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram5_run0 0 0 3 9 (-167880740373494) true).map Grid.toRows)
private def box5620_0_gram5_right : Option (Grid 12) := box5620_0_gram5_rightRows.map Grid.ofRows
private theorem box5620_0_gram5_right_eq : splitChild? row5620Orientation.signs box5620_0_gram5_run0 0 0 3 9 (-167880740373494) true = box5620_0_gram5_right := by decide +kernel

private def box5620_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram5_left.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490a19072a9a29595a2a0929072a2914290a190762072a9a295a06395a2a09290724031a697a29776937293a19390634391))).map Grid.toRows)
private def box5620_0_gram6_run0 : Option (Grid 12) := box5620_0_gram6_run0Rows.map Grid.ofRows
private theorem box5620_0_gram6_run0_eq : (box5620_0_gram5_left.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490a19072a9a29595a2a0929072a2914290a190762072a9a295a06395a2a09290724031a697a29776937293a19390634391)) = box5620_0_gram6_run0 := by decide +kernel

private def box5620_0_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run0.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490a19072a9a29595a2a0929072a2914290a190762072a9a295a06395a2a0929072))).map Grid.toRows)
private def box5620_0_gram6_run8 : Option (Grid 12) := box5620_0_gram6_run8Rows.map Grid.ofRows
private theorem box5620_0_gram6_run8_eq : (box5620_0_gram6_run0.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490a19072a9a29595a2a0929072a2914290a190762072a9a295a06395a2a0929072)) = box5620_0_gram6_run8 := by decide +kernel

private def box5620_0_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run8.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490a19072a9a29595a2a0929072a2914290))).map Grid.toRows)
private def box5620_0_gram6_run16 : Option (Grid 12) := box5620_0_gram6_run16Rows.map Grid.ofRows
private theorem box5620_0_gram6_run16_eq : (box5620_0_gram6_run8.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490a19072a9a29595a2a0929072a2914290)) = box5620_0_gram6_run16 := by decide +kernel

private def box5620_0_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run16.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490))).map Grid.toRows)
private def box5620_0_gram6_run24 : Option (Grid 12) := box5620_0_gram6_run24Rows.map Grid.ofRows
private theorem box5620_0_gram6_run24_eq : (box5620_0_gram6_run16.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490)) = box5620_0_gram6_run24 := by decide +kernel

private def box5620_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run24.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a19021904270))).map Grid.toRows)
private def box5620_0_gram6_run32 : Option (Grid 12) := box5620_0_gram6_run32Rows.map Grid.ofRows
private theorem box5620_0_gram6_run32_eq : (box5620_0_gram6_run24.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a19021904270)) = box5620_0_gram6_run32 := by decide +kernel

private def box5620_0_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run32.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a0929072))).map Grid.toRows)
private def box5620_0_gram6_run40 : Option (Grid 12) := box5620_0_gram6_run40Rows.map Grid.ofRows
private theorem box5620_0_gram6_run40_eq : (box5620_0_gram6_run32.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a0929072)) = box5620_0_gram6_run40 := by decide +kernel

private def box5620_0_gram6_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run40.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a9))).map Grid.toRows)
private def box5620_0_gram6_run48 : Option (Grid 12) := box5620_0_gram6_run48Rows.map Grid.ofRows
private theorem box5620_0_gram6_run48_eq : (box5620_0_gram6_run40.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a9)) = box5620_0_gram6_run48 := by decide +kernel

private def box5620_0_gram6_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run48.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291))).map Grid.toRows)
private def box5620_0_gram6_run56 : Option (Grid 12) := box5620_0_gram6_run56Rows.map Grid.ofRows
private theorem box5620_0_gram6_run56_eq : (box5620_0_gram6_run48.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291)) = box5620_0_gram6_run56 := by decide +kernel

private def box5620_0_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run56.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9))).map Grid.toRows)
private def box5620_0_gram6_run64 : Option (Grid 12) := box5620_0_gram6_run64Rows.map Grid.ofRows
private theorem box5620_0_gram6_run64_eq : (box5620_0_gram6_run56.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9)) = box5620_0_gram6_run64 := by decide +kernel

private def box5620_0_gram6_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run64.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291))).map Grid.toRows)
private def box5620_0_gram6_run72 : Option (Grid 12) := box5620_0_gram6_run72Rows.map Grid.ofRows
private theorem box5620_0_gram6_run72_eq : (box5620_0_gram6_run64.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291)) = box5620_0_gram6_run72 := by decide +kernel

private def box5620_0_gram6_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run72.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295))).map Grid.toRows)
private def box5620_0_gram6_run80 : Option (Grid 12) := box5620_0_gram6_run80Rows.map Grid.ofRows
private theorem box5620_0_gram6_run80_eq : (box5620_0_gram6_run72.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295)) = box5620_0_gram6_run80 := by decide +kernel

private def box5620_0_gram6_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run80.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031))).map Grid.toRows)
private def box5620_0_gram6_run88 : Option (Grid 12) := box5620_0_gram6_run88Rows.map Grid.ofRows
private theorem box5620_0_gram6_run88_eq : (box5620_0_gram6_run80.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031)) = box5620_0_gram6_run88 := by decide +kernel

private def box5620_0_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run88.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a19340939043))).map Grid.toRows)
private def box5620_0_gram6_run96 : Option (Grid 12) := box5620_0_gram6_run96Rows.map Grid.ofRows
private theorem box5620_0_gram6_run96_eq : (box5620_0_gram6_run88.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a19340939043)) = box5620_0_gram6_run96 := by decide +kernel

private def box5620_0_gram6_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run96.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190))).map Grid.toRows)
private def box5620_0_gram6_run104 : Option (Grid 12) := box5620_0_gram6_run104Rows.map Grid.ofRows
private theorem box5620_0_gram6_run104_eq : (box5620_0_gram6_run96.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190)) = box5620_0_gram6_run104 := by decide +kernel

private def box5620_0_gram6_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run104.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a29372))).map Grid.toRows)
private def box5620_0_gram6_run112 : Option (Grid 12) := box5620_0_gram6_run112Rows.map Grid.ofRows
private theorem box5620_0_gram6_run112_eq : (box5620_0_gram6_run104.bind (run row5620Orientation.signs 8 0x7162713272903290219072a93296a2957693927391637143904395a29372)) = box5620_0_gram6_run112 := by decide +kernel

private def box5620_0_gram6_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram6_run112.bind (run row5620Orientation.signs 7 0x7162713272903290219072a93296))).map Grid.toRows)
private def box5620_0_gram6_run120 : Option (Grid 12) := box5620_0_gram6_run120Rows.map Grid.ofRows
private theorem box5620_0_gram6_run120_eq : (box5620_0_gram6_run112.bind (run row5620Orientation.signs 7 0x7162713272903290219072a93296)) = box5620_0_gram6_run120 := by decide +kernel

private theorem box5620_0_gram6_run : box5620_0_gram5_left.bind (run row5620Orientation.signs 127 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490a19072a9a29595a2a0929072a2914290a190762072a9a295a06395a2a09290724031a697a29776937293a19390634391) = box5620_0_gram6_run120 :=
  run_from_eq row5620Orientation.signs 8 119 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490a19072a9a29595a2a0929072a2914290a190762072a9a295a06395a2a09290724031a697a29776937293a19390634391 box5620_0_gram6_run0_eq (run_from_eq row5620Orientation.signs 8 111 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490a19072a9a29595a2a0929072a2914290a190762072a9a295a06395a2a0929072 box5620_0_gram6_run8_eq (run_from_eq row5620Orientation.signs 8 103 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490a19072a9a29595a2a0929072a2914290 box5620_0_gram6_run16_eq (run_from_eq row5620Orientation.signs 8 95 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490 box5620_0_gram6_run24_eq (run_from_eq row5620Orientation.signs 8 87 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a19021904270 box5620_0_gram6_run32_eq (run_from_eq row5620Orientation.signs 8 79 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a0929072 box5620_0_gram6_run40_eq (run_from_eq row5620Orientation.signs 8 71 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a9 box5620_0_gram6_run48_eq (run_from_eq row5620Orientation.signs 8 63 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291 box5620_0_gram6_run56_eq (run_from_eq row5620Orientation.signs 8 55 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9 box5620_0_gram6_run64_eq (run_from_eq row5620Orientation.signs 8 47 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291 box5620_0_gram6_run72_eq (run_from_eq row5620Orientation.signs 8 39 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295 box5620_0_gram6_run80_eq (run_from_eq row5620Orientation.signs 8 31 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031 box5620_0_gram6_run88_eq (run_from_eq row5620Orientation.signs 8 23 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a19340939043 box5620_0_gram6_run96_eq (run_from_eq row5620Orientation.signs 8 15 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190 box5620_0_gram6_run104_eq (run_from_eq row5620Orientation.signs 8 7 0x7162713272903290219072a93296a2957693927391637143904395a29372 box5620_0_gram6_run112_eq (box5620_0_gram6_run120_eq)))))))))))))))

def box5620_0_gram6 : Tree 12 := .close 127 0x7162713272903290219072a93296a2957693927391637143904395a293729072a291926132614031749072902190321043a972a9a295a493a1934093904395a2a49293729072a291926132614031729021904270321043a972a9a396a295906395a2a49290726032a691a2914291926132617490a19021904270321072a9a697a295906395a2a09290726032a291926132614031a19021907620321043a972a9a396a295906395a2a492a09290726032a291429192613261a1902190427072a9a697a29595a2a0929072a2917490a19072a9a29595a2a0929072a2914290a190762072a9a295a06395a2a09290724031a697a29776937293a19390634391
private theorem box5620_0_gram6_checked : box5620_0_gram6.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box5620_0_gram6_run (by decide +kernel)

private def box5620_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram5_right.bind (run row5620Orientation.signs 4 0xa29595a2a2977293))).map Grid.toRows)
private def box5620_0_gram7_run0 : Option (Grid 12) := box5620_0_gram7_run0Rows.map Grid.ofRows
private theorem box5620_0_gram7_run0_eq : (box5620_0_gram5_right.bind (run row5620Orientation.signs 4 0xa29595a2a2977293)) = box5620_0_gram7_run0 := by decide +kernel

private theorem box5620_0_gram7_run : box5620_0_gram5_right.bind (run row5620Orientation.signs 4 0xa29595a2a2977293) = box5620_0_gram7_run0 :=
  box5620_0_gram7_run0_eq

private def box5620_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram7_run0 0 0 7 9 (-180338888924004) false).map Grid.toRows)
private def box5620_0_gram7_left : Option (Grid 12) := box5620_0_gram7_leftRows.map Grid.ofRows
private theorem box5620_0_gram7_left_eq : splitChild? row5620Orientation.signs box5620_0_gram7_run0 0 0 7 9 (-180338888924004) false = box5620_0_gram7_left := by decide +kernel

private def box5620_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram7_run0 0 0 7 9 (-180338888924004) true).map Grid.toRows)
private def box5620_0_gram7_right : Option (Grid 12) := box5620_0_gram7_rightRows.map Grid.ofRows
private theorem box5620_0_gram7_right_eq : splitChild? row5620Orientation.signs box5620_0_gram7_run0 0 0 7 9 (-180338888924004) true = box5620_0_gram7_right := by decide +kernel

private def box5620_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram7_left.bind (run row5620Orientation.signs 6 0x93729261213072a932a9a397))).map Grid.toRows)
private def box5620_0_gram8_run0 : Option (Grid 12) := box5620_0_gram8_run0Rows.map Grid.ofRows
private theorem box5620_0_gram8_run0_eq : (box5620_0_gram7_left.bind (run row5620Orientation.signs 6 0x93729261213072a932a9a397)) = box5620_0_gram8_run0 := by decide +kernel

private theorem box5620_0_gram8_run : box5620_0_gram7_left.bind (run row5620Orientation.signs 6 0x93729261213072a932a9a397) = box5620_0_gram8_run0 :=
  box5620_0_gram8_run0_eq

def box5620_0_gram8 : Tree 12 := .close 6 0x93729261213072a932a9a397
private theorem box5620_0_gram8_checked : box5620_0_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box5620_0_gram8_run (by decide +kernel)

private def box5620_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram7_right.bind (run row5620Orientation.signs 8 0x32a992a7a397a297a2957293927395a293729261213072a9a2973297))).map Grid.toRows)
private def box5620_0_gram9_run0 : Option (Grid 12) := box5620_0_gram9_run0Rows.map Grid.ofRows
private theorem box5620_0_gram9_run0_eq : (box5620_0_gram7_right.bind (run row5620Orientation.signs 8 0x32a992a7a397a297a2957293927395a293729261213072a9a2973297)) = box5620_0_gram9_run0 := by decide +kernel

private def box5620_0_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram9_run0.bind (run row5620Orientation.signs 6 0x32a992a7a397a297a2957293))).map Grid.toRows)
private def box5620_0_gram9_run8 : Option (Grid 12) := box5620_0_gram9_run8Rows.map Grid.ofRows
private theorem box5620_0_gram9_run8_eq : (box5620_0_gram9_run0.bind (run row5620Orientation.signs 6 0x32a992a7a397a297a2957293)) = box5620_0_gram9_run8 := by decide +kernel

private theorem box5620_0_gram9_run : box5620_0_gram7_right.bind (run row5620Orientation.signs 14 0x32a992a7a397a297a2957293927395a293729261213072a9a2973297) = box5620_0_gram9_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x32a992a7a397a297a2957293927395a293729261213072a9a2973297 box5620_0_gram9_run0_eq (box5620_0_gram9_run8_eq)

def box5620_0_gram9 : Tree 12 := .close 14 0x32a992a7a397a297a2957293927395a293729261213072a9a2973297
private theorem box5620_0_gram9_checked : box5620_0_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box5620_0_gram9_run (by decide +kernel)

def box5620_0_gram7 : Tree 12 := .split 4 0xa29595a2a2977293 7 9 (-180338888924004) box5620_0_gram8 box5620_0_gram9
private theorem box5620_0_gram7_checked : box5620_0_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_0_gram7_run box5620_0_gram7_left_eq box5620_0_gram7_right_eq box5620_0_gram8_checked box5620_0_gram9_checked

def box5620_0_gram5 : Tree 12 := .split 4 0x7231719272a99261 3 9 (-167880740373494) box5620_0_gram6 box5620_0_gram7
private theorem box5620_0_gram5_checked : box5620_0_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_0_gram5_run box5620_0_gram5_left_eq box5620_0_gram5_right_eq box5620_0_gram6_checked box5620_0_gram7_checked

private def box5620_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram4_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194))).map Grid.toRows)
private def box5620_0_gram10_run0 : Option (Grid 12) := box5620_0_gram10_run0Rows.map Grid.ofRows
private theorem box5620_0_gram10_run0_eq : (box5620_0_gram4_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194)) = box5620_0_gram10_run0 := by decide +kernel

private theorem box5620_0_gram10_run : box5620_0_gram4_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194) = box5620_0_gram10_run0 :=
  box5620_0_gram10_run0_eq

def box5620_0_gram10 : Tree 12 := .close 6 0x321021868194829198218194
private theorem box5620_0_gram10_checked : box5620_0_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box5620_0_gram10_run (by decide +kernel)

def box5620_0_gram4 : Tree 12 := .split 1 0xa397 1 9 (58892086408023) box5620_0_gram5 box5620_0_gram10
private theorem box5620_0_gram4_checked : box5620_0_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_0_gram4_run box5620_0_gram4_left_eq box5620_0_gram4_right_eq box5620_0_gram5_checked box5620_0_gram10_checked

private theorem box5620_0_gram11_run : box5620_0_gram3_right.bind (run row5620Orientation.signs 0 0x0) = box5620_0_gram3_right :=
  run_from_zero row5620Orientation.signs 0 box5620_0_gram3_right

private def box5620_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram3_right 0 0 1 9 (58892086408023) false).map Grid.toRows)
private def box5620_0_gram11_left : Option (Grid 12) := box5620_0_gram11_leftRows.map Grid.ofRows
private theorem box5620_0_gram11_left_eq : splitChild? row5620Orientation.signs box5620_0_gram3_right 0 0 1 9 (58892086408023) false = box5620_0_gram11_left := by decide +kernel

private def box5620_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram3_right 0 0 1 9 (58892086408023) true).map Grid.toRows)
private def box5620_0_gram11_right : Option (Grid 12) := box5620_0_gram11_rightRows.map Grid.ofRows
private theorem box5620_0_gram11_right_eq : splitChild? row5620Orientation.signs box5620_0_gram3_right 0 0 1 9 (58892086408023) true = box5620_0_gram11_right := by decide +kernel

private def box5620_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram11_left.bind (run row5620Orientation.signs 3 0x719272a99261))).map Grid.toRows)
private def box5620_0_gram12_run0 : Option (Grid 12) := box5620_0_gram12_run0Rows.map Grid.ofRows
private theorem box5620_0_gram12_run0_eq : (box5620_0_gram11_left.bind (run row5620Orientation.signs 3 0x719272a99261)) = box5620_0_gram12_run0 := by decide +kernel

private theorem box5620_0_gram12_run : box5620_0_gram11_left.bind (run row5620Orientation.signs 3 0x719272a99261) = box5620_0_gram12_run0 :=
  box5620_0_gram12_run0_eq

private def box5620_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram12_run0 0 0 3 9 (-167880740373494) false).map Grid.toRows)
private def box5620_0_gram12_left : Option (Grid 12) := box5620_0_gram12_leftRows.map Grid.ofRows
private theorem box5620_0_gram12_left_eq : splitChild? row5620Orientation.signs box5620_0_gram12_run0 0 0 3 9 (-167880740373494) false = box5620_0_gram12_left := by decide +kernel

private def box5620_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram12_run0 0 0 3 9 (-167880740373494) true).map Grid.toRows)
private def box5620_0_gram12_right : Option (Grid 12) := box5620_0_gram12_rightRows.map Grid.ofRows
private theorem box5620_0_gram12_right_eq : splitChild? row5620Orientation.signs box5620_0_gram12_run0 0 0 3 9 (-167880740373494) true = box5620_0_gram12_right := by decide +kernel

private def box5620_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram12_left.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072a691a291a19072a9a176a295a17395a27192a0929072926172a9a29791737163a06392617290a697a397769391739063))).map Grid.toRows)
private def box5620_0_gram13_run0 : Option (Grid 12) := box5620_0_gram13_run0Rows.map Grid.ofRows
private theorem box5620_0_gram13_run0_eq : (box5620_0_gram12_left.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072a691a291a19072a9a176a295a17395a27192a0929072926172a9a29791737163a06392617290a697a397769391739063)) = box5620_0_gram13_run0 := by decide +kernel

private def box5620_0_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram13_run0.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072a691a291a19072a9a176a295a17395a27192a0929072926172a9a29791737163))).map Grid.toRows)
private def box5620_0_gram13_run8 : Option (Grid 12) := box5620_0_gram13_run8Rows.map Grid.ofRows
private theorem box5620_0_gram13_run8_eq : (box5620_0_gram13_run0.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072a691a291a19072a9a176a295a17395a27192a0929072926172a9a29791737163)) = box5620_0_gram13_run8 := by decide +kernel

private def box5620_0_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram13_run8.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072a691a291a19072a9a176a295a17395a2))).map Grid.toRows)
private def box5620_0_gram13_run16 : Option (Grid 12) := box5620_0_gram13_run16Rows.map Grid.ofRows
private theorem box5620_0_gram13_run16_eq : (box5620_0_gram13_run8.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072a691a291a19072a9a176a295a17395a2)) = box5620_0_gram13_run16 := by decide +kernel

private def box5620_0_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram13_run16.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072))).map Grid.toRows)
private def box5620_0_gram13_run24 : Option (Grid 12) := box5620_0_gram13_run24Rows.map Grid.ofRows
private theorem box5620_0_gram13_run24_eq : (box5620_0_gram13_run16.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072)) = box5620_0_gram13_run24 := by decide +kernel

private def box5620_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram13_run24.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a0929072a291a0919261))).map Grid.toRows)
private def box5620_0_gram13_run32 : Option (Grid 12) := box5620_0_gram13_run32Rows.map Grid.ofRows
private theorem box5620_0_gram13_run32_eq : (box5620_0_gram13_run24.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a0929072a291a0919261)) = box5620_0_gram13_run32 := by decide +kernel

private def box5620_0_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram13_run32.bind (run row5620Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5620_0_gram13_run40 : Option (Grid 12) := box5620_0_gram13_run40Rows.map Grid.ofRows
private theorem box5620_0_gram13_run40_eq : (box5620_0_gram13_run32.bind (run row5620Orientation.signs 2 0x72a5a295)) = box5620_0_gram13_run40 := by decide +kernel

private theorem box5620_0_gram13_run : box5620_0_gram12_left.bind (run row5620Orientation.signs 42 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072a691a291a19072a9a176a295a17395a27192a0929072926172a9a29791737163a06392617290a697a397769391739063) = box5620_0_gram13_run40 :=
  run_from_eq row5620Orientation.signs 8 34 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072a691a291a19072a9a176a295a17395a27192a0929072926172a9a29791737163a06392617290a697a397769391739063 box5620_0_gram13_run0_eq (run_from_eq row5620Orientation.signs 8 26 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072a691a291a19072a9a176a295a17395a27192a0929072926172a9a29791737163 box5620_0_gram13_run8_eq (run_from_eq row5620Orientation.signs 8 18 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072a691a291a19072a9a176a295a17395a2 box5620_0_gram13_run16_eq (run_from_eq row5620Orientation.signs 8 10 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072 box5620_0_gram13_run24_eq (run_from_eq row5620Orientation.signs 8 2 0x72a5a295759095a250a2a0929072a291a0919261 box5620_0_gram13_run32_eq (box5620_0_gram13_run40_eq)))))

def box5620_0_gram13 : Tree 12 := .close 42 0x72a5a295759095a250a2a0929072a291a09192617290a190219072a9a176a29595a29072a691a291a19072a9a176a295a17395a27192a0929072926172a9a29791737163a06392617290a697a397769391739063
private theorem box5620_0_gram13_checked : box5620_0_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box5620_0_gram13_run (by decide +kernel)

private def box5620_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram12_right.bind (run row5620Orientation.signs 7 0xa29772a9a29595a2a29772939063))).map Grid.toRows)
private def box5620_0_gram14_run0 : Option (Grid 12) := box5620_0_gram14_run0Rows.map Grid.ofRows
private theorem box5620_0_gram14_run0_eq : (box5620_0_gram12_right.bind (run row5620Orientation.signs 7 0xa29772a9a29595a2a29772939063)) = box5620_0_gram14_run0 := by decide +kernel

private theorem box5620_0_gram14_run : box5620_0_gram12_right.bind (run row5620Orientation.signs 7 0xa29772a9a29595a2a29772939063) = box5620_0_gram14_run0 :=
  box5620_0_gram14_run0_eq

private def box5620_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram14_run0 0 0 7 9 (-132702028681120) false).map Grid.toRows)
private def box5620_0_gram14_left : Option (Grid 12) := box5620_0_gram14_leftRows.map Grid.ofRows
private theorem box5620_0_gram14_left_eq : splitChild? row5620Orientation.signs box5620_0_gram14_run0 0 0 7 9 (-132702028681120) false = box5620_0_gram14_left := by decide +kernel

private def box5620_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram14_run0 0 0 7 9 (-132702028681120) true).map Grid.toRows)
private def box5620_0_gram14_right : Option (Grid 12) := box5620_0_gram14_rightRows.map Grid.ofRows
private theorem box5620_0_gram14_right_eq : splitChild? row5620Orientation.signs box5620_0_gram14_run0 0 0 7 9 (-132702028681120) true = box5620_0_gram14_right := by decide +kernel

private def box5620_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram14_left.bind (run row5620Orientation.signs 8 0x713272312130321072a93297a29595a271929261213072a9a2973297a29595a272a9a297))).map Grid.toRows)
private def box5620_0_gram15_run0 : Option (Grid 12) := box5620_0_gram15_run0Rows.map Grid.ofRows
private theorem box5620_0_gram15_run0_eq : (box5620_0_gram14_left.bind (run row5620Orientation.signs 8 0x713272312130321072a93297a29595a271929261213072a9a2973297a29595a272a9a297)) = box5620_0_gram15_run0 := by decide +kernel

private def box5620_0_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram15_run0.bind (run row5620Orientation.signs 8 0x713272312130321072a93297a29595a271929261))).map Grid.toRows)
private def box5620_0_gram15_run8 : Option (Grid 12) := box5620_0_gram15_run8Rows.map Grid.ofRows
private theorem box5620_0_gram15_run8_eq : (box5620_0_gram15_run0.bind (run row5620Orientation.signs 8 0x713272312130321072a93297a29595a271929261)) = box5620_0_gram15_run8 := by decide +kernel

private def box5620_0_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram15_run8.bind (run row5620Orientation.signs 2 0x71327231))).map Grid.toRows)
private def box5620_0_gram15_run16 : Option (Grid 12) := box5620_0_gram15_run16Rows.map Grid.ofRows
private theorem box5620_0_gram15_run16_eq : (box5620_0_gram15_run8.bind (run row5620Orientation.signs 2 0x71327231)) = box5620_0_gram15_run16 := by decide +kernel

private theorem box5620_0_gram15_run : box5620_0_gram14_left.bind (run row5620Orientation.signs 18 0x713272312130321072a93297a29595a271929261213072a9a2973297a29595a272a9a297) = box5620_0_gram15_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x713272312130321072a93297a29595a271929261213072a9a2973297a29595a272a9a297 box5620_0_gram15_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x713272312130321072a93297a29595a271929261 box5620_0_gram15_run8_eq (box5620_0_gram15_run16_eq))

def box5620_0_gram15 : Tree 12 := .close 18 0x713272312130321072a93297a29595a271929261213072a9a2973297a29595a272a9a297
private theorem box5620_0_gram15_checked : box5620_0_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box5620_0_gram15_run (by decide +kernel)

private def box5620_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram14_right.bind (run row5620Orientation.signs 8 0x3120329772a5a295759395a292612130532053a7a2973297509772a5a29595a27590a29595a2a397a297a295729395a2))).map Grid.toRows)
private def box5620_0_gram16_run0 : Option (Grid 12) := box5620_0_gram16_run0Rows.map Grid.ofRows
private theorem box5620_0_gram16_run0_eq : (box5620_0_gram14_right.bind (run row5620Orientation.signs 8 0x3120329772a5a295759395a292612130532053a7a2973297509772a5a29595a27590a29595a2a397a297a295729395a2)) = box5620_0_gram16_run0 := by decide +kernel

private def box5620_0_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram16_run0.bind (run row5620Orientation.signs 8 0x3120329772a5a295759395a292612130532053a7a2973297509772a5a29595a2))).map Grid.toRows)
private def box5620_0_gram16_run8 : Option (Grid 12) := box5620_0_gram16_run8Rows.map Grid.ofRows
private theorem box5620_0_gram16_run8_eq : (box5620_0_gram16_run0.bind (run row5620Orientation.signs 8 0x3120329772a5a295759395a292612130532053a7a2973297509772a5a29595a2)) = box5620_0_gram16_run8 := by decide +kernel

private def box5620_0_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram16_run8.bind (run row5620Orientation.signs 8 0x3120329772a5a295759395a292612130))).map Grid.toRows)
private def box5620_0_gram16_run16 : Option (Grid 12) := box5620_0_gram16_run16Rows.map Grid.ofRows
private theorem box5620_0_gram16_run16_eq : (box5620_0_gram16_run8.bind (run row5620Orientation.signs 8 0x3120329772a5a295759395a292612130)) = box5620_0_gram16_run16 := by decide +kernel

private theorem box5620_0_gram16_run : box5620_0_gram14_right.bind (run row5620Orientation.signs 24 0x3120329772a5a295759395a292612130532053a7a2973297509772a5a29595a27590a29595a2a397a297a295729395a2) = box5620_0_gram16_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x3120329772a5a295759395a292612130532053a7a2973297509772a5a29595a27590a29595a2a397a297a295729395a2 box5620_0_gram16_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x3120329772a5a295759395a292612130532053a7a2973297509772a5a29595a2 box5620_0_gram16_run8_eq (box5620_0_gram16_run16_eq))

def box5620_0_gram16 : Tree 12 := .close 24 0x3120329772a5a295759395a292612130532053a7a2973297509772a5a29595a27590a29595a2a397a297a295729395a2
private theorem box5620_0_gram16_checked : box5620_0_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box5620_0_gram16_run (by decide +kernel)

def box5620_0_gram14 : Tree 12 := .split 7 0xa29772a9a29595a2a29772939063 7 9 (-132702028681120) box5620_0_gram15 box5620_0_gram16
private theorem box5620_0_gram14_checked : box5620_0_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box5620_0_gram14_run box5620_0_gram14_left_eq box5620_0_gram14_right_eq box5620_0_gram15_checked box5620_0_gram16_checked

def box5620_0_gram12 : Tree 12 := .split 3 0x719272a99261 3 9 (-167880740373494) box5620_0_gram13 box5620_0_gram14
private theorem box5620_0_gram12_checked : box5620_0_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box5620_0_gram12_run box5620_0_gram12_left_eq box5620_0_gram12_right_eq box5620_0_gram13_checked box5620_0_gram14_checked

private def box5620_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram11_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194))).map Grid.toRows)
private def box5620_0_gram17_run0 : Option (Grid 12) := box5620_0_gram17_run0Rows.map Grid.ofRows
private theorem box5620_0_gram17_run0_eq : (box5620_0_gram11_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194)) = box5620_0_gram17_run0 := by decide +kernel

private theorem box5620_0_gram17_run : box5620_0_gram11_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194) = box5620_0_gram17_run0 :=
  box5620_0_gram17_run0_eq

def box5620_0_gram17 : Tree 12 := .close 6 0x321021868194829198218194
private theorem box5620_0_gram17_checked : box5620_0_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box5620_0_gram17_run (by decide +kernel)

def box5620_0_gram11 : Tree 12 := .split 0 0x0 1 9 (58892086408023) box5620_0_gram12 box5620_0_gram17
private theorem box5620_0_gram11_checked : box5620_0_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_0_gram11_run box5620_0_gram11_left_eq box5620_0_gram11_right_eq box5620_0_gram12_checked box5620_0_gram17_checked

def box5620_0_gram3 : Tree 12 := .split 1 0x9843 7 9 (-156520458802562) box5620_0_gram4 box5620_0_gram11
private theorem box5620_0_gram3_checked : box5620_0_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_0_gram3_run box5620_0_gram3_left_eq box5620_0_gram3_right_eq box5620_0_gram4_checked box5620_0_gram11_checked

private def box5620_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram2_right.bind (run row5620Orientation.signs 8 0x91848162983291328291329198419231213032108194918481629832913221303296819482939832))).map Grid.toRows)
private def box5620_0_gram18_run0 : Option (Grid 12) := box5620_0_gram18_run0Rows.map Grid.ofRows
private theorem box5620_0_gram18_run0_eq : (box5620_0_gram2_right.bind (run row5620Orientation.signs 8 0x91848162983291328291329198419231213032108194918481629832913221303296819482939832)) = box5620_0_gram18_run0 := by decide +kernel

private def box5620_0_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram18_run0.bind (run row5620Orientation.signs 8 0x918481629832913282913291984192312130321081949184))).map Grid.toRows)
private def box5620_0_gram18_run8 : Option (Grid 12) := box5620_0_gram18_run8Rows.map Grid.ofRows
private theorem box5620_0_gram18_run8_eq : (box5620_0_gram18_run0.bind (run row5620Orientation.signs 8 0x918481629832913282913291984192312130321081949184)) = box5620_0_gram18_run8 := by decide +kernel

private def box5620_0_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram18_run8.bind (run row5620Orientation.signs 4 0x9184816298329132))).map Grid.toRows)
private def box5620_0_gram18_run16 : Option (Grid 12) := box5620_0_gram18_run16Rows.map Grid.ofRows
private theorem box5620_0_gram18_run16_eq : (box5620_0_gram18_run8.bind (run row5620Orientation.signs 4 0x9184816298329132)) = box5620_0_gram18_run16 := by decide +kernel

private theorem box5620_0_gram18_run : box5620_0_gram2_right.bind (run row5620Orientation.signs 20 0x91848162983291328291329198419231213032108194918481629832913221303296819482939832) = box5620_0_gram18_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x91848162983291328291329198419231213032108194918481629832913221303296819482939832 box5620_0_gram18_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x918481629832913282913291984192312130321081949184 box5620_0_gram18_run8_eq (box5620_0_gram18_run16_eq))

def box5620_0_gram18 : Tree 12 := .close 20 0x91848162983291328291329198419231213032108194918481629832913221303296819482939832
private theorem box5620_0_gram18_checked : box5620_0_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box5620_0_gram18_run (by decide +kernel)

def box5620_0_gram2 : Tree 12 := .split 1 0x9321 3 9 (-131604161701542) box5620_0_gram3 box5620_0_gram18
private theorem box5620_0_gram2_checked : box5620_0_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_0_gram2_run box5620_0_gram2_left_eq box5620_0_gram2_right_eq box5620_0_gram3_checked box5620_0_gram18_checked

private def box5620_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_0_gram19_run0 : Option (Grid 12) := box5620_0_gram19_run0Rows.map Grid.ofRows
private theorem box5620_0_gram19_run0_eq : (box5620_0_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_0_gram19_run0 := by decide +kernel

private theorem box5620_0_gram19_run : box5620_0_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_0_gram19_run0 :=
  box5620_0_gram19_run0_eq

def box5620_0_gram19 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_0_gram19_checked : box5620_0_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box5620_0_gram19_run (by decide +kernel)

def box5620_0_gram1 : Tree 12 := .split 15 0x506260323210213032103261723021303210326121303210326121303210 1 9 (104174294742136) box5620_0_gram2 box5620_0_gram19
private theorem box5620_0_gram1_checked : box5620_0_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_0_gram1_run box5620_0_gram1_left_eq box5620_0_gram1_right_eq box5620_0_gram2_checked box5620_0_gram19_checked

private def box5620_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram0_right.bind (run row5620Orientation.signs 7 0x2130321060323261723021303210))).map Grid.toRows)
private def box5620_0_gram20_run0 : Option (Grid 12) := box5620_0_gram20_run0Rows.map Grid.ofRows
private theorem box5620_0_gram20_run0_eq : (box5620_0_gram0_right.bind (run row5620Orientation.signs 7 0x2130321060323261723021303210)) = box5620_0_gram20_run0 := by decide +kernel

private theorem box5620_0_gram20_run : box5620_0_gram0_right.bind (run row5620Orientation.signs 7 0x2130321060323261723021303210) = box5620_0_gram20_run0 :=
  box5620_0_gram20_run0_eq

private def box5620_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram20_run0 0 0 1 9 (104174294742136) false).map Grid.toRows)
private def box5620_0_gram20_left : Option (Grid 12) := box5620_0_gram20_leftRows.map Grid.ofRows
private theorem box5620_0_gram20_left_eq : splitChild? row5620Orientation.signs box5620_0_gram20_run0 0 0 1 9 (104174294742136) false = box5620_0_gram20_left := by decide +kernel

private def box5620_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram20_run0 0 0 1 9 (104174294742136) true).map Grid.toRows)
private def box5620_0_gram20_right : Option (Grid 12) := box5620_0_gram20_rightRows.map Grid.ofRows
private theorem box5620_0_gram20_right_eq : splitChild? row5620Orientation.signs box5620_0_gram20_run0 0 0 1 9 (104174294742136) true = box5620_0_gram20_right := by decide +kernel

private def box5620_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram20_left.bind (run row5620Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5620_0_gram21_run0 : Option (Grid 12) := box5620_0_gram21_run0Rows.map Grid.ofRows
private theorem box5620_0_gram21_run0_eq : (box5620_0_gram20_left.bind (run row5620Orientation.signs 1 0x9321)) = box5620_0_gram21_run0 := by decide +kernel

private theorem box5620_0_gram21_run : box5620_0_gram20_left.bind (run row5620Orientation.signs 1 0x9321) = box5620_0_gram21_run0 :=
  box5620_0_gram21_run0_eq

private def box5620_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram21_run0 0 0 3 9 (-131604161701542) false).map Grid.toRows)
private def box5620_0_gram21_left : Option (Grid 12) := box5620_0_gram21_leftRows.map Grid.ofRows
private theorem box5620_0_gram21_left_eq : splitChild? row5620Orientation.signs box5620_0_gram21_run0 0 0 3 9 (-131604161701542) false = box5620_0_gram21_left := by decide +kernel

private def box5620_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram21_run0 0 0 3 9 (-131604161701542) true).map Grid.toRows)
private def box5620_0_gram21_right : Option (Grid 12) := box5620_0_gram21_rightRows.map Grid.ofRows
private theorem box5620_0_gram21_right_eq : splitChild? row5620Orientation.signs box5620_0_gram21_run0 0 0 3 9 (-131604161701542) true = box5620_0_gram21_right := by decide +kernel

private def box5620_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram21_left.bind (run row5620Orientation.signs 2 0x90739843))).map Grid.toRows)
private def box5620_0_gram22_run0 : Option (Grid 12) := box5620_0_gram22_run0Rows.map Grid.ofRows
private theorem box5620_0_gram22_run0_eq : (box5620_0_gram21_left.bind (run row5620Orientation.signs 2 0x90739843)) = box5620_0_gram22_run0 := by decide +kernel

private theorem box5620_0_gram22_run : box5620_0_gram21_left.bind (run row5620Orientation.signs 2 0x90739843) = box5620_0_gram22_run0 :=
  box5620_0_gram22_run0_eq

private def box5620_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram22_run0 0 0 7 9 (-63515174189331) false).map Grid.toRows)
private def box5620_0_gram22_left : Option (Grid 12) := box5620_0_gram22_leftRows.map Grid.ofRows
private theorem box5620_0_gram22_left_eq : splitChild? row5620Orientation.signs box5620_0_gram22_run0 0 0 7 9 (-63515174189331) false = box5620_0_gram22_left := by decide +kernel

private def box5620_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram22_run0 0 0 7 9 (-63515174189331) true).map Grid.toRows)
private def box5620_0_gram22_right : Option (Grid 12) := box5620_0_gram22_rightRows.map Grid.ofRows
private theorem box5620_0_gram22_right_eq : splitChild? row5620Orientation.signs box5620_0_gram22_run0 0 0 7 9 (-63515174189331) true = box5620_0_gram22_right := by decide +kernel

private def box5620_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram22_left.bind (run row5620Orientation.signs 2 0xa3977693))).map Grid.toRows)
private def box5620_0_gram23_run0 : Option (Grid 12) := box5620_0_gram23_run0Rows.map Grid.ofRows
private theorem box5620_0_gram23_run0_eq : (box5620_0_gram22_left.bind (run row5620Orientation.signs 2 0xa3977693)) = box5620_0_gram23_run0 := by decide +kernel

private theorem box5620_0_gram23_run : box5620_0_gram22_left.bind (run row5620Orientation.signs 2 0xa3977693) = box5620_0_gram23_run0 :=
  box5620_0_gram23_run0_eq

private def box5620_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram23_run0 0 0 1 9 (58892086408023) false).map Grid.toRows)
private def box5620_0_gram23_left : Option (Grid 12) := box5620_0_gram23_leftRows.map Grid.ofRows
private theorem box5620_0_gram23_left_eq : splitChild? row5620Orientation.signs box5620_0_gram23_run0 0 0 1 9 (58892086408023) false = box5620_0_gram23_left := by decide +kernel

private def box5620_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram23_run0 0 0 1 9 (58892086408023) true).map Grid.toRows)
private def box5620_0_gram23_right : Option (Grid 12) := box5620_0_gram23_rightRows.map Grid.ofRows
private theorem box5620_0_gram23_right_eq : splitChild? row5620Orientation.signs box5620_0_gram23_run0 0 0 1 9 (58892086408023) true = box5620_0_gram23_right := by decide +kernel

private def box5620_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram23_left.bind (run row5620Orientation.signs 5 0xa6977196a17376917196))).map Grid.toRows)
private def box5620_0_gram24_run0 : Option (Grid 12) := box5620_0_gram24_run0Rows.map Grid.ofRows
private theorem box5620_0_gram24_run0_eq : (box5620_0_gram23_left.bind (run row5620Orientation.signs 5 0xa6977196a17376917196)) = box5620_0_gram24_run0 := by decide +kernel

private theorem box5620_0_gram24_run : box5620_0_gram23_left.bind (run row5620Orientation.signs 5 0xa6977196a17376917196) = box5620_0_gram24_run0 :=
  box5620_0_gram24_run0_eq

private def box5620_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram24_run0 0 0 3 9 (-167880740373494) false).map Grid.toRows)
private def box5620_0_gram24_left : Option (Grid 12) := box5620_0_gram24_leftRows.map Grid.ofRows
private theorem box5620_0_gram24_left_eq : splitChild? row5620Orientation.signs box5620_0_gram24_run0 0 0 3 9 (-167880740373494) false = box5620_0_gram24_left := by decide +kernel

private def box5620_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram24_run0 0 0 3 9 (-167880740373494) true).map Grid.toRows)
private def box5620_0_gram24_right : Option (Grid 12) := box5620_0_gram24_rightRows.map Grid.ofRows
private theorem box5620_0_gram24_right_eq : splitChild? row5620Orientation.signs box5620_0_gram24_run0 0 0 3 9 (-167880740373494) true = box5620_0_gram24_right := by decide +kernel

private def box5620_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram24_left.bind (run row5620Orientation.signs 8 0x72a5759095a2a2975062a291926172906097a17690767693907397639063))).map Grid.toRows)
private def box5620_0_gram25_run0 : Option (Grid 12) := box5620_0_gram25_run0Rows.map Grid.ofRows
private theorem box5620_0_gram25_run0_eq : (box5620_0_gram24_left.bind (run row5620Orientation.signs 8 0x72a5759095a2a2975062a291926172906097a17690767693907397639063)) = box5620_0_gram25_run0 := by decide +kernel

private def box5620_0_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram25_run0.bind (run row5620Orientation.signs 7 0x72a5759095a2a2975062a2919261))).map Grid.toRows)
private def box5620_0_gram25_run8 : Option (Grid 12) := box5620_0_gram25_run8Rows.map Grid.ofRows
private theorem box5620_0_gram25_run8_eq : (box5620_0_gram25_run0.bind (run row5620Orientation.signs 7 0x72a5759095a2a2975062a2919261)) = box5620_0_gram25_run8 := by decide +kernel

private theorem box5620_0_gram25_run : box5620_0_gram24_left.bind (run row5620Orientation.signs 15 0x72a5759095a2a2975062a291926172906097a17690767693907397639063) = box5620_0_gram25_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x72a5759095a2a2975062a291926172906097a17690767693907397639063 box5620_0_gram25_run0_eq (box5620_0_gram25_run8_eq)

def box5620_0_gram25 : Tree 12 := .close 15 0x72a5759095a2a2975062a291926172906097a17690767693907397639063
private theorem box5620_0_gram25_checked : box5620_0_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box5620_0_gram25_run (by decide +kernel)

private def box5620_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram24_right.bind (run row5620Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a29595a2a29192612190a697a17676939063))).map Grid.toRows)
private def box5620_0_gram26_run0 : Option (Grid 12) := box5620_0_gram26_run0Rows.map Grid.ofRows
private theorem box5620_0_gram26_run0_eq : (box5620_0_gram24_right.bind (run row5620Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a29595a2a29192612190a697a17676939063)) = box5620_0_gram26_run0 := by decide +kernel

private def box5620_0_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram26_run0.bind (run row5620Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a295))).map Grid.toRows)
private def box5620_0_gram26_run8 : Option (Grid 12) := box5620_0_gram26_run8Rows.map Grid.ofRows
private theorem box5620_0_gram26_run8_eq : (box5620_0_gram26_run0.bind (run row5620Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a295)) = box5620_0_gram26_run8 := by decide +kernel

private def box5620_0_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram26_run8.bind (run row5620Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2))).map Grid.toRows)
private def box5620_0_gram26_run16 : Option (Grid 12) := box5620_0_gram26_run16Rows.map Grid.ofRows
private theorem box5620_0_gram26_run16_eq : (box5620_0_gram26_run8.bind (run row5620Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2)) = box5620_0_gram26_run16 := by decide +kernel

private def box5620_0_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram26_run16.bind (run row5620Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032))).map Grid.toRows)
private def box5620_0_gram26_run24 : Option (Grid 12) := box5620_0_gram26_run24Rows.map Grid.ofRows
private theorem box5620_0_gram26_run24_eq : (box5620_0_gram26_run16.bind (run row5620Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032)) = box5620_0_gram26_run24 := by decide +kernel

private def box5620_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram26_run24.bind (run row5620Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5))).map Grid.toRows)
private def box5620_0_gram26_run32 : Option (Grid 12) := box5620_0_gram26_run32Rows.map Grid.ofRows
private theorem box5620_0_gram26_run32_eq : (box5620_0_gram26_run24.bind (run row5620Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5)) = box5620_0_gram26_run32 := by decide +kernel

private def box5620_0_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram26_run32.bind (run row5620Orientation.signs 4 0x3092937290729732))).map Grid.toRows)
private def box5620_0_gram26_run40 : Option (Grid 12) := box5620_0_gram26_run40Rows.map Grid.ofRows
private theorem box5620_0_gram26_run40_eq : (box5620_0_gram26_run32.bind (run row5620Orientation.signs 4 0x3092937290729732)) = box5620_0_gram26_run40 := by decide +kernel

private theorem box5620_0_gram26_run : box5620_0_gram24_right.bind (run row5620Orientation.signs 44 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a29595a2a29192612190a697a17676939063) = box5620_0_gram26_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a29595a2a29192612190a697a17676939063 box5620_0_gram26_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a295 box5620_0_gram26_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2 box5620_0_gram26_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032 box5620_0_gram26_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x3092937290729732926197217290927021303210329772a5 box5620_0_gram26_run32_eq (box5620_0_gram26_run40_eq)))))

def box5620_0_gram26 : Tree 12 := .close 44 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a29595a2a29192612190a697a17676939063
private theorem box5620_0_gram26_checked : box5620_0_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box5620_0_gram26_run (by decide +kernel)

def box5620_0_gram24 : Tree 12 := .split 5 0xa6977196a17376917196 3 9 (-167880740373494) box5620_0_gram25 box5620_0_gram26
private theorem box5620_0_gram24_checked : box5620_0_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box5620_0_gram24_run box5620_0_gram24_left_eq box5620_0_gram24_right_eq box5620_0_gram25_checked box5620_0_gram26_checked

private def box5620_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram23_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194))).map Grid.toRows)
private def box5620_0_gram27_run0 : Option (Grid 12) := box5620_0_gram27_run0Rows.map Grid.ofRows
private theorem box5620_0_gram27_run0_eq : (box5620_0_gram23_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194)) = box5620_0_gram27_run0 := by decide +kernel

private theorem box5620_0_gram27_run : box5620_0_gram23_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194) = box5620_0_gram27_run0 :=
  box5620_0_gram27_run0_eq

def box5620_0_gram27 : Tree 12 := .close 6 0x321021868194829198218194
private theorem box5620_0_gram27_checked : box5620_0_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box5620_0_gram27_run (by decide +kernel)

def box5620_0_gram23 : Tree 12 := .split 2 0xa3977693 1 9 (58892086408023) box5620_0_gram24 box5620_0_gram27
private theorem box5620_0_gram23_checked : box5620_0_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box5620_0_gram23_run box5620_0_gram23_left_eq box5620_0_gram23_right_eq box5620_0_gram24_checked box5620_0_gram27_checked

private def box5620_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram22_right.bind (run row5620Orientation.signs 8 0x9176a1735062a39760977693976390639376769390737192))).map Grid.toRows)
private def box5620_0_gram28_run0 : Option (Grid 12) := box5620_0_gram28_run0Rows.map Grid.ofRows
private theorem box5620_0_gram28_run0_eq : (box5620_0_gram22_right.bind (run row5620Orientation.signs 8 0x9176a1735062a39760977693976390639376769390737192)) = box5620_0_gram28_run0 := by decide +kernel

private def box5620_0_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram28_run0.bind (run row5620Orientation.signs 4 0x9176a1735062a397))).map Grid.toRows)
private def box5620_0_gram28_run8 : Option (Grid 12) := box5620_0_gram28_run8Rows.map Grid.ofRows
private theorem box5620_0_gram28_run8_eq : (box5620_0_gram28_run0.bind (run row5620Orientation.signs 4 0x9176a1735062a397)) = box5620_0_gram28_run8 := by decide +kernel

private theorem box5620_0_gram28_run : box5620_0_gram22_right.bind (run row5620Orientation.signs 12 0x9176a1735062a39760977693976390639376769390737192) = box5620_0_gram28_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x9176a1735062a39760977693976390639376769390737192 box5620_0_gram28_run0_eq (box5620_0_gram28_run8_eq)

private def box5620_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram28_run8 0 0 1 9 (64248777116291) false).map Grid.toRows)
private def box5620_0_gram28_left : Option (Grid 12) := box5620_0_gram28_leftRows.map Grid.ofRows
private theorem box5620_0_gram28_left_eq : splitChild? row5620Orientation.signs box5620_0_gram28_run8 0 0 1 9 (64248777116291) false = box5620_0_gram28_left := by decide +kernel

private def box5620_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_0_gram28_run8 0 0 1 9 (64248777116291) true).map Grid.toRows)
private def box5620_0_gram28_right : Option (Grid 12) := box5620_0_gram28_rightRows.map Grid.ofRows
private theorem box5620_0_gram28_right_eq : splitChild? row5620Orientation.signs box5620_0_gram28_run8 0 0 1 9 (64248777116291) true = box5620_0_gram28_right := by decide +kernel

private def box5620_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram28_left.bind (run row5620Orientation.signs 8 0x72a575907290907695a27691a291976192617190))).map Grid.toRows)
private def box5620_0_gram29_run0 : Option (Grid 12) := box5620_0_gram29_run0Rows.map Grid.ofRows
private theorem box5620_0_gram29_run0_eq : (box5620_0_gram28_left.bind (run row5620Orientation.signs 8 0x72a575907290907695a27691a291976192617190)) = box5620_0_gram29_run0 := by decide +kernel

private def box5620_0_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram29_run0.bind (run row5620Orientation.signs 2 0x72a57590))).map Grid.toRows)
private def box5620_0_gram29_run8 : Option (Grid 12) := box5620_0_gram29_run8Rows.map Grid.ofRows
private theorem box5620_0_gram29_run8_eq : (box5620_0_gram29_run0.bind (run row5620Orientation.signs 2 0x72a57590)) = box5620_0_gram29_run8 := by decide +kernel

private theorem box5620_0_gram29_run : box5620_0_gram28_left.bind (run row5620Orientation.signs 10 0x72a575907290907695a27691a291976192617190) = box5620_0_gram29_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x72a575907290907695a27691a291976192617190 box5620_0_gram29_run0_eq (box5620_0_gram29_run8_eq)

def box5620_0_gram29 : Tree 12 := .close 10 0x72a575907290907695a27691a291976192617190
private theorem box5620_0_gram29_checked : box5620_0_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box5620_0_gram29_run (by decide +kernel)

private def box5620_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram28_right.bind (run row5620Orientation.signs 5 0x21868194829198218194))).map Grid.toRows)
private def box5620_0_gram30_run0 : Option (Grid 12) := box5620_0_gram30_run0Rows.map Grid.ofRows
private theorem box5620_0_gram30_run0_eq : (box5620_0_gram28_right.bind (run row5620Orientation.signs 5 0x21868194829198218194)) = box5620_0_gram30_run0 := by decide +kernel

private theorem box5620_0_gram30_run : box5620_0_gram28_right.bind (run row5620Orientation.signs 5 0x21868194829198218194) = box5620_0_gram30_run0 :=
  box5620_0_gram30_run0_eq

def box5620_0_gram30 : Tree 12 := .close 5 0x21868194829198218194
private theorem box5620_0_gram30_checked : box5620_0_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box5620_0_gram30_run (by decide +kernel)

def box5620_0_gram28 : Tree 12 := .split 12 0x9176a1735062a39760977693976390639376769390737192 1 9 (64248777116291) box5620_0_gram29 box5620_0_gram30
private theorem box5620_0_gram28_checked : box5620_0_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box5620_0_gram28_run box5620_0_gram28_left_eq box5620_0_gram28_right_eq box5620_0_gram29_checked box5620_0_gram30_checked

def box5620_0_gram22 : Tree 12 := .split 2 0x90739843 7 9 (-63515174189331) box5620_0_gram23 box5620_0_gram28
private theorem box5620_0_gram22_checked : box5620_0_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box5620_0_gram22_run box5620_0_gram22_left_eq box5620_0_gram22_right_eq box5620_0_gram23_checked box5620_0_gram28_checked

private def box5620_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram21_right.bind (run row5620Orientation.signs 8 0x9184816298329132829132919841923193212130321081949184816298329132932121303296819482939832))).map Grid.toRows)
private def box5620_0_gram31_run0 : Option (Grid 12) := box5620_0_gram31_run0Rows.map Grid.ofRows
private theorem box5620_0_gram31_run0_eq : (box5620_0_gram21_right.bind (run row5620Orientation.signs 8 0x9184816298329132829132919841923193212130321081949184816298329132932121303296819482939832)) = box5620_0_gram31_run0 := by decide +kernel

private def box5620_0_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram31_run0.bind (run row5620Orientation.signs 8 0x91848162983291328291329198419231932121303210819491848162))).map Grid.toRows)
private def box5620_0_gram31_run8 : Option (Grid 12) := box5620_0_gram31_run8Rows.map Grid.ofRows
private theorem box5620_0_gram31_run8_eq : (box5620_0_gram31_run0.bind (run row5620Orientation.signs 8 0x91848162983291328291329198419231932121303210819491848162)) = box5620_0_gram31_run8 := by decide +kernel

private def box5620_0_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram31_run8.bind (run row5620Orientation.signs 6 0x918481629832913282913291))).map Grid.toRows)
private def box5620_0_gram31_run16 : Option (Grid 12) := box5620_0_gram31_run16Rows.map Grid.ofRows
private theorem box5620_0_gram31_run16_eq : (box5620_0_gram31_run8.bind (run row5620Orientation.signs 6 0x918481629832913282913291)) = box5620_0_gram31_run16 := by decide +kernel

private theorem box5620_0_gram31_run : box5620_0_gram21_right.bind (run row5620Orientation.signs 22 0x9184816298329132829132919841923193212130321081949184816298329132932121303296819482939832) = box5620_0_gram31_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x9184816298329132829132919841923193212130321081949184816298329132932121303296819482939832 box5620_0_gram31_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x91848162983291328291329198419231932121303210819491848162 box5620_0_gram31_run8_eq (box5620_0_gram31_run16_eq))

def box5620_0_gram31 : Tree 12 := .close 22 0x9184816298329132829132919841923193212130321081949184816298329132932121303296819482939832
private theorem box5620_0_gram31_checked : box5620_0_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box5620_0_gram31_run (by decide +kernel)

def box5620_0_gram21 : Tree 12 := .split 1 0x9321 3 9 (-131604161701542) box5620_0_gram22 box5620_0_gram31
private theorem box5620_0_gram21_checked : box5620_0_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box5620_0_gram21_run box5620_0_gram21_left_eq box5620_0_gram21_right_eq box5620_0_gram22_checked box5620_0_gram31_checked

private def box5620_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_0_gram20_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_0_gram32_run0 : Option (Grid 12) := box5620_0_gram32_run0Rows.map Grid.ofRows
private theorem box5620_0_gram32_run0_eq : (box5620_0_gram20_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_0_gram32_run0 := by decide +kernel

private theorem box5620_0_gram32_run : box5620_0_gram20_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_0_gram32_run0 :=
  box5620_0_gram32_run0_eq

def box5620_0_gram32 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_0_gram32_checked : box5620_0_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box5620_0_gram32_run (by decide +kernel)

def box5620_0_gram20 : Tree 12 := .split 7 0x2130321060323261723021303210 1 9 (104174294742136) box5620_0_gram21 box5620_0_gram32
private theorem box5620_0_gram20_checked : box5620_0_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_0_gram20_run box5620_0_gram20_left_eq box5620_0_gram20_right_eq box5620_0_gram21_checked box5620_0_gram32_checked

def box5620_0_gram0 : Tree 12 := .split 15 0x326121303210326121303261213032102130321072a5a295748332612130 7 9 (-108883598559678) box5620_0_gram1 box5620_0_gram20
private theorem box5620_0_gram0_checked : box5620_0_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_0_start = true :=
  Tree.checkToFrom_split_eq box5620_0_gram0_run box5620_0_gram0_left_eq box5620_0_gram0_right_eq box5620_0_gram1_checked box5620_0_gram20_checked

def box5620_0 : CoherenceTree 12 := .box box5620_0_gram0

theorem box5620_0_checked : box5620_0.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box5620_0_gram0)
    box5620_0_start_eq box5620_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
