module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram141_right.bind (run row5620Orientation.signs 8 0x50626032321021303210213032102130321021303296))).map Grid.toRows)
private def box5620_15_gram151_run0 : Option (Grid 12) := box5620_15_gram151_run0Rows.map Grid.ofRows
private theorem box5620_15_gram151_run0_eq : (box5620_15_gram141_right.bind (run row5620Orientation.signs 8 0x50626032321021303210213032102130321021303296)) = box5620_15_gram151_run0 := by decide +kernel

private def box5620_15_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram151_run0.bind (run row5620Orientation.signs 3 0x506260323210))).map Grid.toRows)
private def box5620_15_gram151_run8 : Option (Grid 12) := box5620_15_gram151_run8Rows.map Grid.ofRows
private theorem box5620_15_gram151_run8_eq : (box5620_15_gram151_run0.bind (run row5620Orientation.signs 3 0x506260323210)) = box5620_15_gram151_run8 := by decide +kernel

private theorem box5620_15_gram151_run : box5620_15_gram141_right.bind (run row5620Orientation.signs 11 0x50626032321021303210213032102130321021303296) = box5620_15_gram151_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x50626032321021303210213032102130321021303296 box5620_15_gram151_run0_eq (box5620_15_gram151_run8_eq)

private def box5620_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram151_run8 0 0 1 9 (45618224386647) false).map Grid.toRows)
private def box5620_15_gram151_left : Option (Grid 12) := box5620_15_gram151_leftRows.map Grid.ofRows
private theorem box5620_15_gram151_left_eq : splitChild? row5620Orientation.signs box5620_15_gram151_run8 0 0 1 9 (45618224386647) false = box5620_15_gram151_left := by decide +kernel

private def box5620_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram151_run8 0 0 1 9 (45618224386647) true).map Grid.toRows)
private def box5620_15_gram151_right : Option (Grid 12) := box5620_15_gram151_rightRows.map Grid.ofRows
private theorem box5620_15_gram151_right_eq : splitChild? row5620Orientation.signs box5620_15_gram151_run8 0 0 1 9 (45618224386647) true = box5620_15_gram151_right := by decide +kernel

private def box5620_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram151_left.bind (run row5620Orientation.signs 8 0x32965062603292612130321032969261213032102130329665929261))).map Grid.toRows)
private def box5620_15_gram152_run0 : Option (Grid 12) := box5620_15_gram152_run0Rows.map Grid.ofRows
private theorem box5620_15_gram152_run0_eq : (box5620_15_gram151_left.bind (run row5620Orientation.signs 8 0x32965062603292612130321032969261213032102130329665929261)) = box5620_15_gram152_run0 := by decide +kernel

private def box5620_15_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram152_run0.bind (run row5620Orientation.signs 6 0x329650626032926121303210))).map Grid.toRows)
private def box5620_15_gram152_run8 : Option (Grid 12) := box5620_15_gram152_run8Rows.map Grid.ofRows
private theorem box5620_15_gram152_run8_eq : (box5620_15_gram152_run0.bind (run row5620Orientation.signs 6 0x329650626032926121303210)) = box5620_15_gram152_run8 := by decide +kernel

private theorem box5620_15_gram152_run : box5620_15_gram151_left.bind (run row5620Orientation.signs 14 0x32965062603292612130321032969261213032102130329665929261) = box5620_15_gram152_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x32965062603292612130321032969261213032102130329665929261 box5620_15_gram152_run0_eq (box5620_15_gram152_run8_eq)

private def box5620_15_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram152_run8 0 0 7 9 (-108548709445532) false).map Grid.toRows)
private def box5620_15_gram152_left : Option (Grid 12) := box5620_15_gram152_leftRows.map Grid.ofRows
private theorem box5620_15_gram152_left_eq : splitChild? row5620Orientation.signs box5620_15_gram152_run8 0 0 7 9 (-108548709445532) false = box5620_15_gram152_left := by decide +kernel

private def box5620_15_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram152_run8 0 0 7 9 (-108548709445532) true).map Grid.toRows)
private def box5620_15_gram152_right : Option (Grid 12) := box5620_15_gram152_rightRows.map Grid.ofRows
private theorem box5620_15_gram152_right_eq : splitChild? row5620Orientation.signs box5620_15_gram152_run8 0 0 7 9 (-108548709445532) true = box5620_15_gram152_right := by decide +kernel

private def box5620_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram152_left.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29595a2a29595a2a291a173906360323210a397719621303210))).map Grid.toRows)
private def box5620_15_gram153_run0 : Option (Grid 12) := box5620_15_gram153_run0Rows.map Grid.ofRows
private theorem box5620_15_gram153_run0_eq : (box5620_15_gram152_left.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29595a2a29595a2a291a173906360323210a397719621303210)) = box5620_15_gram153_run0 := by decide +kernel

private def box5620_15_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram153_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29595a2a29595a2a291))).map Grid.toRows)
private def box5620_15_gram153_run8 : Option (Grid 12) := box5620_15_gram153_run8Rows.map Grid.ofRows
private theorem box5620_15_gram153_run8_eq : (box5620_15_gram153_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29595a2a29595a2a291)) = box5620_15_gram153_run8 := by decide +kernel

private def box5620_15_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram153_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291))).map Grid.toRows)
private def box5620_15_gram153_run16 : Option (Grid 12) := box5620_15_gram153_run16Rows.map Grid.ofRows
private theorem box5620_15_gram153_run16_eq : (box5620_15_gram153_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291)) = box5620_15_gram153_run16 := by decide +kernel

private def box5620_15_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram153_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291))).map Grid.toRows)
private def box5620_15_gram153_run24 : Option (Grid 12) := box5620_15_gram153_run24Rows.map Grid.ofRows
private theorem box5620_15_gram153_run24_eq : (box5620_15_gram153_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291)) = box5620_15_gram153_run24 := by decide +kernel

private theorem box5620_15_gram153_run : box5620_15_gram152_left.bind (run row5620Orientation.signs 32 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29595a2a29595a2a291a173906360323210a397719621303210) = box5620_15_gram153_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29595a2a29595a2a291a173906360323210a397719621303210 box5620_15_gram153_run0_eq (run_from_eq row5620Orientation.signs 8 16 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29595a2a29595a2a291 box5620_15_gram153_run8_eq (run_from_eq row5620Orientation.signs 8 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291 box5620_15_gram153_run16_eq (box5620_15_gram153_run24_eq)))

private def box5620_15_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram153_run24 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram153_left : Option (Grid 12) := box5620_15_gram153_leftRows.map Grid.ofRows
private theorem box5620_15_gram153_left_eq : splitChild? row5620Orientation.signs box5620_15_gram153_run24 0 0 3 9 (-140350146490306) false = box5620_15_gram153_left := by decide +kernel

private def box5620_15_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram153_run24 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram153_right : Option (Grid 12) := box5620_15_gram153_rightRows.map Grid.ofRows
private theorem box5620_15_gram153_right_eq : splitChild? row5620Orientation.signs box5620_15_gram153_run24 0 0 3 9 (-140350146490306) true = box5620_15_gram153_right := by decide +kernel

private def box5620_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram153_left.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a29261759021303210a297329772a5a295a293729395a2926175902190a397a2957693a293906395a2a2919031))).map Grid.toRows)
private def box5620_15_gram154_run0 : Option (Grid 12) := box5620_15_gram154_run0Rows.map Grid.ofRows
private theorem box5620_15_gram154_run0_eq : (box5620_15_gram153_left.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a29261759021303210a297329772a5a295a293729395a2926175902190a397a2957693a293906395a2a2919031)) = box5620_15_gram154_run0 := by decide +kernel

private def box5620_15_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram154_run0.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a29261759021303210a297329772a5a295a293729395a2926175902190))).map Grid.toRows)
private def box5620_15_gram154_run8 : Option (Grid 12) := box5620_15_gram154_run8Rows.map Grid.ofRows
private theorem box5620_15_gram154_run8_eq : (box5620_15_gram154_run0.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a29261759021303210a297329772a5a295a293729395a2926175902190)) = box5620_15_gram154_run8 := by decide +kernel

private def box5620_15_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram154_run8.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a29261759021303210a2973297))).map Grid.toRows)
private def box5620_15_gram154_run16 : Option (Grid 12) := box5620_15_gram154_run16Rows.map Grid.ofRows
private theorem box5620_15_gram154_run16_eq : (box5620_15_gram154_run8.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a29261759021303210a2973297)) = box5620_15_gram154_run16 := by decide +kernel

private def box5620_15_gram154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram154_run16.bind (run row5620Orientation.signs 6 0x973232103297927672a5a295))).map Grid.toRows)
private def box5620_15_gram154_run24 : Option (Grid 12) := box5620_15_gram154_run24Rows.map Grid.ofRows
private theorem box5620_15_gram154_run24_eq : (box5620_15_gram154_run16.bind (run row5620Orientation.signs 6 0x973232103297927672a5a295)) = box5620_15_gram154_run24 := by decide +kernel

private theorem box5620_15_gram154_run : box5620_15_gram153_left.bind (run row5620Orientation.signs 30 0x973232103297927672a5a295729395a29261759021303210a297329772a5a295a293729395a2926175902190a397a2957693a293906395a2a2919031) = box5620_15_gram154_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x973232103297927672a5a295729395a29261759021303210a297329772a5a295a293729395a2926175902190a397a2957693a293906395a2a2919031 box5620_15_gram154_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x973232103297927672a5a295729395a29261759021303210a297329772a5a295a293729395a2926175902190 box5620_15_gram154_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x973232103297927672a5a295729395a29261759021303210a2973297 box5620_15_gram154_run16_eq (box5620_15_gram154_run24_eq)))

def box5620_15_gram154 : Tree 12 := .close 30 0x973232103297927672a5a295729395a29261759021303210a297329772a5a295a293729395a2926175902190a397a2957693a293906395a2a2919031
private theorem box5620_15_gram154_checked : box5620_15_gram154.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram153_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram154_run (by decide +kernel)

private def box5620_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram153_right.bind (run row5620Orientation.signs 8 0x975295a1923172319521759051902130a12051209210321072a9a09750973296a176a295a6937693719361932193a063906395a26032a2913291923190317590))).map Grid.toRows)
private def box5620_15_gram155_run0 : Option (Grid 12) := box5620_15_gram155_run0Rows.map Grid.ofRows
private theorem box5620_15_gram155_run0_eq : (box5620_15_gram153_right.bind (run row5620Orientation.signs 8 0x975295a1923172319521759051902130a12051209210321072a9a09750973296a176a295a6937693719361932193a063906395a26032a2913291923190317590)) = box5620_15_gram155_run0 := by decide +kernel

private def box5620_15_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram155_run0.bind (run row5620Orientation.signs 8 0x975295a1923172319521759051902130a12051209210321072a9a09750973296a176a295a6937693719361932193a063))).map Grid.toRows)
private def box5620_15_gram155_run8 : Option (Grid 12) := box5620_15_gram155_run8Rows.map Grid.ofRows
private theorem box5620_15_gram155_run8_eq : (box5620_15_gram155_run0.bind (run row5620Orientation.signs 8 0x975295a1923172319521759051902130a12051209210321072a9a09750973296a176a295a6937693719361932193a063)) = box5620_15_gram155_run8 := by decide +kernel

private def box5620_15_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram155_run8.bind (run row5620Orientation.signs 8 0x975295a1923172319521759051902130a12051209210321072a9a09750973296))).map Grid.toRows)
private def box5620_15_gram155_run16 : Option (Grid 12) := box5620_15_gram155_run16Rows.map Grid.ofRows
private theorem box5620_15_gram155_run16_eq : (box5620_15_gram155_run8.bind (run row5620Orientation.signs 8 0x975295a1923172319521759051902130a12051209210321072a9a09750973296)) = box5620_15_gram155_run16 := by decide +kernel

private def box5620_15_gram155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram155_run16.bind (run row5620Orientation.signs 8 0x975295a1923172319521759051902130))).map Grid.toRows)
private def box5620_15_gram155_run24 : Option (Grid 12) := box5620_15_gram155_run24Rows.map Grid.ofRows
private theorem box5620_15_gram155_run24_eq : (box5620_15_gram155_run16.bind (run row5620Orientation.signs 8 0x975295a1923172319521759051902130)) = box5620_15_gram155_run24 := by decide +kernel

private theorem box5620_15_gram155_run : box5620_15_gram153_right.bind (run row5620Orientation.signs 32 0x975295a1923172319521759051902130a12051209210321072a9a09750973296a176a295a6937693719361932193a063906395a26032a2913291923190317590) = box5620_15_gram155_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x975295a1923172319521759051902130a12051209210321072a9a09750973296a176a295a6937693719361932193a063906395a26032a2913291923190317590 box5620_15_gram155_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x975295a1923172319521759051902130a12051209210321072a9a09750973296a176a295a6937693719361932193a063 box5620_15_gram155_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x975295a1923172319521759051902130a12051209210321072a9a09750973296 box5620_15_gram155_run16_eq (box5620_15_gram155_run24_eq)))

def box5620_15_gram155 : Tree 12 := .close 32 0x975295a1923172319521759051902130a12051209210321072a9a09750973296a176a295a6937693719361932193a063906395a26032a2913291923190317590
private theorem box5620_15_gram155_checked : box5620_15_gram155.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram153_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram155_run (by decide +kernel)

def box5620_15_gram153 : Tree 12 := .split 32 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29595a2a29595a2a291a173906360323210a397719621303210 3 9 (-140350146490306) box5620_15_gram154 box5620_15_gram155
private theorem box5620_15_gram153_checked : box5620_15_gram153.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram152_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram153_run box5620_15_gram153_left_eq box5620_15_gram153_right_eq box5620_15_gram154_checked box5620_15_gram155_checked

private def box5620_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram152_right.bind (run row5620Orientation.signs 8 0x759072a595a2a29595a2a29595a2a29595a2a291a17390633210a39771902130))).map Grid.toRows)
private def box5620_15_gram156_run0 : Option (Grid 12) := box5620_15_gram156_run0Rows.map Grid.ofRows
private theorem box5620_15_gram156_run0_eq : (box5620_15_gram152_right.bind (run row5620Orientation.signs 8 0x759072a595a2a29595a2a29595a2a29595a2a291a17390633210a39771902130)) = box5620_15_gram156_run0 := by decide +kernel

private def box5620_15_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram156_run0.bind (run row5620Orientation.signs 8 0x759072a595a2a29595a2a29595a2a295))).map Grid.toRows)
private def box5620_15_gram156_run8 : Option (Grid 12) := box5620_15_gram156_run8Rows.map Grid.ofRows
private theorem box5620_15_gram156_run8_eq : (box5620_15_gram156_run0.bind (run row5620Orientation.signs 8 0x759072a595a2a29595a2a29595a2a295)) = box5620_15_gram156_run8 := by decide +kernel

private theorem box5620_15_gram156_run : box5620_15_gram152_right.bind (run row5620Orientation.signs 16 0x759072a595a2a29595a2a29595a2a29595a2a291a17390633210a39771902130) = box5620_15_gram156_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x759072a595a2a29595a2a29595a2a29595a2a291a17390633210a39771902130 box5620_15_gram156_run0_eq (box5620_15_gram156_run8_eq)

private def box5620_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram156_run8 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram156_left : Option (Grid 12) := box5620_15_gram156_leftRows.map Grid.ofRows
private theorem box5620_15_gram156_left_eq : splitChild? row5620Orientation.signs box5620_15_gram156_run8 0 0 3 9 (-140350146490306) false = box5620_15_gram156_left := by decide +kernel

private def box5620_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram156_run8 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram156_right : Option (Grid 12) := box5620_15_gram156_rightRows.map Grid.ofRows
private theorem box5620_15_gram156_right_eq : splitChild? row5620Orientation.signs box5620_15_gram156_run8 0 0 3 9 (-140350146490306) true = box5620_15_gram156_right := by decide +kernel

private def box5620_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram156_left.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271929261759021303210a297329772a5a295729395a2926175902190a29772a57693a293729390739031))).map Grid.toRows)
private def box5620_15_gram157_run0 : Option (Grid 12) := box5620_15_gram157_run0Rows.map Grid.ofRows
private theorem box5620_15_gram157_run0_eq : (box5620_15_gram156_left.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271929261759021303210a297329772a5a295729395a2926175902190a29772a57693a293729390739031)) = box5620_15_gram157_run0 := by decide +kernel

private def box5620_15_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram157_run0.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271929261759021303210a297329772a5a295729395a292617590))).map Grid.toRows)
private def box5620_15_gram157_run8 : Option (Grid 12) := box5620_15_gram157_run8Rows.map Grid.ofRows
private theorem box5620_15_gram157_run8_eq : (box5620_15_gram157_run0.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271929261759021303210a297329772a5a295729395a292617590)) = box5620_15_gram157_run8 := by decide +kernel

private def box5620_15_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram157_run8.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271929261759021303210))).map Grid.toRows)
private def box5620_15_gram157_run16 : Option (Grid 12) := box5620_15_gram157_run16Rows.map Grid.ofRows
private theorem box5620_15_gram157_run16_eq : (box5620_15_gram157_run8.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271929261759021303210)) = box5620_15_gram157_run16 := by decide +kernel

private def box5620_15_gram157_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram157_run16.bind (run row5620Orientation.signs 6 0x7132213032103297927672a5))).map Grid.toRows)
private def box5620_15_gram157_run24 : Option (Grid 12) := box5620_15_gram157_run24Rows.map Grid.ofRows
private theorem box5620_15_gram157_run24_eq : (box5620_15_gram157_run16.bind (run row5620Orientation.signs 6 0x7132213032103297927672a5)) = box5620_15_gram157_run24 := by decide +kernel

private theorem box5620_15_gram157_run : box5620_15_gram156_left.bind (run row5620Orientation.signs 30 0x7132213032103297927672a5a295729395a271929261759021303210a297329772a5a295729395a2926175902190a29772a57693a293729390739031) = box5620_15_gram157_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x7132213032103297927672a5a295729395a271929261759021303210a297329772a5a295729395a2926175902190a29772a57693a293729390739031 box5620_15_gram157_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x7132213032103297927672a5a295729395a271929261759021303210a297329772a5a295729395a292617590 box5620_15_gram157_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x7132213032103297927672a5a295729395a271929261759021303210 box5620_15_gram157_run16_eq (box5620_15_gram157_run24_eq)))

def box5620_15_gram157 : Tree 12 := .close 30 0x7132213032103297927672a5a295729395a271929261759021303210a297329772a5a295729395a2926175902190a29772a57693a293729390739031
private theorem box5620_15_gram157_checked : box5620_15_gram157.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram156_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram157_run (by decide +kernel)

private def box5620_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram156_right.bind (run row5620Orientation.signs 8 0xa291a25192315190213051203210a19750973296719321939173906395a271926032a29132919231))).map Grid.toRows)
private def box5620_15_gram158_run0 : Option (Grid 12) := box5620_15_gram158_run0Rows.map Grid.ofRows
private theorem box5620_15_gram158_run0_eq : (box5620_15_gram156_right.bind (run row5620Orientation.signs 8 0xa291a25192315190213051203210a19750973296719321939173906395a271926032a29132919231)) = box5620_15_gram158_run0 := by decide +kernel

private def box5620_15_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram158_run0.bind (run row5620Orientation.signs 8 0xa291a25192315190213051203210a1975097329671932193))).map Grid.toRows)
private def box5620_15_gram158_run8 : Option (Grid 12) := box5620_15_gram158_run8Rows.map Grid.ofRows
private theorem box5620_15_gram158_run8_eq : (box5620_15_gram158_run0.bind (run row5620Orientation.signs 8 0xa291a25192315190213051203210a1975097329671932193)) = box5620_15_gram158_run8 := by decide +kernel

private def box5620_15_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram158_run8.bind (run row5620Orientation.signs 4 0xa291a25192315190))).map Grid.toRows)
private def box5620_15_gram158_run16 : Option (Grid 12) := box5620_15_gram158_run16Rows.map Grid.ofRows
private theorem box5620_15_gram158_run16_eq : (box5620_15_gram158_run8.bind (run row5620Orientation.signs 4 0xa291a25192315190)) = box5620_15_gram158_run16 := by decide +kernel

private theorem box5620_15_gram158_run : box5620_15_gram156_right.bind (run row5620Orientation.signs 20 0xa291a25192315190213051203210a19750973296719321939173906395a271926032a29132919231) = box5620_15_gram158_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0xa291a25192315190213051203210a19750973296719321939173906395a271926032a29132919231 box5620_15_gram158_run0_eq (run_from_eq row5620Orientation.signs 8 4 0xa291a25192315190213051203210a1975097329671932193 box5620_15_gram158_run8_eq (box5620_15_gram158_run16_eq))

def box5620_15_gram158 : Tree 12 := .close 20 0xa291a25192315190213051203210a19750973296719321939173906395a271926032a29132919231
private theorem box5620_15_gram158_checked : box5620_15_gram158.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram156_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram158_run (by decide +kernel)

def box5620_15_gram156 : Tree 12 := .split 16 0x759072a595a2a29595a2a29595a2a29595a2a291a17390633210a39771902130 3 9 (-140350146490306) box5620_15_gram157 box5620_15_gram158
private theorem box5620_15_gram156_checked : box5620_15_gram156.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram152_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram156_run box5620_15_gram156_left_eq box5620_15_gram156_right_eq box5620_15_gram157_checked box5620_15_gram158_checked

def box5620_15_gram152 : Tree 12 := .split 14 0x32965062603292612130321032969261213032102130329665929261 7 9 (-108548709445532) box5620_15_gram153 box5620_15_gram156
private theorem box5620_15_gram152_checked : box5620_15_gram152.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram151_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram152_run box5620_15_gram152_left_eq box5620_15_gram152_right_eq box5620_15_gram153_checked box5620_15_gram156_checked

private theorem box5620_15_gram159_run : box5620_15_gram151_right.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram151_right :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram151_right

private def box5620_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram151_right 0 0 7 9 (-108548709445532) false).map Grid.toRows)
private def box5620_15_gram159_left : Option (Grid 12) := box5620_15_gram159_leftRows.map Grid.ofRows
private theorem box5620_15_gram159_left_eq : splitChild? row5620Orientation.signs box5620_15_gram151_right 0 0 7 9 (-108548709445532) false = box5620_15_gram159_left := by decide +kernel

private def box5620_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram151_right 0 0 7 9 (-108548709445532) true).map Grid.toRows)
private def box5620_15_gram159_right : Option (Grid 12) := box5620_15_gram159_rightRows.map Grid.ofRows
private theorem box5620_15_gram159_right_eq : splitChild? row5620Orientation.signs box5620_15_gram151_right 0 0 7 9 (-108548709445532) true = box5620_15_gram159_right := by decide +kernel

private def box5620_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram159_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a293a397))).map Grid.toRows)
private def box5620_15_gram160_run0 : Option (Grid 12) := box5620_15_gram160_run0Rows.map Grid.ofRows
private theorem box5620_15_gram160_run0_eq : (box5620_15_gram159_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a293a397)) = box5620_15_gram160_run0 := by decide +kernel

private theorem box5620_15_gram160_run : box5620_15_gram159_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a293a397) = box5620_15_gram160_run0 :=
  box5620_15_gram160_run0_eq

private def box5620_15_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram160_run0 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram160_left : Option (Grid 12) := box5620_15_gram160_leftRows.map Grid.ofRows
private theorem box5620_15_gram160_left_eq : splitChild? row5620Orientation.signs box5620_15_gram160_run0 0 0 3 9 (-140350146490306) false = box5620_15_gram160_left := by decide +kernel

private def box5620_15_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram160_run0 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram160_right : Option (Grid 12) := box5620_15_gram160_rightRows.map Grid.ofRows
private theorem box5620_15_gram160_right_eq : splitChild? row5620Orientation.signs box5620_15_gram160_run0 0 0 3 9 (-140350146490306) true = box5620_15_gram160_right := by decide +kernel

private def box5620_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram160_left.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a295a293a16395a2a697a3978396819480947693a2937293a1939063984340919031))).map Grid.toRows)
private def box5620_15_gram161_run0 : Option (Grid 12) := box5620_15_gram161_run0Rows.map Grid.ofRows
private theorem box5620_15_gram161_run0_eq : (box5620_15_gram160_left.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a295a293a16395a2a697a3978396819480947693a2937293a1939063984340919031)) = box5620_15_gram161_run0 := by decide +kernel

private def box5620_15_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram161_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a295a293a16395a2a697a397839681948094))).map Grid.toRows)
private def box5620_15_gram161_run8 : Option (Grid 12) := box5620_15_gram161_run8Rows.map Grid.ofRows
private theorem box5620_15_gram161_run8_eq : (box5620_15_gram161_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a295a293a16395a2a697a397839681948094)) = box5620_15_gram161_run8 := by decide +kernel

private def box5620_15_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram161_run8.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a295))).map Grid.toRows)
private def box5620_15_gram161_run16 : Option (Grid 12) := box5620_15_gram161_run16Rows.map Grid.ofRows
private theorem box5620_15_gram161_run16_eq : (box5620_15_gram161_run8.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a295)) = box5620_15_gram161_run16 := by decide +kernel

private def box5620_15_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram161_run16.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5))).map Grid.toRows)
private def box5620_15_gram161_run24 : Option (Grid 12) := box5620_15_gram161_run24Rows.map Grid.ofRows
private theorem box5620_15_gram161_run24_eq : (box5620_15_gram161_run16.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5)) = box5620_15_gram161_run24 := by decide +kernel

private def box5620_15_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram161_run24.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a2))).map Grid.toRows)
private def box5620_15_gram161_run32 : Option (Grid 12) := box5620_15_gram161_run32Rows.map Grid.ofRows
private theorem box5620_15_gram161_run32_eq : (box5620_15_gram161_run24.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a2)) = box5620_15_gram161_run32 := by decide +kernel

private def box5620_15_gram161_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram161_run32.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a297))).map Grid.toRows)
private def box5620_15_gram161_run40 : Option (Grid 12) := box5620_15_gram161_run40Rows.map Grid.ofRows
private theorem box5620_15_gram161_run40_eq : (box5620_15_gram161_run32.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a297)) = box5620_15_gram161_run40 := by decide +kernel

private def box5620_15_gram161_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram161_run40.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a295))).map Grid.toRows)
private def box5620_15_gram161_run48 : Option (Grid 12) := box5620_15_gram161_run48Rows.map Grid.ofRows
private theorem box5620_15_gram161_run48_eq : (box5620_15_gram161_run40.bind (run row5620Orientation.signs 8 0xa29595a2a29772a5a29595a27590a29772a5a295)) = box5620_15_gram161_run48 := by decide +kernel

private def box5620_15_gram161_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram161_run48.bind (run row5620Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5620_15_gram161_run56 : Option (Grid 12) := box5620_15_gram161_run56Rows.map Grid.ofRows
private theorem box5620_15_gram161_run56_eq : (box5620_15_gram161_run48.bind (run row5620Orientation.signs 2 0xa29595a2)) = box5620_15_gram161_run56 := by decide +kernel

private theorem box5620_15_gram161_run : box5620_15_gram160_left.bind (run row5620Orientation.signs 58 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a295a293a16395a2a697a3978396819480947693a2937293a1939063984340919031) = box5620_15_gram161_run56 :=
  run_from_eq row5620Orientation.signs 8 50 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a295a293a16395a2a697a3978396819480947693a2937293a1939063984340919031 box5620_15_gram161_run0_eq (run_from_eq row5620Orientation.signs 8 42 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a295a293a16395a2a697a397839681948094 box5620_15_gram161_run8_eq (run_from_eq row5620Orientation.signs 8 34 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a295 box5620_15_gram161_run16_eq (run_from_eq row5620Orientation.signs 8 26 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5 box5620_15_gram161_run24_eq (run_from_eq row5620Orientation.signs 8 18 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a2 box5620_15_gram161_run32_eq (run_from_eq row5620Orientation.signs 8 10 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a297 box5620_15_gram161_run40_eq (run_from_eq row5620Orientation.signs 8 2 0xa29595a2a29772a5a29595a27590a29772a5a295 box5620_15_gram161_run48_eq (box5620_15_gram161_run56_eq)))))))

private def box5620_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram161_run56 0 0 1 9 (53489150603170) false).map Grid.toRows)
private def box5620_15_gram161_left : Option (Grid 12) := box5620_15_gram161_leftRows.map Grid.ofRows
private theorem box5620_15_gram161_left_eq : splitChild? row5620Orientation.signs box5620_15_gram161_run56 0 0 1 9 (53489150603170) false = box5620_15_gram161_left := by decide +kernel

private def box5620_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram161_run56 0 0 1 9 (53489150603170) true).map Grid.toRows)
private def box5620_15_gram161_right : Option (Grid 12) := box5620_15_gram161_rightRows.map Grid.ofRows
private theorem box5620_15_gram161_right_eq : splitChild? row5620Orientation.signs box5620_15_gram161_run56 0 0 1 9 (53489150603170) true = box5620_15_gram161_right := by decide +kernel

private def box5620_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram161_left.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a29261759021303210a297329772a5a2957293a06395a250626032759021903210a29772a5a29595a2a291903175902190))).map Grid.toRows)
private def box5620_15_gram162_run0 : Option (Grid 12) := box5620_15_gram162_run0Rows.map Grid.ofRows
private theorem box5620_15_gram162_run0_eq : (box5620_15_gram161_left.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a29261759021303210a297329772a5a2957293a06395a250626032759021903210a29772a5a29595a2a291903175902190)) = box5620_15_gram162_run0 := by decide +kernel

private def box5620_15_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram162_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a29261759021303210a297329772a5a2957293a06395a250626032759021903210))).map Grid.toRows)
private def box5620_15_gram162_run8 : Option (Grid 12) := box5620_15_gram162_run8Rows.map Grid.ofRows
private theorem box5620_15_gram162_run8_eq : (box5620_15_gram162_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a29261759021303210a297329772a5a2957293a06395a250626032759021903210)) = box5620_15_gram162_run8 := by decide +kernel

private def box5620_15_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram162_run8.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a29261759021303210a297329772a5a295))).map Grid.toRows)
private def box5620_15_gram162_run16 : Option (Grid 12) := box5620_15_gram162_run16Rows.map Grid.ofRows
private theorem box5620_15_gram162_run16_eq : (box5620_15_gram162_run8.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a29261759021303210a297329772a5a295)) = box5620_15_gram162_run16 := by decide +kernel

private def box5620_15_gram162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram162_run16.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a2))).map Grid.toRows)
private def box5620_15_gram162_run24 : Option (Grid 12) := box5620_15_gram162_run24Rows.map Grid.ofRows
private theorem box5620_15_gram162_run24_eq : (box5620_15_gram162_run16.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a2)) = box5620_15_gram162_run24 := by decide +kernel

private def box5620_15_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram162_run24.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a27590))).map Grid.toRows)
private def box5620_15_gram162_run32 : Option (Grid 12) := box5620_15_gram162_run32Rows.map Grid.ofRows
private theorem box5620_15_gram162_run32_eq : (box5620_15_gram162_run24.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a27590)) = box5620_15_gram162_run32 := by decide +kernel

private theorem box5620_15_gram162_run : box5620_15_gram161_left.bind (run row5620Orientation.signs 40 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a29261759021303210a297329772a5a2957293a06395a250626032759021903210a29772a5a29595a2a291903175902190) = box5620_15_gram162_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a29261759021303210a297329772a5a2957293a06395a250626032759021903210a29772a5a29595a2a291903175902190 box5620_15_gram162_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a29261759021303210a297329772a5a2957293a06395a250626032759021903210 box5620_15_gram162_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a29261759021303210a297329772a5a295 box5620_15_gram162_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a2 box5620_15_gram162_run24_eq (box5620_15_gram162_run32_eq))))

def box5620_15_gram162 : Tree 12 := .close 40 0x31203297927672a5a295729395a275903210a297329772a5a295729395a250a29261759021303210a297329772a5a2957293a06395a250626032759021903210a29772a5a29595a2a291903175902190
private theorem box5620_15_gram162_checked : box5620_15_gram162.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram161_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram162_run (by decide +kernel)

private def box5620_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram161_right.bind (run row5620Orientation.signs 8 0x32103297928672a5a295219472934283824395a2a29142919841924175902190324042308130a193428340838043806243918291429140919031))).map Grid.toRows)
private def box5620_15_gram163_run0 : Option (Grid 12) := box5620_15_gram163_run0Rows.map Grid.ofRows
private theorem box5620_15_gram163_run0_eq : (box5620_15_gram161_right.bind (run row5620Orientation.signs 8 0x32103297928672a5a295219472934283824395a2a29142919841924175902190324042308130a193428340838043806243918291429140919031)) = box5620_15_gram163_run0 := by decide +kernel

private def box5620_15_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram163_run0.bind (run row5620Orientation.signs 8 0x32103297928672a5a295219472934283824395a2a29142919841924175902190324042308130a1934283))).map Grid.toRows)
private def box5620_15_gram163_run8 : Option (Grid 12) := box5620_15_gram163_run8Rows.map Grid.ofRows
private theorem box5620_15_gram163_run8_eq : (box5620_15_gram163_run0.bind (run row5620Orientation.signs 8 0x32103297928672a5a295219472934283824395a2a29142919841924175902190324042308130a1934283)) = box5620_15_gram163_run8 := by decide +kernel

private def box5620_15_gram163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram163_run8.bind (run row5620Orientation.signs 8 0x32103297928672a5a295219472934283824395a2a29142919841))).map Grid.toRows)
private def box5620_15_gram163_run16 : Option (Grid 12) := box5620_15_gram163_run16Rows.map Grid.ofRows
private theorem box5620_15_gram163_run16_eq : (box5620_15_gram163_run8.bind (run row5620Orientation.signs 8 0x32103297928672a5a295219472934283824395a2a29142919841)) = box5620_15_gram163_run16 := by decide +kernel

private def box5620_15_gram163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram163_run16.bind (run row5620Orientation.signs 5 0x32103297928672a5a295))).map Grid.toRows)
private def box5620_15_gram163_run24 : Option (Grid 12) := box5620_15_gram163_run24Rows.map Grid.ofRows
private theorem box5620_15_gram163_run24_eq : (box5620_15_gram163_run16.bind (run row5620Orientation.signs 5 0x32103297928672a5a295)) = box5620_15_gram163_run24 := by decide +kernel

private theorem box5620_15_gram163_run : box5620_15_gram161_right.bind (run row5620Orientation.signs 29 0x32103297928672a5a295219472934283824395a2a29142919841924175902190324042308130a193428340838043806243918291429140919031) = box5620_15_gram163_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x32103297928672a5a295219472934283824395a2a29142919841924175902190324042308130a193428340838043806243918291429140919031 box5620_15_gram163_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x32103297928672a5a295219472934283824395a2a29142919841924175902190324042308130a1934283 box5620_15_gram163_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x32103297928672a5a295219472934283824395a2a29142919841 box5620_15_gram163_run16_eq (box5620_15_gram163_run24_eq)))

def box5620_15_gram163 : Tree 12 := .close 29 0x32103297928672a5a295219472934283824395a2a29142919841924175902190324042308130a193428340838043806243918291429140919031
private theorem box5620_15_gram163_checked : box5620_15_gram163.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram161_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram163_run (by decide +kernel)

def box5620_15_gram161 : Tree 12 := .split 58 0xa29595a2a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a295a293a16395a2a697a3978396819480947693a2937293a1939063984340919031 1 9 (53489150603170) box5620_15_gram162 box5620_15_gram163
private theorem box5620_15_gram161_checked : box5620_15_gram161.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram160_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram161_run box5620_15_gram161_left_eq box5620_15_gram161_right_eq box5620_15_gram162_checked box5620_15_gram163_checked

private def box5620_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram160_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a250a275903210a295a293a063906395a2603221303210a295a29395a2506260322130a697a39732967693a293))).map Grid.toRows)
private def box5620_15_gram164_run0 : Option (Grid 12) := box5620_15_gram164_run0Rows.map Grid.ofRows
private theorem box5620_15_gram164_run0_eq : (box5620_15_gram160_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a250a275903210a295a293a063906395a2603221303210a295a29395a2506260322130a697a39732967693a293)) = box5620_15_gram164_run0 := by decide +kernel

private def box5620_15_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram164_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a250a275903210a295a293a063906395a2603221303210a295a29395a2))).map Grid.toRows)
private def box5620_15_gram164_run8 : Option (Grid 12) := box5620_15_gram164_run8Rows.map Grid.ofRows
private theorem box5620_15_gram164_run8_eq : (box5620_15_gram164_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a250a275903210a295a293a063906395a2603221303210a295a29395a2)) = box5620_15_gram164_run8 := by decide +kernel

private def box5620_15_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram164_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a250a275903210a295a293a063))).map Grid.toRows)
private def box5620_15_gram164_run16 : Option (Grid 12) := box5620_15_gram164_run16Rows.map Grid.ofRows
private theorem box5620_15_gram164_run16_eq : (box5620_15_gram164_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a250a275903210a295a293a063)) = box5620_15_gram164_run16 := by decide +kernel

private def box5620_15_gram164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram164_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293))).map Grid.toRows)
private def box5620_15_gram164_run24 : Option (Grid 12) := box5620_15_gram164_run24Rows.map Grid.ofRows
private theorem box5620_15_gram164_run24_eq : (box5620_15_gram164_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293)) = box5620_15_gram164_run24 := by decide +kernel

private def box5620_15_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram164_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a2))).map Grid.toRows)
private def box5620_15_gram164_run32 : Option (Grid 12) := box5620_15_gram164_run32Rows.map Grid.ofRows
private theorem box5620_15_gram164_run32_eq : (box5620_15_gram164_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a2)) = box5620_15_gram164_run32 := by decide +kernel

private def box5620_15_gram164_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram164_run32.bind (run row5620Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5620_15_gram164_run40 : Option (Grid 12) := box5620_15_gram164_run40Rows.map Grid.ofRows
private theorem box5620_15_gram164_run40_eq : (box5620_15_gram164_run32.bind (run row5620Orientation.signs 2 0x72a5a295)) = box5620_15_gram164_run40 := by decide +kernel

private theorem box5620_15_gram164_run : box5620_15_gram160_right.bind (run row5620Orientation.signs 42 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a250a275903210a295a293a063906395a2603221303210a295a29395a2506260322130a697a39732967693a293) = box5620_15_gram164_run40 :=
  run_from_eq row5620Orientation.signs 8 34 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a250a275903210a295a293a063906395a2603221303210a295a29395a2506260322130a697a39732967693a293 box5620_15_gram164_run0_eq (run_from_eq row5620Orientation.signs 8 26 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a250a275903210a295a293a063906395a2603221303210a295a29395a2 box5620_15_gram164_run8_eq (run_from_eq row5620Orientation.signs 8 18 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a250a275903210a295a293a063 box5620_15_gram164_run16_eq (run_from_eq row5620Orientation.signs 8 10 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293 box5620_15_gram164_run24_eq (run_from_eq row5620Orientation.signs 8 2 0x72a5a295729395a275903210a297329772a595a2 box5620_15_gram164_run32_eq (box5620_15_gram164_run40_eq)))))

def box5620_15_gram164 : Tree 12 := .close 42 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a250a275903210a295a293a063906395a2603221303210a295a29395a2506260322130a697a39732967693a293
private theorem box5620_15_gram164_checked : box5620_15_gram164.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram160_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram164_run (by decide +kernel)

def box5620_15_gram160 : Tree 12 := .split 8 0xa29595a2a29595a2a29595a2a293a397 3 9 (-140350146490306) box5620_15_gram161 box5620_15_gram164
private theorem box5620_15_gram160_checked : box5620_15_gram160.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram159_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram160_run box5620_15_gram160_left_eq box5620_15_gram160_right_eq box5620_15_gram161_checked box5620_15_gram164_checked

private def box5620_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram159_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397))).map Grid.toRows)
private def box5620_15_gram165_run0 : Option (Grid 12) := box5620_15_gram165_run0Rows.map Grid.ofRows
private theorem box5620_15_gram165_run0_eq : (box5620_15_gram159_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397)) = box5620_15_gram165_run0 := by decide +kernel

private theorem box5620_15_gram165_run : box5620_15_gram159_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397) = box5620_15_gram165_run0 :=
  box5620_15_gram165_run0_eq

private def box5620_15_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram165_run0 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram165_left : Option (Grid 12) := box5620_15_gram165_leftRows.map Grid.ofRows
private theorem box5620_15_gram165_left_eq : splitChild? row5620Orientation.signs box5620_15_gram165_run0 0 0 3 9 (-140350146490306) false = box5620_15_gram165_left := by decide +kernel

private def box5620_15_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram165_run0 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram165_right : Option (Grid 12) := box5620_15_gram165_rightRows.map Grid.ofRows
private theorem box5620_15_gram165_right_eq : splitChild? row5620Orientation.signs box5620_15_gram165_run0 0 0 3 9 (-140350146490306) true = box5620_15_gram165_right := by decide +kernel

private def box5620_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram165_left.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a25062759065a7a29595a27590a295a06395a25062a295a293607395a2a697a39783967693a29382937293907390639843))).map Grid.toRows)
private def box5620_15_gram166_run0 : Option (Grid 12) := box5620_15_gram166_run0Rows.map Grid.ofRows
private theorem box5620_15_gram166_run0_eq : (box5620_15_gram165_left.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a25062759065a7a29595a27590a295a06395a25062a295a293607395a2a697a39783967693a29382937293907390639843)) = box5620_15_gram166_run0 := by decide +kernel

private def box5620_15_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram166_run0.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a25062759065a7a29595a27590a295a06395a25062a295a293607395a2a697a397))).map Grid.toRows)
private def box5620_15_gram166_run8 : Option (Grid 12) := box5620_15_gram166_run8Rows.map Grid.ofRows
private theorem box5620_15_gram166_run8_eq : (box5620_15_gram166_run0.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a25062759065a7a29595a27590a295a06395a25062a295a293607395a2a697a397)) = box5620_15_gram166_run8 := by decide +kernel

private def box5620_15_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram166_run8.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a25062759065a7a29595a27590a295a063))).map Grid.toRows)
private def box5620_15_gram166_run16 : Option (Grid 12) := box5620_15_gram166_run16Rows.map Grid.ofRows
private theorem box5620_15_gram166_run16_eq : (box5620_15_gram166_run8.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a25062759065a7a29595a27590a295a063)) = box5620_15_gram166_run16 := by decide +kernel

private def box5620_15_gram166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram166_run16.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a2))).map Grid.toRows)
private def box5620_15_gram166_run24 : Option (Grid 12) := box5620_15_gram166_run24Rows.map Grid.ofRows
private theorem box5620_15_gram166_run24_eq : (box5620_15_gram166_run16.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a2)) = box5620_15_gram166_run24 := by decide +kernel

private def box5620_15_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram166_run24.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a297))).map Grid.toRows)
private def box5620_15_gram166_run32 : Option (Grid 12) := box5620_15_gram166_run32Rows.map Grid.ofRows
private theorem box5620_15_gram166_run32_eq : (box5620_15_gram166_run24.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a297)) = box5620_15_gram166_run32 := by decide +kernel

private def box5620_15_gram166_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram166_run32.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7))).map Grid.toRows)
private def box5620_15_gram166_run40 : Option (Grid 12) := box5620_15_gram166_run40Rows.map Grid.ofRows
private theorem box5620_15_gram166_run40_eq : (box5620_15_gram166_run32.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7)) = box5620_15_gram166_run40 := by decide +kernel

private def box5620_15_gram166_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram166_run40.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a250627590))).map Grid.toRows)
private def box5620_15_gram166_run48 : Option (Grid 12) := box5620_15_gram166_run48Rows.map Grid.ofRows
private theorem box5620_15_gram166_run48_eq : (box5620_15_gram166_run40.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a250627590)) = box5620_15_gram166_run48 := by decide +kernel

private def box5620_15_gram166_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram166_run48.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062))).map Grid.toRows)
private def box5620_15_gram166_run56 : Option (Grid 12) := box5620_15_gram166_run56Rows.map Grid.ofRows
private theorem box5620_15_gram166_run56_eq : (box5620_15_gram166_run48.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062)) = box5620_15_gram166_run56 := by decide +kernel

private def box5620_15_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram166_run56.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a2))).map Grid.toRows)
private def box5620_15_gram166_run64 : Option (Grid 12) := box5620_15_gram166_run64Rows.map Grid.ofRows
private theorem box5620_15_gram166_run64_eq : (box5620_15_gram166_run56.bind (run row5620Orientation.signs 8 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a2)) = box5620_15_gram166_run64 := by decide +kernel

private def box5620_15_gram166_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram166_run64.bind (run row5620Orientation.signs 4 0x65a7a29772a5a295))).map Grid.toRows)
private def box5620_15_gram166_run72 : Option (Grid 12) := box5620_15_gram166_run72Rows.map Grid.ofRows
private theorem box5620_15_gram166_run72_eq : (box5620_15_gram166_run64.bind (run row5620Orientation.signs 4 0x65a7a29772a5a295)) = box5620_15_gram166_run72 := by decide +kernel

private theorem box5620_15_gram166_run : box5620_15_gram165_left.bind (run row5620Orientation.signs 76 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a25062759065a7a29595a27590a295a06395a25062a295a293607395a2a697a39783967693a29382937293907390639843) = box5620_15_gram166_run72 :=
  run_from_eq row5620Orientation.signs 8 68 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a25062759065a7a29595a27590a295a06395a25062a295a293607395a2a697a39783967693a29382937293907390639843 box5620_15_gram166_run0_eq (run_from_eq row5620Orientation.signs 8 60 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a25062759065a7a29595a27590a295a06395a25062a295a293607395a2a697a397 box5620_15_gram166_run8_eq (run_from_eq row5620Orientation.signs 8 52 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a25062759065a7a29595a27590a295a063 box5620_15_gram166_run16_eq (run_from_eq row5620Orientation.signs 8 44 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a2 box5620_15_gram166_run24_eq (run_from_eq row5620Orientation.signs 8 36 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a297 box5620_15_gram166_run32_eq (run_from_eq row5620Orientation.signs 8 28 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7 box5620_15_gram166_run40_eq (run_from_eq row5620Orientation.signs 8 20 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a250627590 box5620_15_gram166_run48_eq (run_from_eq row5620Orientation.signs 8 12 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062 box5620_15_gram166_run56_eq (run_from_eq row5620Orientation.signs 8 4 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a2 box5620_15_gram166_run64_eq (box5620_15_gram166_run72_eq)))))))))

private def box5620_15_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram166_run72 0 0 1 9 (53489150603170) false).map Grid.toRows)
private def box5620_15_gram166_left : Option (Grid 12) := box5620_15_gram166_leftRows.map Grid.ofRows
private theorem box5620_15_gram166_left_eq : splitChild? row5620Orientation.signs box5620_15_gram166_run72 0 0 1 9 (53489150603170) false = box5620_15_gram166_left := by decide +kernel

private def box5620_15_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram166_run72 0 0 1 9 (53489150603170) true).map Grid.toRows)
private def box5620_15_gram166_right : Option (Grid 12) := box5620_15_gram166_rightRows.map Grid.ofRows
private theorem box5620_15_gram166_right_eq : splitChild? row5620Orientation.signs box5620_15_gram166_run72 0 0 1 9 (53489150603170) true = box5620_15_gram166_right := by decide +kernel

private def box5620_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram166_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a275903210a297329772a5a2957293428395a2506275902190321065a7a29772a5a29595a25062439142914091903175902190))).map Grid.toRows)
private def box5620_15_gram167_run0 : Option (Grid 12) := box5620_15_gram167_run0Rows.map Grid.ofRows
private theorem box5620_15_gram167_run0_eq : (box5620_15_gram166_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a275903210a297329772a5a2957293428395a2506275902190321065a7a29772a5a29595a25062439142914091903175902190)) = box5620_15_gram167_run0 := by decide +kernel

private def box5620_15_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram167_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a275903210a297329772a5a2957293428395a2506275902190321065a7a29772a5a295))).map Grid.toRows)
private def box5620_15_gram167_run8 : Option (Grid 12) := box5620_15_gram167_run8Rows.map Grid.ofRows
private theorem box5620_15_gram167_run8_eq : (box5620_15_gram167_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a275903210a297329772a5a2957293428395a2506275902190321065a7a29772a5a295)) = box5620_15_gram167_run8 := by decide +kernel

private def box5620_15_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram167_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a275903210a297329772a5a2957293428395a2))).map Grid.toRows)
private def box5620_15_gram167_run16 : Option (Grid 12) := box5620_15_gram167_run16Rows.map Grid.ofRows
private theorem box5620_15_gram167_run16_eq : (box5620_15_gram167_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a275903210a297329772a5a2957293428395a2)) = box5620_15_gram167_run16 := by decide +kernel

private def box5620_15_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram167_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a27590))).map Grid.toRows)
private def box5620_15_gram167_run24 : Option (Grid 12) := box5620_15_gram167_run24Rows.map Grid.ofRows
private theorem box5620_15_gram167_run24_eq : (box5620_15_gram167_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a27590)) = box5620_15_gram167_run24 := by decide +kernel

private def box5620_15_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram167_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130))).map Grid.toRows)
private def box5620_15_gram167_run32 : Option (Grid 12) := box5620_15_gram167_run32Rows.map Grid.ofRows
private theorem box5620_15_gram167_run32_eq : (box5620_15_gram167_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130)) = box5620_15_gram167_run32 := by decide +kernel

private def box5620_15_gram167_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram167_run32.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283))).map Grid.toRows)
private def box5620_15_gram167_run40 : Option (Grid 12) := box5620_15_gram167_run40Rows.map Grid.ofRows
private theorem box5620_15_gram167_run40_eq : (box5620_15_gram167_run32.bind (run row5620Orientation.signs 8 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283)) = box5620_15_gram167_run40 := by decide +kernel

private def box5620_15_gram167_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram167_run40.bind (run row5620Orientation.signs 7 0x72a5a295729395a2924175902130))).map Grid.toRows)
private def box5620_15_gram167_run48 : Option (Grid 12) := box5620_15_gram167_run48Rows.map Grid.ofRows
private theorem box5620_15_gram167_run48_eq : (box5620_15_gram167_run40.bind (run row5620Orientation.signs 7 0x72a5a295729395a2924175902130)) = box5620_15_gram167_run48 := by decide +kernel

private theorem box5620_15_gram167_run : box5620_15_gram166_left.bind (run row5620Orientation.signs 55 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a275903210a297329772a5a2957293428395a2506275902190321065a7a29772a5a29595a25062439142914091903175902190) = box5620_15_gram167_run48 :=
  run_from_eq row5620Orientation.signs 8 47 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a275903210a297329772a5a2957293428395a2506275902190321065a7a29772a5a29595a25062439142914091903175902190 box5620_15_gram167_run0_eq (run_from_eq row5620Orientation.signs 8 39 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a275903210a297329772a5a2957293428395a2506275902190321065a7a29772a5a295 box5620_15_gram167_run8_eq (run_from_eq row5620Orientation.signs 8 31 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a275903210a297329772a5a2957293428395a2 box5620_15_gram167_run16_eq (run_from_eq row5620Orientation.signs 8 23 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a27590 box5620_15_gram167_run24_eq (run_from_eq row5620Orientation.signs 8 15 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130 box5620_15_gram167_run32_eq (run_from_eq row5620Orientation.signs 8 7 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283 box5620_15_gram167_run40_eq (box5620_15_gram167_run48_eq))))))

def box5620_15_gram167 : Tree 12 := .close 55 0x72a5a295729395a29241759021303210a2973297927672a5a29572934283824395a250a242919261759042302130a297329772a5a295729395a250a275903210a297329772a5a2957293428395a2506275902190321065a7a29772a5a29595a25062439142914091903175902190
private theorem box5620_15_gram167_checked : box5620_15_gram167.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram166_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram167_run (by decide +kernel)

private def box5620_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram166_right.bind (run row5620Orientation.signs 8 0x3120329772a5a295219472934283824395a2a29142917590219032404230a193428395a250624391429140919031))).map Grid.toRows)
private def box5620_15_gram168_run0 : Option (Grid 12) := box5620_15_gram168_run0Rows.map Grid.ofRows
private theorem box5620_15_gram168_run0_eq : (box5620_15_gram166_right.bind (run row5620Orientation.signs 8 0x3120329772a5a295219472934283824395a2a29142917590219032404230a193428395a250624391429140919031)) = box5620_15_gram168_run0 := by decide +kernel

private def box5620_15_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram168_run0.bind (run row5620Orientation.signs 8 0x3120329772a5a295219472934283824395a2a29142917590219032404230))).map Grid.toRows)
private def box5620_15_gram168_run8 : Option (Grid 12) := box5620_15_gram168_run8Rows.map Grid.ofRows
private theorem box5620_15_gram168_run8_eq : (box5620_15_gram168_run0.bind (run row5620Orientation.signs 8 0x3120329772a5a295219472934283824395a2a29142917590219032404230)) = box5620_15_gram168_run8 := by decide +kernel

private def box5620_15_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram168_run8.bind (run row5620Orientation.signs 7 0x3120329772a5a295219472934283))).map Grid.toRows)
private def box5620_15_gram168_run16 : Option (Grid 12) := box5620_15_gram168_run16Rows.map Grid.ofRows
private theorem box5620_15_gram168_run16_eq : (box5620_15_gram168_run8.bind (run row5620Orientation.signs 7 0x3120329772a5a295219472934283)) = box5620_15_gram168_run16 := by decide +kernel

private theorem box5620_15_gram168_run : box5620_15_gram166_right.bind (run row5620Orientation.signs 23 0x3120329772a5a295219472934283824395a2a29142917590219032404230a193428395a250624391429140919031) = box5620_15_gram168_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x3120329772a5a295219472934283824395a2a29142917590219032404230a193428395a250624391429140919031 box5620_15_gram168_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x3120329772a5a295219472934283824395a2a29142917590219032404230 box5620_15_gram168_run8_eq (box5620_15_gram168_run16_eq))

def box5620_15_gram168 : Tree 12 := .close 23 0x3120329772a5a295219472934283824395a2a29142917590219032404230a193428395a250624391429140919031
private theorem box5620_15_gram168_checked : box5620_15_gram168.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram166_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram168_run (by decide +kernel)

def box5620_15_gram166 : Tree 12 := .split 76 0x65a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29595a25062759065a7a29595a27590a295a06395a25062a295a293607395a2a697a39783967693a29382937293907390639843 1 9 (53489150603170) box5620_15_gram167 box5620_15_gram168
private theorem box5620_15_gram166_checked : box5620_15_gram166.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram165_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram166_run box5620_15_gram166_left_eq box5620_15_gram166_right_eq box5620_15_gram167_checked box5620_15_gram168_checked

private def box5620_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram165_right.bind (run row5620Orientation.signs 8 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a29395a2603275903210a295a2937293906395a25062603221303210a295a293a06395a2213065a7a697a39732967693a293))).map Grid.toRows)
private def box5620_15_gram169_run0 : Option (Grid 12) := box5620_15_gram169_run0Rows.map Grid.ofRows
private theorem box5620_15_gram169_run0_eq : (box5620_15_gram165_right.bind (run row5620Orientation.signs 8 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a29395a2603275903210a295a2937293906395a25062603221303210a295a293a06395a2213065a7a697a39732967693a293)) = box5620_15_gram169_run0 := by decide +kernel

private def box5620_15_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram169_run0.bind (run row5620Orientation.signs 8 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a29395a2603275903210a295a2937293906395a25062603221303210a295a293a063))).map Grid.toRows)
private def box5620_15_gram169_run8 : Option (Grid 12) := box5620_15_gram169_run8Rows.map Grid.ofRows
private theorem box5620_15_gram169_run8_eq : (box5620_15_gram169_run0.bind (run row5620Orientation.signs 8 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a29395a2603275903210a295a2937293906395a25062603221303210a295a293a063)) = box5620_15_gram169_run8 := by decide +kernel

private def box5620_15_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram169_run8.bind (run row5620Orientation.signs 8 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a29395a2603275903210a295a29372939063))).map Grid.toRows)
private def box5620_15_gram169_run16 : Option (Grid 12) := box5620_15_gram169_run16Rows.map Grid.ofRows
private theorem box5620_15_gram169_run16_eq : (box5620_15_gram169_run8.bind (run row5620Orientation.signs 8 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a29395a2603275903210a295a29372939063)) = box5620_15_gram169_run16 := by decide +kernel

private def box5620_15_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram169_run16.bind (run row5620Orientation.signs 8 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a293))).map Grid.toRows)
private def box5620_15_gram169_run24 : Option (Grid 12) := box5620_15_gram169_run24Rows.map Grid.ofRows
private theorem box5620_15_gram169_run24_eq : (box5620_15_gram169_run16.bind (run row5620Orientation.signs 8 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a293)) = box5620_15_gram169_run24 := by decide +kernel

private def box5620_15_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram169_run24.bind (run row5620Orientation.signs 8 0x973232103297927672a5a29595a275902130a297329772a5a2957293))).map Grid.toRows)
private def box5620_15_gram169_run32 : Option (Grid 12) := box5620_15_gram169_run32Rows.map Grid.ofRows
private theorem box5620_15_gram169_run32_eq : (box5620_15_gram169_run24.bind (run row5620Orientation.signs 8 0x973232103297927672a5a29595a275902130a297329772a5a2957293)) = box5620_15_gram169_run32 := by decide +kernel

private def box5620_15_gram169_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram169_run32.bind (run row5620Orientation.signs 6 0x973232103297927672a5a295))).map Grid.toRows)
private def box5620_15_gram169_run40 : Option (Grid 12) := box5620_15_gram169_run40Rows.map Grid.ofRows
private theorem box5620_15_gram169_run40_eq : (box5620_15_gram169_run32.bind (run row5620Orientation.signs 6 0x973232103297927672a5a295)) = box5620_15_gram169_run40 := by decide +kernel

private theorem box5620_15_gram169_run : box5620_15_gram165_right.bind (run row5620Orientation.signs 46 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a29395a2603275903210a295a2937293906395a25062603221303210a295a293a06395a2213065a7a697a39732967693a293) = box5620_15_gram169_run40 :=
  run_from_eq row5620Orientation.signs 8 38 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a29395a2603275903210a295a2937293906395a25062603221303210a295a293a06395a2213065a7a697a39732967693a293 box5620_15_gram169_run0_eq (run_from_eq row5620Orientation.signs 8 30 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a29395a2603275903210a295a2937293906395a25062603221303210a295a293a063 box5620_15_gram169_run8_eq (run_from_eq row5620Orientation.signs 8 22 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a29395a2603275903210a295a29372939063 box5620_15_gram169_run16_eq (run_from_eq row5620Orientation.signs 8 14 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a293 box5620_15_gram169_run24_eq (run_from_eq row5620Orientation.signs 8 6 0x973232103297927672a5a29595a275902130a297329772a5a2957293 box5620_15_gram169_run32_eq (box5620_15_gram169_run40_eq)))))

def box5620_15_gram169 : Tree 12 := .close 46 0x973232103297927672a5a29595a275902130a297329772a5a2957293906395a250a27590a29772a5a295a29395a2603275903210a295a2937293906395a25062603221303210a295a293a06395a2213065a7a697a39732967693a293
private theorem box5620_15_gram169_checked : box5620_15_gram169.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram165_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram169_run (by decide +kernel)

def box5620_15_gram165 : Tree 12 := .split 6 0xa29595a2a29595a2a293a397 3 9 (-140350146490306) box5620_15_gram166 box5620_15_gram169
private theorem box5620_15_gram165_checked : box5620_15_gram165.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram159_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram165_run box5620_15_gram165_left_eq box5620_15_gram165_right_eq box5620_15_gram166_checked box5620_15_gram169_checked

def box5620_15_gram159 : Tree 12 := .split 0 0x0 7 9 (-108548709445532) box5620_15_gram160 box5620_15_gram165
private theorem box5620_15_gram159_checked : box5620_15_gram159.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram151_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram159_run box5620_15_gram159_left_eq box5620_15_gram159_right_eq box5620_15_gram160_checked box5620_15_gram165_checked

def box5620_15_gram151 : Tree 12 := .split 11 0x50626032321021303210213032102130321021303296 1 9 (45618224386647) box5620_15_gram152 box5620_15_gram159
theorem box5620_15_gram151_checked : box5620_15_gram151.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram141_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram151_run box5620_15_gram151_left_eq box5620_15_gram151_right_eq box5620_15_gram152_checked box5620_15_gram159_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
