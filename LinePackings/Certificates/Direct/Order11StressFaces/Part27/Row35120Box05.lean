module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35120 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35120_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35120Pattern row35120Cuts (196367059260328, 196796924326324)))).map Grid.toRows)
private def box35120_5_start : Option (Grid 11) := box35120_5_startRows.map Grid.ofRows
private theorem box35120_5_start_eq : (some (angleStart row35120Pattern row35120Cuts (196367059260328, 196796924326324))) = box35120_5_start := by decide +kernel

private def box35120_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_start.bind (run row35120Orientation.signs 8 0x321021303210738561859583918380315031))).map Grid.toRows)
private def box35120_5_gram0_run0 : Option (Grid 11) := box35120_5_gram0_run0Rows.map Grid.ofRows
private theorem box35120_5_gram0_run0_eq : (box35120_5_start.bind (run row35120Orientation.signs 8 0x321021303210738561859583918380315031)) = box35120_5_gram0_run0 := by decide +kernel

private def box35120_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram0_run0.bind (run row35120Orientation.signs 1 0x3210))).map Grid.toRows)
private def box35120_5_gram0_run8 : Option (Grid 11) := box35120_5_gram0_run8Rows.map Grid.ofRows
private theorem box35120_5_gram0_run8_eq : (box35120_5_gram0_run0.bind (run row35120Orientation.signs 1 0x3210)) = box35120_5_gram0_run8 := by decide +kernel

private theorem box35120_5_gram0_run : box35120_5_start.bind (run row35120Orientation.signs 9 0x321021303210738561859583918380315031) = box35120_5_gram0_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x321021303210738561859583918380315031 box35120_5_gram0_run0_eq (box35120_5_gram0_run8_eq)

private def box35120_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram0_run8 0 0 0 7 (94653691289030) false).map Grid.toRows)
private def box35120_5_gram0_left : Option (Grid 11) := box35120_5_gram0_leftRows.map Grid.ofRows
private theorem box35120_5_gram0_left_eq : splitChild? row35120Orientation.signs box35120_5_gram0_run8 0 0 0 7 (94653691289030) false = box35120_5_gram0_left := by decide +kernel

private def box35120_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram0_run8 0 0 0 7 (94653691289030) true).map Grid.toRows)
private def box35120_5_gram0_right : Option (Grid 11) := box35120_5_gram0_rightRows.map Grid.ofRows
private theorem box35120_5_gram0_right_eq : splitChild? row35120Orientation.signs box35120_5_gram0_run8 0 0 0 7 (94653691289030) true = box35120_5_gram0_right := by decide +kernel

private def box35120_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram0_left.bind (run row35120Orientation.signs 3 0x849071909470))).map Grid.toRows)
private def box35120_5_gram1_run0 : Option (Grid 11) := box35120_5_gram1_run0Rows.map Grid.ofRows
private theorem box35120_5_gram1_run0_eq : (box35120_5_gram0_left.bind (run row35120Orientation.signs 3 0x849071909470)) = box35120_5_gram1_run0 := by decide +kernel

private theorem box35120_5_gram1_run : box35120_5_gram0_left.bind (run row35120Orientation.signs 3 0x849071909470) = box35120_5_gram1_run0 :=
  box35120_5_gram1_run0_eq

private def box35120_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram1_run0 0 0 3 7 (88265490778792) false).map Grid.toRows)
private def box35120_5_gram1_left : Option (Grid 11) := box35120_5_gram1_leftRows.map Grid.ofRows
private theorem box35120_5_gram1_left_eq : splitChild? row35120Orientation.signs box35120_5_gram1_run0 0 0 3 7 (88265490778792) false = box35120_5_gram1_left := by decide +kernel

private def box35120_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram1_run0 0 0 3 7 (88265490778792) true).map Grid.toRows)
private def box35120_5_gram1_right : Option (Grid 11) := box35120_5_gram1_rightRows.map Grid.ofRows
private theorem box35120_5_gram1_right_eq : splitChild? row35120Orientation.signs box35120_5_gram1_run0 0 0 3 7 (88265490778792) true = box35120_5_gram1_right := by decide +kernel

private def box35120_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram1_left.bind (run row35120Orientation.signs 8 0x63209283825332505273507375817130))).map Grid.toRows)
private def box35120_5_gram2_run0 : Option (Grid 11) := box35120_5_gram2_run0Rows.map Grid.ofRows
private theorem box35120_5_gram2_run0_eq : (box35120_5_gram1_left.bind (run row35120Orientation.signs 8 0x63209283825332505273507375817130)) = box35120_5_gram2_run0 := by decide +kernel

private theorem box35120_5_gram2_run : box35120_5_gram1_left.bind (run row35120Orientation.signs 8 0x63209283825332505273507375817130) = box35120_5_gram2_run0 :=
  box35120_5_gram2_run0_eq

private def box35120_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram2_run0 0 0 0 7 (43582074770383) false).map Grid.toRows)
private def box35120_5_gram2_left : Option (Grid 11) := box35120_5_gram2_leftRows.map Grid.ofRows
private theorem box35120_5_gram2_left_eq : splitChild? row35120Orientation.signs box35120_5_gram2_run0 0 0 0 7 (43582074770383) false = box35120_5_gram2_left := by decide +kernel

private def box35120_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram2_run0 0 0 0 7 (43582074770383) true).map Grid.toRows)
private def box35120_5_gram2_right : Option (Grid 11) := box35120_5_gram2_rightRows.map Grid.ofRows
private theorem box35120_5_gram2_right_eq : splitChild? row35120Orientation.signs box35120_5_gram2_run0 0 0 0 7 (43582074770383) true = box35120_5_gram2_right := by decide +kernel

private def box35120_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram2_left.bind (run row35120Orientation.signs 8 0x90a4a062a291a2818251a03121306097a394a194765392539470437092703270))).map Grid.toRows)
private def box35120_5_gram3_run0 : Option (Grid 11) := box35120_5_gram3_run0Rows.map Grid.ofRows
private theorem box35120_5_gram3_run0_eq : (box35120_5_gram2_left.bind (run row35120Orientation.signs 8 0x90a4a062a291a2818251a03121306097a394a194765392539470437092703270)) = box35120_5_gram3_run0 := by decide +kernel

private def box35120_5_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram3_run0.bind (run row35120Orientation.signs 8 0x90a4a062a291a2818251a03121306097))).map Grid.toRows)
private def box35120_5_gram3_run8 : Option (Grid 11) := box35120_5_gram3_run8Rows.map Grid.ofRows
private theorem box35120_5_gram3_run8_eq : (box35120_5_gram3_run0.bind (run row35120Orientation.signs 8 0x90a4a062a291a2818251a03121306097)) = box35120_5_gram3_run8 := by decide +kernel

private theorem box35120_5_gram3_run : box35120_5_gram2_left.bind (run row35120Orientation.signs 16 0x90a4a062a291a2818251a03121306097a394a194765392539470437092703270) = box35120_5_gram3_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x90a4a062a291a2818251a03121306097a394a194765392539470437092703270 box35120_5_gram3_run0_eq (box35120_5_gram3_run8_eq)

def box35120_5_gram3 : Tree 11 := .close 16 0x90a4a062a291a2818251a03121306097a394a194765392539470437092703270
private theorem box35120_5_gram3_checked : box35120_5_gram3.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box35120_5_gram3_run (by decide +kernel)

private def box35120_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram2_right.bind (run row35120Orientation.signs 8 0xa296a29596a4a2535290967064709270764064a9609794a692a6a59696a47653a25396706470637064a96097a5969573527376537581967094706370609771849073765375817130))).map Grid.toRows)
private def box35120_5_gram4_run0 : Option (Grid 11) := box35120_5_gram4_run0Rows.map Grid.ofRows
private theorem box35120_5_gram4_run0_eq : (box35120_5_gram2_right.bind (run row35120Orientation.signs 8 0xa296a29596a4a2535290967064709270764064a9609794a692a6a59696a47653a25396706470637064a96097a5969573527376537581967094706370609771849073765375817130)) = box35120_5_gram4_run0 := by decide +kernel

private def box35120_5_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram4_run0.bind (run row35120Orientation.signs 8 0xa296a29596a4a2535290967064709270764064a9609794a692a6a59696a47653a25396706470637064a96097a59695735273765375819670))).map Grid.toRows)
private def box35120_5_gram4_run8 : Option (Grid 11) := box35120_5_gram4_run8Rows.map Grid.ofRows
private theorem box35120_5_gram4_run8_eq : (box35120_5_gram4_run0.bind (run row35120Orientation.signs 8 0xa296a29596a4a2535290967064709270764064a9609794a692a6a59696a47653a25396706470637064a96097a59695735273765375819670)) = box35120_5_gram4_run8 := by decide +kernel

private def box35120_5_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram4_run8.bind (run row35120Orientation.signs 8 0xa296a29596a4a2535290967064709270764064a9609794a692a6a59696a47653a253967064706370))).map Grid.toRows)
private def box35120_5_gram4_run16 : Option (Grid 11) := box35120_5_gram4_run16Rows.map Grid.ofRows
private theorem box35120_5_gram4_run16_eq : (box35120_5_gram4_run8.bind (run row35120Orientation.signs 8 0xa296a29596a4a2535290967064709270764064a9609794a692a6a59696a47653a253967064706370)) = box35120_5_gram4_run16 := by decide +kernel

private def box35120_5_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram4_run16.bind (run row35120Orientation.signs 8 0xa296a29596a4a2535290967064709270764064a9609794a6))).map Grid.toRows)
private def box35120_5_gram4_run24 : Option (Grid 11) := box35120_5_gram4_run24Rows.map Grid.ofRows
private theorem box35120_5_gram4_run24_eq : (box35120_5_gram4_run16.bind (run row35120Orientation.signs 8 0xa296a29596a4a2535290967064709270764064a9609794a6)) = box35120_5_gram4_run24 := by decide +kernel

private def box35120_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram4_run24.bind (run row35120Orientation.signs 4 0xa296a29596a4a253))).map Grid.toRows)
private def box35120_5_gram4_run32 : Option (Grid 11) := box35120_5_gram4_run32Rows.map Grid.ofRows
private theorem box35120_5_gram4_run32_eq : (box35120_5_gram4_run24.bind (run row35120Orientation.signs 4 0xa296a29596a4a253)) = box35120_5_gram4_run32 := by decide +kernel

private theorem box35120_5_gram4_run : box35120_5_gram2_right.bind (run row35120Orientation.signs 36 0xa296a29596a4a2535290967064709270764064a9609794a692a6a59696a47653a25396706470637064a96097a5969573527376537581967094706370609771849073765375817130) = box35120_5_gram4_run32 :=
  run_from_eq row35120Orientation.signs 8 28 0xa296a29596a4a2535290967064709270764064a9609794a692a6a59696a47653a25396706470637064a96097a5969573527376537581967094706370609771849073765375817130 box35120_5_gram4_run0_eq (run_from_eq row35120Orientation.signs 8 20 0xa296a29596a4a2535290967064709270764064a9609794a692a6a59696a47653a25396706470637064a96097a59695735273765375819670 box35120_5_gram4_run8_eq (run_from_eq row35120Orientation.signs 8 12 0xa296a29596a4a2535290967064709270764064a9609794a692a6a59696a47653a253967064706370 box35120_5_gram4_run16_eq (run_from_eq row35120Orientation.signs 8 4 0xa296a29596a4a2535290967064709270764064a9609794a6 box35120_5_gram4_run24_eq (box35120_5_gram4_run32_eq))))

def box35120_5_gram4 : Tree 11 := .close 36 0xa296a29596a4a2535290967064709270764064a9609794a692a6a59696a47653a25396706470637064a96097a5969573527376537581967094706370609771849073765375817130
private theorem box35120_5_gram4_checked : box35120_5_gram4.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box35120_5_gram4_run (by decide +kernel)

def box35120_5_gram2 : Tree 11 := .split 8 0x63209283825332505273507375817130 0 7 (43582074770383) box35120_5_gram3 box35120_5_gram4
private theorem box35120_5_gram2_checked : box35120_5_gram2.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box35120_5_gram2_run box35120_5_gram2_left_eq box35120_5_gram2_right_eq box35120_5_gram3_checked box35120_5_gram4_checked

private def box35120_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram1_right.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a194719380737653947021307320632032109281408160219180847021303210807375817381213071939283708382533270))).map Grid.toRows)
private def box35120_5_gram5_run0 : Option (Grid 11) := box35120_5_gram5_run0Rows.map Grid.ofRows
private theorem box35120_5_gram5_run0_eq : (box35120_5_gram1_right.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a194719380737653947021307320632032109281408160219180847021303210807375817381213071939283708382533270)) = box35120_5_gram5_run0 := by decide +kernel

private def box35120_5_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram5_run0.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a1947193807376539470213073206320321092814081602191808470213032108073))).map Grid.toRows)
private def box35120_5_gram5_run8 : Option (Grid 11) := box35120_5_gram5_run8Rows.map Grid.ofRows
private theorem box35120_5_gram5_run8_eq : (box35120_5_gram5_run0.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a1947193807376539470213073206320321092814081602191808470213032108073)) = box35120_5_gram5_run8 := by decide +kernel

private def box35120_5_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram5_run8.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a19471938073765394702130732063203210))).map Grid.toRows)
private def box35120_5_gram5_run16 : Option (Grid 11) := box35120_5_gram5_run16Rows.map Grid.ofRows
private theorem box35120_5_gram5_run16_eq : (box35120_5_gram5_run8.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a19471938073765394702130732063203210)) = box35120_5_gram5_run16 := by decide +kernel

private def box35120_5_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram5_run16.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a194))).map Grid.toRows)
private def box35120_5_gram5_run24 : Option (Grid 11) := box35120_5_gram5_run24Rows.map Grid.ofRows
private theorem box35120_5_gram5_run24_eq : (box35120_5_gram5_run16.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a194)) = box35120_5_gram5_run24 := by decide +kernel

private def box35120_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram5_run24.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a791528142814081827163219180))).map Grid.toRows)
private def box35120_5_gram5_run32 : Option (Grid 11) := box35120_5_gram5_run32Rows.map Grid.ofRows
private theorem box35120_5_gram5_run32_eq : (box35120_5_gram5_run24.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a791528142814081827163219180)) = box35120_5_gram5_run32 := by decide +kernel

private def box35120_5_gram5_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram5_run32.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a274807376539253))).map Grid.toRows)
private def box35120_5_gram5_run40 : Option (Grid 11) := box35120_5_gram5_run40Rows.map Grid.ofRows
private theorem box35120_5_gram5_run40_eq : (box35120_5_gram5_run32.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a0419180947084702130609792a6a194a274807376539253)) = box35120_5_gram5_run40 := by decide +kernel

private def box35120_5_gram5_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram5_run40.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a041918094708470))).map Grid.toRows)
private def box35120_5_gram5_run48 : Option (Grid 11) := box35120_5_gram5_run48Rows.map Grid.ofRows
private theorem box35120_5_gram5_run48_eq : (box35120_5_gram5_run40.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a041918094708470)) = box35120_5_gram5_run48 := by decide +kernel

private theorem box35120_5_gram5_run : box35120_5_gram1_right.bind (run row35120Orientation.signs 56 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a194719380737653947021307320632032109281408160219180847021303210807375817381213071939283708382533270) = box35120_5_gram5_run48 :=
  run_from_eq row35120Orientation.signs 8 48 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a194719380737653947021307320632032109281408160219180847021303210807375817381213071939283708382533270 box35120_5_gram5_run0_eq (run_from_eq row35120Orientation.signs 8 40 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a1947193807376539470213073206320321092814081602191808470213032108073 box35120_5_gram5_run8_eq (run_from_eq row35120Orientation.signs 8 32 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a19471938073765394702130732063203210 box35120_5_gram5_run16_eq (run_from_eq row35120Orientation.signs 8 24 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a194 box35120_5_gram5_run24_eq (run_from_eq row35120Orientation.signs 8 16 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a791528142814081827163219180 box35120_5_gram5_run32_eq (run_from_eq row35120Orientation.signs 8 8 0x90a4a062a2914081a0419180947084702130609792a6a194a274807376539253 box35120_5_gram5_run40_eq (box35120_5_gram5_run48_eq))))))

def box35120_5_gram5 : Tree 11 := .close 56 0x90a4a062a2914081a0419180947084702130609792a6a194a2748073765392537032a7915281428140818271632191809670847032702130732063203210a194719380737653947021307320632032109281408160219180847021303210807375817381213071939283708382533270
private theorem box35120_5_gram5_checked : box35120_5_gram5.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box35120_5_gram5_run (by decide +kernel)

def box35120_5_gram1 : Tree 11 := .split 3 0x849071909470 3 7 (88265490778792) box35120_5_gram2 box35120_5_gram5
private theorem box35120_5_gram1_checked : box35120_5_gram1.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box35120_5_gram1_run box35120_5_gram1_left_eq box35120_5_gram1_right_eq box35120_5_gram2_checked box35120_5_gram5_checked

private def box35120_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram0_right.bind (run row35120Orientation.signs 1 0x6072))).map Grid.toRows)
private def box35120_5_gram6_run0 : Option (Grid 11) := box35120_5_gram6_run0Rows.map Grid.ofRows
private theorem box35120_5_gram6_run0_eq : (box35120_5_gram0_right.bind (run row35120Orientation.signs 1 0x6072)) = box35120_5_gram6_run0 := by decide +kernel

private theorem box35120_5_gram6_run : box35120_5_gram0_right.bind (run row35120Orientation.signs 1 0x6072) = box35120_5_gram6_run0 :=
  box35120_5_gram6_run0_eq

private def box35120_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram6_run0 0 0 3 7 (101996588011663) false).map Grid.toRows)
private def box35120_5_gram6_left : Option (Grid 11) := box35120_5_gram6_leftRows.map Grid.ofRows
private theorem box35120_5_gram6_left_eq : splitChild? row35120Orientation.signs box35120_5_gram6_run0 0 0 3 7 (101996588011663) false = box35120_5_gram6_left := by decide +kernel

private def box35120_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram6_run0 0 0 3 7 (101996588011663) true).map Grid.toRows)
private def box35120_5_gram6_right : Option (Grid 11) := box35120_5_gram6_rightRows.map Grid.ofRows
private theorem box35120_5_gram6_right_eq : splitChild? row35120Orientation.signs box35120_5_gram6_run0 0 0 3 7 (101996588011663) true = box35120_5_gram6_right := by decide +kernel

private def box35120_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram6_left.bind (run row35120Orientation.signs 1 0x7583))).map Grid.toRows)
private def box35120_5_gram7_run0 : Option (Grid 11) := box35120_5_gram7_run0Rows.map Grid.ofRows
private theorem box35120_5_gram7_run0_eq : (box35120_5_gram6_left.bind (run row35120Orientation.signs 1 0x7583)) = box35120_5_gram7_run0 := by decide +kernel

private theorem box35120_5_gram7_run : box35120_5_gram6_left.bind (run row35120Orientation.signs 1 0x7583) = box35120_5_gram7_run0 :=
  box35120_5_gram7_run0_eq

private def box35120_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram7_run0 0 0 0 7 (145725307807677) false).map Grid.toRows)
private def box35120_5_gram7_left : Option (Grid 11) := box35120_5_gram7_leftRows.map Grid.ofRows
private theorem box35120_5_gram7_left_eq : splitChild? row35120Orientation.signs box35120_5_gram7_run0 0 0 0 7 (145725307807677) false = box35120_5_gram7_left := by decide +kernel

private def box35120_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram7_run0 0 0 0 7 (145725307807677) true).map Grid.toRows)
private def box35120_5_gram7_right : Option (Grid 11) := box35120_5_gram7_rightRows.map Grid.ofRows
private theorem box35120_5_gram7_right_eq : splitChild? row35120Orientation.signs box35120_5_gram7_run0 0 0 0 7 (145725307807677) true = box35120_5_gram7_right := by decide +kernel

private def box35120_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram7_left.bind (run row35120Orientation.signs 4 0x7653632092838270))).map Grid.toRows)
private def box35120_5_gram8_run0 : Option (Grid 11) := box35120_5_gram8_run0Rows.map Grid.ofRows
private theorem box35120_5_gram8_run0_eq : (box35120_5_gram7_left.bind (run row35120Orientation.signs 4 0x7653632092838270)) = box35120_5_gram8_run0 := by decide +kernel

private theorem box35120_5_gram8_run : box35120_5_gram7_left.bind (run row35120Orientation.signs 4 0x7653632092838270) = box35120_5_gram8_run0 :=
  box35120_5_gram8_run0_eq

private def box35120_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram8_run0 0 0 3 7 (55223652896696) false).map Grid.toRows)
private def box35120_5_gram8_left : Option (Grid 11) := box35120_5_gram8_leftRows.map Grid.ofRows
private theorem box35120_5_gram8_left_eq : splitChild? row35120Orientation.signs box35120_5_gram8_run0 0 0 3 7 (55223652896696) false = box35120_5_gram8_left := by decide +kernel

private def box35120_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram8_run0 0 0 3 7 (55223652896696) true).map Grid.toRows)
private def box35120_5_gram8_right : Option (Grid 11) := box35120_5_gram8_rightRows.map Grid.ofRows
private theorem box35120_5_gram8_right_eq : splitChild? row35120Orientation.signs box35120_5_gram8_run0 0 0 3 7 (55223652896696) true = box35120_5_gram8_right := by decide +kernel

private def box35120_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram8_left.bind (run row35120Orientation.signs 8 0x32a5a395a593a352a596957352739670327060977685758390838073))).map Grid.toRows)
private def box35120_5_gram9_run0 : Option (Grid 11) := box35120_5_gram9_run0Rows.map Grid.ofRows
private theorem box35120_5_gram9_run0_eq : (box35120_5_gram8_left.bind (run row35120Orientation.signs 8 0x32a5a395a593a352a596957352739670327060977685758390838073)) = box35120_5_gram9_run0 := by decide +kernel

private def box35120_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram9_run0.bind (run row35120Orientation.signs 6 0x32a5a395a593a352a5969573))).map Grid.toRows)
private def box35120_5_gram9_run8 : Option (Grid 11) := box35120_5_gram9_run8Rows.map Grid.ofRows
private theorem box35120_5_gram9_run8_eq : (box35120_5_gram9_run0.bind (run row35120Orientation.signs 6 0x32a5a395a593a352a5969573)) = box35120_5_gram9_run8 := by decide +kernel

private theorem box35120_5_gram9_run : box35120_5_gram8_left.bind (run row35120Orientation.signs 14 0x32a5a395a593a352a596957352739670327060977685758390838073) = box35120_5_gram9_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x32a5a395a593a352a596957352739670327060977685758390838073 box35120_5_gram9_run0_eq (box35120_5_gram9_run8_eq)

def box35120_5_gram9 : Tree 11 := .close 14 0x32a5a395a593a352a596957352739670327060977685758390838073
private theorem box35120_5_gram9_checked : box35120_5_gram9.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box35120_5_gram9_run (by decide +kernel)

private def box35120_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram8_right.bind (run row35120Orientation.signs 8 0x7320329792a6a253a596967092707620609797839573527376536372758132707130))).map Grid.toRows)
private def box35120_5_gram10_run0 : Option (Grid 11) := box35120_5_gram10_run0Rows.map Grid.ofRows
private theorem box35120_5_gram10_run0_eq : (box35120_5_gram8_right.bind (run row35120Orientation.signs 8 0x7320329792a6a253a596967092707620609797839573527376536372758132707130)) = box35120_5_gram10_run0 := by decide +kernel

private def box35120_5_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram10_run0.bind (run row35120Orientation.signs 8 0x7320329792a6a253a5969670927076206097))).map Grid.toRows)
private def box35120_5_gram10_run8 : Option (Grid 11) := box35120_5_gram10_run8Rows.map Grid.ofRows
private theorem box35120_5_gram10_run8_eq : (box35120_5_gram10_run0.bind (run row35120Orientation.signs 8 0x7320329792a6a253a5969670927076206097)) = box35120_5_gram10_run8 := by decide +kernel

private def box35120_5_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram10_run8.bind (run row35120Orientation.signs 1 0x7320))).map Grid.toRows)
private def box35120_5_gram10_run16 : Option (Grid 11) := box35120_5_gram10_run16Rows.map Grid.ofRows
private theorem box35120_5_gram10_run16_eq : (box35120_5_gram10_run8.bind (run row35120Orientation.signs 1 0x7320)) = box35120_5_gram10_run16 := by decide +kernel

private theorem box35120_5_gram10_run : box35120_5_gram8_right.bind (run row35120Orientation.signs 17 0x7320329792a6a253a596967092707620609797839573527376536372758132707130) = box35120_5_gram10_run16 :=
  run_from_eq row35120Orientation.signs 8 9 0x7320329792a6a253a596967092707620609797839573527376536372758132707130 box35120_5_gram10_run0_eq (run_from_eq row35120Orientation.signs 8 1 0x7320329792a6a253a5969670927076206097 box35120_5_gram10_run8_eq (box35120_5_gram10_run16_eq))

def box35120_5_gram10 : Tree 11 := .close 17 0x7320329792a6a253a596967092707620609797839573527376536372758132707130
private theorem box35120_5_gram10_checked : box35120_5_gram10.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box35120_5_gram10_run (by decide +kernel)

def box35120_5_gram8 : Tree 11 := .split 4 0x7653632092838270 3 7 (55223652896696) box35120_5_gram9 box35120_5_gram10
private theorem box35120_5_gram8_checked : box35120_5_gram8.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box35120_5_gram8_run box35120_5_gram8_left_eq box35120_5_gram8_right_eq box35120_5_gram9_checked box35120_5_gram10_checked

private def box35120_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram7_right.bind (run row35120Orientation.signs 8 0x7653607263207653607263207653607273817190327063209173765360727381719032706320908380737653))).map Grid.toRows)
private def box35120_5_gram11_run0 : Option (Grid 11) := box35120_5_gram11_run0Rows.map Grid.ofRows
private theorem box35120_5_gram11_run0_eq : (box35120_5_gram7_right.bind (run row35120Orientation.signs 8 0x7653607263207653607263207653607273817190327063209173765360727381719032706320908380737653)) = box35120_5_gram11_run0 := by decide +kernel

private def box35120_5_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram11_run0.bind (run row35120Orientation.signs 8 0x76536072632076536072632076536072738171903270632091737653))).map Grid.toRows)
private def box35120_5_gram11_run8 : Option (Grid 11) := box35120_5_gram11_run8Rows.map Grid.ofRows
private theorem box35120_5_gram11_run8_eq : (box35120_5_gram11_run0.bind (run row35120Orientation.signs 8 0x76536072632076536072632076536072738171903270632091737653)) = box35120_5_gram11_run8 := by decide +kernel

private def box35120_5_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram11_run8.bind (run row35120Orientation.signs 6 0x765360726320765360726320))).map Grid.toRows)
private def box35120_5_gram11_run16 : Option (Grid 11) := box35120_5_gram11_run16Rows.map Grid.ofRows
private theorem box35120_5_gram11_run16_eq : (box35120_5_gram11_run8.bind (run row35120Orientation.signs 6 0x765360726320765360726320)) = box35120_5_gram11_run16 := by decide +kernel

private theorem box35120_5_gram11_run : box35120_5_gram7_right.bind (run row35120Orientation.signs 22 0x7653607263207653607263207653607273817190327063209173765360727381719032706320908380737653) = box35120_5_gram11_run16 :=
  run_from_eq row35120Orientation.signs 8 14 0x7653607263207653607263207653607273817190327063209173765360727381719032706320908380737653 box35120_5_gram11_run0_eq (run_from_eq row35120Orientation.signs 8 6 0x76536072632076536072632076536072738171903270632091737653 box35120_5_gram11_run8_eq (box35120_5_gram11_run16_eq))

private def box35120_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram11_run16 0 0 3 7 (62858656040759) false).map Grid.toRows)
private def box35120_5_gram11_left : Option (Grid 11) := box35120_5_gram11_leftRows.map Grid.ofRows
private theorem box35120_5_gram11_left_eq : splitChild? row35120Orientation.signs box35120_5_gram11_run16 0 0 3 7 (62858656040759) false = box35120_5_gram11_left := by decide +kernel

private def box35120_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram11_run16 0 0 3 7 (62858656040759) true).map Grid.toRows)
private def box35120_5_gram11_right : Option (Grid 11) := box35120_5_gram11_rightRows.map Grid.ofRows
private theorem box35120_5_gram11_right_eq : splitChild? row35120Orientation.signs box35120_5_gram11_run16 0 0 3 7 (62858656040759) true = box35120_5_gram11_right := by decide +kernel

private def box35120_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram11_left.bind (run row35120Orientation.signs 8 0x975375817190956096505098609796857685978375839083708395739173807386536072703232706320))).map Grid.toRows)
private def box35120_5_gram12_run0 : Option (Grid 11) := box35120_5_gram12_run0Rows.map Grid.ofRows
private theorem box35120_5_gram12_run0_eq : (box35120_5_gram11_left.bind (run row35120Orientation.signs 8 0x975375817190956096505098609796857685978375839083708395739173807386536072703232706320)) = box35120_5_gram12_run0 := by decide +kernel

private def box35120_5_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram12_run0.bind (run row35120Orientation.signs 8 0x9753758171909560965050986097968576859783758390837083))).map Grid.toRows)
private def box35120_5_gram12_run8 : Option (Grid 11) := box35120_5_gram12_run8Rows.map Grid.ofRows
private theorem box35120_5_gram12_run8_eq : (box35120_5_gram12_run0.bind (run row35120Orientation.signs 8 0x9753758171909560965050986097968576859783758390837083)) = box35120_5_gram12_run8 := by decide +kernel

private def box35120_5_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram12_run8.bind (run row35120Orientation.signs 5 0x97537581719095609650))).map Grid.toRows)
private def box35120_5_gram12_run16 : Option (Grid 11) := box35120_5_gram12_run16Rows.map Grid.ofRows
private theorem box35120_5_gram12_run16_eq : (box35120_5_gram12_run8.bind (run row35120Orientation.signs 5 0x97537581719095609650)) = box35120_5_gram12_run16 := by decide +kernel

private theorem box35120_5_gram12_run : box35120_5_gram11_left.bind (run row35120Orientation.signs 21 0x975375817190956096505098609796857685978375839083708395739173807386536072703232706320) = box35120_5_gram12_run16 :=
  run_from_eq row35120Orientation.signs 8 13 0x975375817190956096505098609796857685978375839083708395739173807386536072703232706320 box35120_5_gram12_run0_eq (run_from_eq row35120Orientation.signs 8 5 0x9753758171909560965050986097968576859783758390837083 box35120_5_gram12_run8_eq (box35120_5_gram12_run16_eq))

def box35120_5_gram12 : Tree 11 := .close 21 0x975375817190956096505098609796857685978375839083708395739173807386536072703232706320
private theorem box35120_5_gram12_checked : box35120_5_gram12.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box35120_5_gram12_run (by decide +kernel)

private def box35120_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram11_right.bind (run row35120Orientation.signs 8 0x76536372978392839083957380737653825363723270))).map Grid.toRows)
private def box35120_5_gram13_run0 : Option (Grid 11) := box35120_5_gram13_run0Rows.map Grid.ofRows
private theorem box35120_5_gram13_run0_eq : (box35120_5_gram11_right.bind (run row35120Orientation.signs 8 0x76536372978392839083957380737653825363723270)) = box35120_5_gram13_run0 := by decide +kernel

private def box35120_5_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram13_run0.bind (run row35120Orientation.signs 3 0x765363729783))).map Grid.toRows)
private def box35120_5_gram13_run8 : Option (Grid 11) := box35120_5_gram13_run8Rows.map Grid.ofRows
private theorem box35120_5_gram13_run8_eq : (box35120_5_gram13_run0.bind (run row35120Orientation.signs 3 0x765363729783)) = box35120_5_gram13_run8 := by decide +kernel

private theorem box35120_5_gram13_run : box35120_5_gram11_right.bind (run row35120Orientation.signs 11 0x76536372978392839083957380737653825363723270) = box35120_5_gram13_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x76536372978392839083957380737653825363723270 box35120_5_gram13_run0_eq (box35120_5_gram13_run8_eq)

private def box35120_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram13_run8 0 0 0 7 (171261116067000) false).map Grid.toRows)
private def box35120_5_gram13_left : Option (Grid 11) := box35120_5_gram13_leftRows.map Grid.ofRows
private theorem box35120_5_gram13_left_eq : splitChild? row35120Orientation.signs box35120_5_gram13_run8 0 0 0 7 (171261116067000) false = box35120_5_gram13_left := by decide +kernel

private def box35120_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram13_run8 0 0 0 7 (171261116067000) true).map Grid.toRows)
private def box35120_5_gram13_right : Option (Grid 11) := box35120_5_gram13_rightRows.map Grid.ofRows
private theorem box35120_5_gram13_right_eq : splitChild? row35120Orientation.signs box35120_5_gram13_run8 0 0 0 7 (171261116067000) true = box35120_5_gram13_right := by decide +kernel

private def box35120_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram13_left.bind (run row35120Orientation.signs 6 0x92a6a253a596527396709270))).map Grid.toRows)
private def box35120_5_gram14_run0 : Option (Grid 11) := box35120_5_gram14_run0Rows.map Grid.ofRows
private theorem box35120_5_gram14_run0_eq : (box35120_5_gram13_left.bind (run row35120Orientation.signs 6 0x92a6a253a596527396709270)) = box35120_5_gram14_run0 := by decide +kernel

private theorem box35120_5_gram14_run : box35120_5_gram13_left.bind (run row35120Orientation.signs 6 0x92a6a253a596527396709270) = box35120_5_gram14_run0 :=
  box35120_5_gram14_run0_eq

def box35120_5_gram14 : Tree 11 := .close 6 0x92a6a253a596527396709270
private theorem box35120_5_gram14_checked : box35120_5_gram14.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box35120_5_gram14_run (by decide +kernel)

private def box35120_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram13_right.bind (run row35120Orientation.signs 8 0x92a6a253a596927096505098908395735273807360727581719096703270))).map Grid.toRows)
private def box35120_5_gram15_run0 : Option (Grid 11) := box35120_5_gram15_run0Rows.map Grid.ofRows
private theorem box35120_5_gram15_run0_eq : (box35120_5_gram13_right.bind (run row35120Orientation.signs 8 0x92a6a253a596927096505098908395735273807360727581719096703270)) = box35120_5_gram15_run0 := by decide +kernel

private def box35120_5_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram15_run0.bind (run row35120Orientation.signs 7 0x92a6a253a5969270965050989083))).map Grid.toRows)
private def box35120_5_gram15_run8 : Option (Grid 11) := box35120_5_gram15_run8Rows.map Grid.ofRows
private theorem box35120_5_gram15_run8_eq : (box35120_5_gram15_run0.bind (run row35120Orientation.signs 7 0x92a6a253a5969270965050989083)) = box35120_5_gram15_run8 := by decide +kernel

private theorem box35120_5_gram15_run : box35120_5_gram13_right.bind (run row35120Orientation.signs 15 0x92a6a253a596927096505098908395735273807360727581719096703270) = box35120_5_gram15_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x92a6a253a596927096505098908395735273807360727581719096703270 box35120_5_gram15_run0_eq (box35120_5_gram15_run8_eq)

def box35120_5_gram15 : Tree 11 := .close 15 0x92a6a253a596927096505098908395735273807360727581719096703270
private theorem box35120_5_gram15_checked : box35120_5_gram15.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box35120_5_gram15_run (by decide +kernel)

def box35120_5_gram13 : Tree 11 := .split 11 0x76536372978392839083957380737653825363723270 0 7 (171261116067000) box35120_5_gram14 box35120_5_gram15
private theorem box35120_5_gram13_checked : box35120_5_gram13.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box35120_5_gram13_run box35120_5_gram13_left_eq box35120_5_gram13_right_eq box35120_5_gram14_checked box35120_5_gram15_checked

def box35120_5_gram11 : Tree 11 := .split 22 0x7653607263207653607263207653607273817190327063209173765360727381719032706320908380737653 3 7 (62858656040759) box35120_5_gram12 box35120_5_gram13
private theorem box35120_5_gram11_checked : box35120_5_gram11.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box35120_5_gram11_run box35120_5_gram11_left_eq box35120_5_gram11_right_eq box35120_5_gram12_checked box35120_5_gram13_checked

def box35120_5_gram7 : Tree 11 := .split 1 0x7583 0 7 (145725307807677) box35120_5_gram8 box35120_5_gram11
private theorem box35120_5_gram7_checked : box35120_5_gram7.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box35120_5_gram7_run box35120_5_gram7_left_eq box35120_5_gram7_right_eq box35120_5_gram8_checked box35120_5_gram11_checked

private theorem box35120_5_gram16_run : box35120_5_gram6_right.bind (run row35120Orientation.signs 0 0x0) = box35120_5_gram6_right :=
  run_from_zero row35120Orientation.signs 0 box35120_5_gram6_right

private def box35120_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram6_right 0 0 0 7 (145725307807677) false).map Grid.toRows)
private def box35120_5_gram16_left : Option (Grid 11) := box35120_5_gram16_leftRows.map Grid.ofRows
private theorem box35120_5_gram16_left_eq : splitChild? row35120Orientation.signs box35120_5_gram6_right 0 0 0 7 (145725307807677) false = box35120_5_gram16_left := by decide +kernel

private def box35120_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram6_right 0 0 0 7 (145725307807677) true).map Grid.toRows)
private def box35120_5_gram16_right : Option (Grid 11) := box35120_5_gram16_rightRows.map Grid.ofRows
private theorem box35120_5_gram16_right_eq : splitChild? row35120Orientation.signs box35120_5_gram6_right 0 0 0 7 (145725307807677) true = box35120_5_gram16_right := by decide +kernel

private def box35120_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram16_left.bind (run row35120Orientation.signs 2 0x92838270))).map Grid.toRows)
private def box35120_5_gram17_run0 : Option (Grid 11) := box35120_5_gram17_run0Rows.map Grid.ofRows
private theorem box35120_5_gram17_run0_eq : (box35120_5_gram16_left.bind (run row35120Orientation.signs 2 0x92838270)) = box35120_5_gram17_run0 := by decide +kernel

private theorem box35120_5_gram17_run : box35120_5_gram16_left.bind (run row35120Orientation.signs 2 0x92838270) = box35120_5_gram17_run0 :=
  box35120_5_gram17_run0_eq

private def box35120_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram17_run0 0 0 3 7 (148367724846459) false).map Grid.toRows)
private def box35120_5_gram17_left : Option (Grid 11) := box35120_5_gram17_leftRows.map Grid.ofRows
private theorem box35120_5_gram17_left_eq : splitChild? row35120Orientation.signs box35120_5_gram17_run0 0 0 3 7 (148367724846459) false = box35120_5_gram17_left := by decide +kernel

private def box35120_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram17_run0 0 0 3 7 (148367724846459) true).map Grid.toRows)
private def box35120_5_gram17_right : Option (Grid 11) := box35120_5_gram17_rightRows.map Grid.ofRows
private theorem box35120_5_gram17_right_eq : splitChild? row35120Orientation.signs box35120_5_gram17_run0 0 0 3 7 (148367724846459) true = box35120_5_gram17_right := by decide +kernel

private def box35120_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram17_left.bind (run row35120Orientation.signs 8 0x76536320321021808271218082709783807375817130))).map Grid.toRows)
private def box35120_5_gram18_run0 : Option (Grid 11) := box35120_5_gram18_run0Rows.map Grid.ofRows
private theorem box35120_5_gram18_run0_eq : (box35120_5_gram17_left.bind (run row35120Orientation.signs 8 0x76536320321021808271218082709783807375817130)) = box35120_5_gram18_run0 := by decide +kernel

private def box35120_5_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram18_run0.bind (run row35120Orientation.signs 3 0x765363203210))).map Grid.toRows)
private def box35120_5_gram18_run8 : Option (Grid 11) := box35120_5_gram18_run8Rows.map Grid.ofRows
private theorem box35120_5_gram18_run8_eq : (box35120_5_gram18_run0.bind (run row35120Orientation.signs 3 0x765363203210)) = box35120_5_gram18_run8 := by decide +kernel

private theorem box35120_5_gram18_run : box35120_5_gram17_left.bind (run row35120Orientation.signs 11 0x76536320321021808271218082709783807375817130) = box35120_5_gram18_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x76536320321021808271218082709783807375817130 box35120_5_gram18_run0_eq (box35120_5_gram18_run8_eq)

private def box35120_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram18_run8 0 0 0 7 (120189499548353) false).map Grid.toRows)
private def box35120_5_gram18_left : Option (Grid 11) := box35120_5_gram18_leftRows.map Grid.ofRows
private theorem box35120_5_gram18_left_eq : splitChild? row35120Orientation.signs box35120_5_gram18_run8 0 0 0 7 (120189499548353) false = box35120_5_gram18_left := by decide +kernel

private def box35120_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram18_run8 0 0 0 7 (120189499548353) true).map Grid.toRows)
private def box35120_5_gram18_right : Option (Grid 11) := box35120_5_gram18_rightRows.map Grid.ofRows
private theorem box35120_5_gram18_right_eq : splitChild? row35120Orientation.signs box35120_5_gram18_run8 0 0 0 7 (120189499548353) true = box35120_5_gram18_right := by decide +kernel

private def box35120_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram18_left.bind (run row35120Orientation.signs 8 0x209792a6a274a7914281918096708470a1948073765363727581602121809470827032707130))).map Grid.toRows)
private def box35120_5_gram19_run0 : Option (Grid 11) := box35120_5_gram19_run0Rows.map Grid.ofRows
private theorem box35120_5_gram19_run0_eq : (box35120_5_gram18_left.bind (run row35120Orientation.signs 8 0x209792a6a274a7914281918096708470a1948073765363727581602121809470827032707130)) = box35120_5_gram19_run0 := by decide +kernel

private def box35120_5_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram19_run0.bind (run row35120Orientation.signs 8 0x209792a6a274a7914281918096708470a19480737653))).map Grid.toRows)
private def box35120_5_gram19_run8 : Option (Grid 11) := box35120_5_gram19_run8Rows.map Grid.ofRows
private theorem box35120_5_gram19_run8_eq : (box35120_5_gram19_run0.bind (run row35120Orientation.signs 8 0x209792a6a274a7914281918096708470a19480737653)) = box35120_5_gram19_run8 := by decide +kernel

private def box35120_5_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram19_run8.bind (run row35120Orientation.signs 3 0x209792a6a274))).map Grid.toRows)
private def box35120_5_gram19_run16 : Option (Grid 11) := box35120_5_gram19_run16Rows.map Grid.ofRows
private theorem box35120_5_gram19_run16_eq : (box35120_5_gram19_run8.bind (run row35120Orientation.signs 3 0x209792a6a274)) = box35120_5_gram19_run16 := by decide +kernel

private theorem box35120_5_gram19_run : box35120_5_gram18_left.bind (run row35120Orientation.signs 19 0x209792a6a274a7914281918096708470a1948073765363727581602121809470827032707130) = box35120_5_gram19_run16 :=
  run_from_eq row35120Orientation.signs 8 11 0x209792a6a274a7914281918096708470a1948073765363727581602121809470827032707130 box35120_5_gram19_run0_eq (run_from_eq row35120Orientation.signs 8 3 0x209792a6a274a7914281918096708470a19480737653 box35120_5_gram19_run8_eq (box35120_5_gram19_run16_eq))

def box35120_5_gram19 : Tree 11 := .close 19 0x209792a6a274a7914281918096708470a1948073765363727581602121809470827032707130
private theorem box35120_5_gram19_checked : box35120_5_gram19.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box35120_5_gram19_run (by decide +kernel)

private def box35120_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram18_right.bind (run row35120Orientation.signs 8 0x92a6a253a5969670609776536021632061206072758152816021927032707130))).map Grid.toRows)
private def box35120_5_gram20_run0 : Option (Grid 11) := box35120_5_gram20_run0Rows.map Grid.ofRows
private theorem box35120_5_gram20_run0_eq : (box35120_5_gram18_right.bind (run row35120Orientation.signs 8 0x92a6a253a5969670609776536021632061206072758152816021927032707130)) = box35120_5_gram20_run0 := by decide +kernel

private def box35120_5_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram20_run0.bind (run row35120Orientation.signs 8 0x92a6a253a59696706097765360216320))).map Grid.toRows)
private def box35120_5_gram20_run8 : Option (Grid 11) := box35120_5_gram20_run8Rows.map Grid.ofRows
private theorem box35120_5_gram20_run8_eq : (box35120_5_gram20_run0.bind (run row35120Orientation.signs 8 0x92a6a253a59696706097765360216320)) = box35120_5_gram20_run8 := by decide +kernel

private theorem box35120_5_gram20_run : box35120_5_gram18_right.bind (run row35120Orientation.signs 16 0x92a6a253a5969670609776536021632061206072758152816021927032707130) = box35120_5_gram20_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x92a6a253a5969670609776536021632061206072758152816021927032707130 box35120_5_gram20_run0_eq (box35120_5_gram20_run8_eq)

def box35120_5_gram20 : Tree 11 := .close 16 0x92a6a253a5969670609776536021632061206072758152816021927032707130
private theorem box35120_5_gram20_checked : box35120_5_gram20.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box35120_5_gram20_run (by decide +kernel)

def box35120_5_gram18 : Tree 11 := .split 11 0x76536320321021808271218082709783807375817130 0 7 (120189499548353) box35120_5_gram19 box35120_5_gram20
private theorem box35120_5_gram18_checked : box35120_5_gram18.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box35120_5_gram18_run box35120_5_gram18_left_eq box35120_5_gram18_right_eq box35120_5_gram19_checked box35120_5_gram20_checked

private def box35120_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram17_right.bind (run row35120Orientation.signs 8 0x9281827121303210329892a6a274a791428182719180218096708470762080737381847182716021218082707183807373817130))).map Grid.toRows)
private def box35120_5_gram21_run0 : Option (Grid 11) := box35120_5_gram21_run0Rows.map Grid.ofRows
private theorem box35120_5_gram21_run0_eq : (box35120_5_gram17_right.bind (run row35120Orientation.signs 8 0x9281827121303210329892a6a274a791428182719180218096708470762080737381847182716021218082707183807373817130)) = box35120_5_gram21_run0 := by decide +kernel

private def box35120_5_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram21_run0.bind (run row35120Orientation.signs 8 0x9281827121303210329892a6a274a7914281827191802180967084707620807373818471))).map Grid.toRows)
private def box35120_5_gram21_run8 : Option (Grid 11) := box35120_5_gram21_run8Rows.map Grid.ofRows
private theorem box35120_5_gram21_run8_eq : (box35120_5_gram21_run0.bind (run row35120Orientation.signs 8 0x9281827121303210329892a6a274a7914281827191802180967084707620807373818471)) = box35120_5_gram21_run8 := by decide +kernel

private def box35120_5_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram21_run8.bind (run row35120Orientation.signs 8 0x9281827121303210329892a6a274a79142818271))).map Grid.toRows)
private def box35120_5_gram21_run16 : Option (Grid 11) := box35120_5_gram21_run16Rows.map Grid.ofRows
private theorem box35120_5_gram21_run16_eq : (box35120_5_gram21_run8.bind (run row35120Orientation.signs 8 0x9281827121303210329892a6a274a79142818271)) = box35120_5_gram21_run16 := by decide +kernel

private def box35120_5_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram21_run16.bind (run row35120Orientation.signs 2 0x92818271))).map Grid.toRows)
private def box35120_5_gram21_run24 : Option (Grid 11) := box35120_5_gram21_run24Rows.map Grid.ofRows
private theorem box35120_5_gram21_run24_eq : (box35120_5_gram21_run16.bind (run row35120Orientation.signs 2 0x92818271)) = box35120_5_gram21_run24 := by decide +kernel

private theorem box35120_5_gram21_run : box35120_5_gram17_right.bind (run row35120Orientation.signs 26 0x9281827121303210329892a6a274a791428182719180218096708470762080737381847182716021218082707183807373817130) = box35120_5_gram21_run24 :=
  run_from_eq row35120Orientation.signs 8 18 0x9281827121303210329892a6a274a791428182719180218096708470762080737381847182716021218082707183807373817130 box35120_5_gram21_run0_eq (run_from_eq row35120Orientation.signs 8 10 0x9281827121303210329892a6a274a7914281827191802180967084707620807373818471 box35120_5_gram21_run8_eq (run_from_eq row35120Orientation.signs 8 2 0x9281827121303210329892a6a274a79142818271 box35120_5_gram21_run16_eq (box35120_5_gram21_run24_eq)))

def box35120_5_gram21 : Tree 11 := .close 26 0x9281827121303210329892a6a274a791428182719180218096708470762080737381847182716021218082707183807373817130
private theorem box35120_5_gram21_checked : box35120_5_gram21.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box35120_5_gram21_run (by decide +kernel)

def box35120_5_gram17 : Tree 11 := .split 2 0x92838270 3 7 (148367724846459) box35120_5_gram18 box35120_5_gram21
private theorem box35120_5_gram17_checked : box35120_5_gram17.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box35120_5_gram17_run box35120_5_gram17_left_eq box35120_5_gram17_right_eq box35120_5_gram18_checked box35120_5_gram21_checked

private def box35120_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram16_right.bind (run row35120Orientation.signs 2 0x92838253))).map Grid.toRows)
private def box35120_5_gram22_run0 : Option (Grid 11) := box35120_5_gram22_run0Rows.map Grid.ofRows
private theorem box35120_5_gram22_run0_eq : (box35120_5_gram16_right.bind (run row35120Orientation.signs 2 0x92838253)) = box35120_5_gram22_run0 := by decide +kernel

private theorem box35120_5_gram22_run : box35120_5_gram16_right.bind (run row35120Orientation.signs 2 0x92838253) = box35120_5_gram22_run0 :=
  box35120_5_gram22_run0_eq

private def box35120_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram22_run0 0 0 3 7 (148033857988000) false).map Grid.toRows)
private def box35120_5_gram22_left : Option (Grid 11) := box35120_5_gram22_leftRows.map Grid.ofRows
private theorem box35120_5_gram22_left_eq : splitChild? row35120Orientation.signs box35120_5_gram22_run0 0 0 3 7 (148033857988000) false = box35120_5_gram22_left := by decide +kernel

private def box35120_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram22_run0 0 0 3 7 (148033857988000) true).map Grid.toRows)
private def box35120_5_gram22_right : Option (Grid 11) := box35120_5_gram22_rightRows.map Grid.ofRows
private theorem box35120_5_gram22_right_eq : splitChild? row35120Orientation.signs box35120_5_gram22_run0 0 0 3 7 (148033857988000) true = box35120_5_gram22_right := by decide +kernel

private def box35120_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram22_left.bind (run row35120Orientation.signs 1 0x9783))).map Grid.toRows)
private def box35120_5_gram23_run0 : Option (Grid 11) := box35120_5_gram23_run0Rows.map Grid.ofRows
private theorem box35120_5_gram23_run0_eq : (box35120_5_gram22_left.bind (run row35120Orientation.signs 1 0x9783)) = box35120_5_gram23_run0 := by decide +kernel

private theorem box35120_5_gram23_run : box35120_5_gram22_left.bind (run row35120Orientation.signs 1 0x9783) = box35120_5_gram23_run0 :=
  box35120_5_gram23_run0_eq

private def box35120_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram23_run0 0 0 0 7 (171261116067000) false).map Grid.toRows)
private def box35120_5_gram23_left : Option (Grid 11) := box35120_5_gram23_leftRows.map Grid.ofRows
private theorem box35120_5_gram23_left_eq : splitChild? row35120Orientation.signs box35120_5_gram23_run0 0 0 0 7 (171261116067000) false = box35120_5_gram23_left := by decide +kernel

private def box35120_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram23_run0 0 0 0 7 (171261116067000) true).map Grid.toRows)
private def box35120_5_gram23_right : Option (Grid 11) := box35120_5_gram23_rightRows.map Grid.ofRows
private theorem box35120_5_gram23_right_eq : splitChild? row35120Orientation.signs box35120_5_gram23_run0 0 0 0 7 (171261116067000) true = box35120_5_gram23_right := by decide +kernel

private def box35120_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram23_left.bind (run row35120Orientation.signs 8 0x76536370607276536320607276537581327071306320))).map Grid.toRows)
private def box35120_5_gram24_run0 : Option (Grid 11) := box35120_5_gram24_run0Rows.map Grid.ofRows
private theorem box35120_5_gram24_run0_eq : (box35120_5_gram23_left.bind (run row35120Orientation.signs 8 0x76536370607276536320607276537581327071306320)) = box35120_5_gram24_run0 := by decide +kernel

private def box35120_5_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram24_run0.bind (run row35120Orientation.signs 3 0x765363706072))).map Grid.toRows)
private def box35120_5_gram24_run8 : Option (Grid 11) := box35120_5_gram24_run8Rows.map Grid.ofRows
private theorem box35120_5_gram24_run8_eq : (box35120_5_gram24_run0.bind (run row35120Orientation.signs 3 0x765363706072)) = box35120_5_gram24_run8 := by decide +kernel

private theorem box35120_5_gram24_run : box35120_5_gram23_left.bind (run row35120Orientation.signs 11 0x76536370607276536320607276537581327071306320) = box35120_5_gram24_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x76536370607276536320607276537581327071306320 box35120_5_gram24_run0_eq (box35120_5_gram24_run8_eq)

private def box35120_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram24_run8 0 0 3 7 (125015222999831) false).map Grid.toRows)
private def box35120_5_gram24_left : Option (Grid 11) := box35120_5_gram24_leftRows.map Grid.ofRows
private theorem box35120_5_gram24_left_eq : splitChild? row35120Orientation.signs box35120_5_gram24_run8 0 0 3 7 (125015222999831) false = box35120_5_gram24_left := by decide +kernel

private def box35120_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram24_run8 0 0 3 7 (125015222999831) true).map Grid.toRows)
private def box35120_5_gram24_right : Option (Grid 11) := box35120_5_gram24_rightRows.map Grid.ofRows
private theorem box35120_5_gram24_right_eq : splitChild? row35120Orientation.signs box35120_5_gram24_run8 0 0 3 7 (125015222999831) true = box35120_5_gram24_right := by decide +kernel

private def box35120_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram24_left.bind (run row35120Orientation.signs 8 0x907660727690976076206097978390838073765360726370))).map Grid.toRows)
private def box35120_5_gram25_run0 : Option (Grid 11) := box35120_5_gram25_run0Rows.map Grid.ofRows
private theorem box35120_5_gram25_run0_eq : (box35120_5_gram24_left.bind (run row35120Orientation.signs 8 0x907660727690976076206097978390838073765360726370)) = box35120_5_gram25_run0 := by decide +kernel

private def box35120_5_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram25_run0.bind (run row35120Orientation.signs 4 0x9076607276909760))).map Grid.toRows)
private def box35120_5_gram25_run8 : Option (Grid 11) := box35120_5_gram25_run8Rows.map Grid.ofRows
private theorem box35120_5_gram25_run8_eq : (box35120_5_gram25_run0.bind (run row35120Orientation.signs 4 0x9076607276909760)) = box35120_5_gram25_run8 := by decide +kernel

private theorem box35120_5_gram25_run : box35120_5_gram24_left.bind (run row35120Orientation.signs 12 0x907660727690976076206097978390838073765360726370) = box35120_5_gram25_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x907660727690976076206097978390838073765360726370 box35120_5_gram25_run0_eq (box35120_5_gram25_run8_eq)

def box35120_5_gram25 : Tree 11 := .close 12 0x907660727690976076206097978390838073765360726370
private theorem box35120_5_gram25_checked : box35120_5_gram25.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box35120_5_gram25_run (by decide +kernel)

private def box35120_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram24_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281827191802180967097838073847182717130))).map Grid.toRows)
private def box35120_5_gram26_run0 : Option (Grid 11) := box35120_5_gram26_run0Rows.map Grid.ofRows
private theorem box35120_5_gram26_run0_eq : (box35120_5_gram24_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281827191802180967097838073847182717130)) = box35120_5_gram26_run0 := by decide +kernel

private def box35120_5_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram26_run0.bind (run row35120Orientation.signs 6 0x92a6a2749283a79142818271))).map Grid.toRows)
private def box35120_5_gram26_run8 : Option (Grid 11) := box35120_5_gram26_run8Rows.map Grid.ofRows
private theorem box35120_5_gram26_run8_eq : (box35120_5_gram26_run0.bind (run row35120Orientation.signs 6 0x92a6a2749283a79142818271)) = box35120_5_gram26_run8 := by decide +kernel

private theorem box35120_5_gram26_run : box35120_5_gram24_right.bind (run row35120Orientation.signs 14 0x92a6a2749283a7914281827191802180967097838073847182717130) = box35120_5_gram26_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x92a6a2749283a7914281827191802180967097838073847182717130 box35120_5_gram26_run0_eq (box35120_5_gram26_run8_eq)

def box35120_5_gram26 : Tree 11 := .close 14 0x92a6a2749283a7914281827191802180967097838073847182717130
private theorem box35120_5_gram26_checked : box35120_5_gram26.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box35120_5_gram26_run (by decide +kernel)

def box35120_5_gram24 : Tree 11 := .split 11 0x76536370607276536320607276537581327071306320 3 7 (125015222999831) box35120_5_gram25 box35120_5_gram26
private theorem box35120_5_gram24_checked : box35120_5_gram24.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box35120_5_gram24_run box35120_5_gram24_left_eq box35120_5_gram24_right_eq box35120_5_gram25_checked box35120_5_gram26_checked

private def box35120_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram23_right.bind (run row35120Orientation.signs 8 0x648586536320607276539670632076536072632076536072632076536372607275815481847132707130))).map Grid.toRows)
private def box35120_5_gram27_run0 : Option (Grid 11) := box35120_5_gram27_run0Rows.map Grid.ofRows
private theorem box35120_5_gram27_run0_eq : (box35120_5_gram23_right.bind (run row35120Orientation.signs 8 0x648586536320607276539670632076536072632076536072632076536372607275815481847132707130)) = box35120_5_gram27_run0 := by decide +kernel

private def box35120_5_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram27_run0.bind (run row35120Orientation.signs 8 0x6485865363206072765396706320765360726320765360726320))).map Grid.toRows)
private def box35120_5_gram27_run8 : Option (Grid 11) := box35120_5_gram27_run8Rows.map Grid.ofRows
private theorem box35120_5_gram27_run8_eq : (box35120_5_gram27_run0.bind (run row35120Orientation.signs 8 0x6485865363206072765396706320765360726320765360726320)) = box35120_5_gram27_run8 := by decide +kernel

private def box35120_5_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram27_run8.bind (run row35120Orientation.signs 5 0x64858653632060727653))).map Grid.toRows)
private def box35120_5_gram27_run16 : Option (Grid 11) := box35120_5_gram27_run16Rows.map Grid.ofRows
private theorem box35120_5_gram27_run16_eq : (box35120_5_gram27_run8.bind (run row35120Orientation.signs 5 0x64858653632060727653)) = box35120_5_gram27_run16 := by decide +kernel

private theorem box35120_5_gram27_run : box35120_5_gram23_right.bind (run row35120Orientation.signs 21 0x648586536320607276539670632076536072632076536072632076536372607275815481847132707130) = box35120_5_gram27_run16 :=
  run_from_eq row35120Orientation.signs 8 13 0x648586536320607276539670632076536072632076536072632076536372607275815481847132707130 box35120_5_gram27_run0_eq (run_from_eq row35120Orientation.signs 8 5 0x6485865363206072765396706320765360726320765360726320 box35120_5_gram27_run8_eq (box35120_5_gram27_run16_eq))

private def box35120_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram27_run16 0 0 3 7 (125015222999831) false).map Grid.toRows)
private def box35120_5_gram27_left : Option (Grid 11) := box35120_5_gram27_leftRows.map Grid.ofRows
private theorem box35120_5_gram27_left_eq : splitChild? row35120Orientation.signs box35120_5_gram27_run16 0 0 3 7 (125015222999831) false = box35120_5_gram27_left := by decide +kernel

private def box35120_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram27_run16 0 0 3 7 (125015222999831) true).map Grid.toRows)
private def box35120_5_gram27_right : Option (Grid 11) := box35120_5_gram27_rightRows.map Grid.ofRows
private theorem box35120_5_gram27_right_eq : splitChild? row35120Orientation.signs box35120_5_gram27_run16 0 0 3 7 (125015222999831) true = box35120_5_gram27_right := by decide +kernel

private def box35120_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram27_left.bind (run row35120Orientation.signs 8 0x60727653632063986072964086537653607263206398865376536072964063206398765360729640632076536072632076536072632097839083807376533270))).map Grid.toRows)
private def box35120_5_gram28_run0 : Option (Grid 11) := box35120_5_gram28_run0Rows.map Grid.ofRows
private theorem box35120_5_gram28_run0_eq : (box35120_5_gram27_left.bind (run row35120Orientation.signs 8 0x60727653632063986072964086537653607263206398865376536072964063206398765360729640632076536072632076536072632097839083807376533270)) = box35120_5_gram28_run0 := by decide +kernel

private def box35120_5_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram28_run0.bind (run row35120Orientation.signs 8 0x607276536320639860729640865376536072632063988653765360729640632063987653607296406320765360726320))).map Grid.toRows)
private def box35120_5_gram28_run8 : Option (Grid 11) := box35120_5_gram28_run8Rows.map Grid.ofRows
private theorem box35120_5_gram28_run8_eq : (box35120_5_gram28_run0.bind (run row35120Orientation.signs 8 0x607276536320639860729640865376536072632063988653765360729640632063987653607296406320765360726320)) = box35120_5_gram28_run8 := by decide +kernel

private def box35120_5_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram28_run8.bind (run row35120Orientation.signs 8 0x6072765363206398607296408653765360726320639886537653607296406320))).map Grid.toRows)
private def box35120_5_gram28_run16 : Option (Grid 11) := box35120_5_gram28_run16Rows.map Grid.ofRows
private theorem box35120_5_gram28_run16_eq : (box35120_5_gram28_run8.bind (run row35120Orientation.signs 8 0x6072765363206398607296408653765360726320639886537653607296406320)) = box35120_5_gram28_run16 := by decide +kernel

private def box35120_5_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram28_run16.bind (run row35120Orientation.signs 8 0x60727653632063986072964086537653))).map Grid.toRows)
private def box35120_5_gram28_run24 : Option (Grid 11) := box35120_5_gram28_run24Rows.map Grid.ofRows
private theorem box35120_5_gram28_run24_eq : (box35120_5_gram28_run16.bind (run row35120Orientation.signs 8 0x60727653632063986072964086537653)) = box35120_5_gram28_run24 := by decide +kernel

private theorem box35120_5_gram28_run : box35120_5_gram27_left.bind (run row35120Orientation.signs 32 0x60727653632063986072964086537653607263206398865376536072964063206398765360729640632076536072632076536072632097839083807376533270) = box35120_5_gram28_run24 :=
  run_from_eq row35120Orientation.signs 8 24 0x60727653632063986072964086537653607263206398865376536072964063206398765360729640632076536072632076536072632097839083807376533270 box35120_5_gram28_run0_eq (run_from_eq row35120Orientation.signs 8 16 0x607276536320639860729640865376536072632063988653765360729640632063987653607296406320765360726320 box35120_5_gram28_run8_eq (run_from_eq row35120Orientation.signs 8 8 0x6072765363206398607296408653765360726320639886537653607296406320 box35120_5_gram28_run16_eq (box35120_5_gram28_run24_eq)))

private def box35120_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram28_run24 0 0 0 7 (184029020196662) false).map Grid.toRows)
private def box35120_5_gram28_left : Option (Grid 11) := box35120_5_gram28_leftRows.map Grid.ofRows
private theorem box35120_5_gram28_left_eq : splitChild? row35120Orientation.signs box35120_5_gram28_run24 0 0 0 7 (184029020196662) false = box35120_5_gram28_left := by decide +kernel

private def box35120_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram28_run24 0 0 0 7 (184029020196662) true).map Grid.toRows)
private def box35120_5_gram28_right : Option (Grid 11) := box35120_5_gram28_rightRows.map Grid.ofRows
private theorem box35120_5_gram28_right_eq : splitChild? row35120Orientation.signs box35120_5_gram28_run24 0 0 0 7 (184029020196662) true = box35120_5_gram28_right := by decide +kernel

private def box35120_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram28_left.bind (run row35120Orientation.signs 8 0x769363727690609790838073765363703270))).map Grid.toRows)
private def box35120_5_gram29_run0 : Option (Grid 11) := box35120_5_gram29_run0Rows.map Grid.ofRows
private theorem box35120_5_gram29_run0_eq : (box35120_5_gram28_left.bind (run row35120Orientation.signs 8 0x769363727690609790838073765363703270)) = box35120_5_gram29_run0 := by decide +kernel

private def box35120_5_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram29_run0.bind (run row35120Orientation.signs 1 0x7693))).map Grid.toRows)
private def box35120_5_gram29_run8 : Option (Grid 11) := box35120_5_gram29_run8Rows.map Grid.ofRows
private theorem box35120_5_gram29_run8_eq : (box35120_5_gram29_run0.bind (run row35120Orientation.signs 1 0x7693)) = box35120_5_gram29_run8 := by decide +kernel

private theorem box35120_5_gram29_run : box35120_5_gram28_left.bind (run row35120Orientation.signs 9 0x769363727690609790838073765363703270) = box35120_5_gram29_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x769363727690609790838073765363703270 box35120_5_gram29_run0_eq (box35120_5_gram29_run8_eq)

def box35120_5_gram29 : Tree 11 := .close 9 0x769363727690609790838073765363703270
private theorem box35120_5_gram29_checked : box35120_5_gram29.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box35120_5_gram29_run (by decide +kernel)

private def box35120_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram28_right.bind (run row35120Orientation.signs 8 0x92a69283a2538271a596528395737581327096407130))).map Grid.toRows)
private def box35120_5_gram30_run0 : Option (Grid 11) := box35120_5_gram30_run0Rows.map Grid.ofRows
private theorem box35120_5_gram30_run0_eq : (box35120_5_gram28_right.bind (run row35120Orientation.signs 8 0x92a69283a2538271a596528395737581327096407130)) = box35120_5_gram30_run0 := by decide +kernel

private def box35120_5_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram30_run0.bind (run row35120Orientation.signs 3 0x92a69283a253))).map Grid.toRows)
private def box35120_5_gram30_run8 : Option (Grid 11) := box35120_5_gram30_run8Rows.map Grid.ofRows
private theorem box35120_5_gram30_run8_eq : (box35120_5_gram30_run0.bind (run row35120Orientation.signs 3 0x92a69283a253)) = box35120_5_gram30_run8 := by decide +kernel

private theorem box35120_5_gram30_run : box35120_5_gram28_right.bind (run row35120Orientation.signs 11 0x92a69283a2538271a596528395737581327096407130) = box35120_5_gram30_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x92a69283a2538271a596528395737581327096407130 box35120_5_gram30_run0_eq (box35120_5_gram30_run8_eq)

def box35120_5_gram30 : Tree 11 := .close 11 0x92a69283a2538271a596528395737581327096407130
private theorem box35120_5_gram30_checked : box35120_5_gram30.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box35120_5_gram30_run (by decide +kernel)

def box35120_5_gram28 : Tree 11 := .split 32 0x60727653632063986072964086537653607263206398865376536072964063206398765360729640632076536072632076536072632097839083807376533270 0 7 (184029020196662) box35120_5_gram29 box35120_5_gram30
private theorem box35120_5_gram28_checked : box35120_5_gram28.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box35120_5_gram28_run box35120_5_gram28_left_eq box35120_5_gram28_right_eq box35120_5_gram29_checked box35120_5_gram30_checked

private def box35120_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram27_right.bind (run row35120Orientation.signs 4 0x5281218080738271))).map Grid.toRows)
private def box35120_5_gram31_run0 : Option (Grid 11) := box35120_5_gram31_run0Rows.map Grid.ofRows
private theorem box35120_5_gram31_run0_eq : (box35120_5_gram27_right.bind (run row35120Orientation.signs 4 0x5281218080738271)) = box35120_5_gram31_run0 := by decide +kernel

private theorem box35120_5_gram31_run : box35120_5_gram27_right.bind (run row35120Orientation.signs 4 0x5281218080738271) = box35120_5_gram31_run0 :=
  box35120_5_gram31_run0_eq

private def box35120_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram31_run0 0 0 0 7 (184029020196662) false).map Grid.toRows)
private def box35120_5_gram31_left : Option (Grid 11) := box35120_5_gram31_leftRows.map Grid.ofRows
private theorem box35120_5_gram31_left_eq : splitChild? row35120Orientation.signs box35120_5_gram31_run0 0 0 0 7 (184029020196662) false = box35120_5_gram31_left := by decide +kernel

private def box35120_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram31_run0 0 0 0 7 (184029020196662) true).map Grid.toRows)
private def box35120_5_gram31_right : Option (Grid 11) := box35120_5_gram31_rightRows.map Grid.ofRows
private theorem box35120_5_gram31_right_eq : splitChild? row35120Orientation.signs box35120_5_gram31_run0 0 0 0 7 (184029020196662) true = box35120_5_gram31_right := by decide +kernel

private def box35120_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram31_left.bind (run row35120Orientation.signs 8 0x92a69283a253a543548184714371827196707130))).map Grid.toRows)
private def box35120_5_gram32_run0 : Option (Grid 11) := box35120_5_gram32_run0Rows.map Grid.ofRows
private theorem box35120_5_gram32_run0_eq : (box35120_5_gram31_left.bind (run row35120Orientation.signs 8 0x92a69283a253a543548184714371827196707130)) = box35120_5_gram32_run0 := by decide +kernel

private def box35120_5_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram32_run0.bind (run row35120Orientation.signs 2 0x92a69283))).map Grid.toRows)
private def box35120_5_gram32_run8 : Option (Grid 11) := box35120_5_gram32_run8Rows.map Grid.ofRows
private theorem box35120_5_gram32_run8_eq : (box35120_5_gram32_run0.bind (run row35120Orientation.signs 2 0x92a69283)) = box35120_5_gram32_run8 := by decide +kernel

private theorem box35120_5_gram32_run : box35120_5_gram31_left.bind (run row35120Orientation.signs 10 0x92a69283a253a543548184714371827196707130) = box35120_5_gram32_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x92a69283a253a543548184714371827196707130 box35120_5_gram32_run0_eq (box35120_5_gram32_run8_eq)

def box35120_5_gram32 : Tree 11 := .close 10 0x92a69283a253a543548184714371827196707130
private theorem box35120_5_gram32_checked : box35120_5_gram32.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box35120_5_gram32_run (by decide +kernel)

private def box35120_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram31_right.bind (run row35120Orientation.signs 8 0x92a69283a253a5434371827132707130))).map Grid.toRows)
private def box35120_5_gram33_run0 : Option (Grid 11) := box35120_5_gram33_run0Rows.map Grid.ofRows
private theorem box35120_5_gram33_run0_eq : (box35120_5_gram31_right.bind (run row35120Orientation.signs 8 0x92a69283a253a5434371827132707130)) = box35120_5_gram33_run0 := by decide +kernel

private theorem box35120_5_gram33_run : box35120_5_gram31_right.bind (run row35120Orientation.signs 8 0x92a69283a253a5434371827132707130) = box35120_5_gram33_run0 :=
  box35120_5_gram33_run0_eq

def box35120_5_gram33 : Tree 11 := .close 8 0x92a69283a253a5434371827132707130
private theorem box35120_5_gram33_checked : box35120_5_gram33.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box35120_5_gram33_run (by decide +kernel)

def box35120_5_gram31 : Tree 11 := .split 4 0x5281218080738271 0 7 (184029020196662) box35120_5_gram32 box35120_5_gram33
private theorem box35120_5_gram31_checked : box35120_5_gram31.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box35120_5_gram31_run box35120_5_gram31_left_eq box35120_5_gram31_right_eq box35120_5_gram32_checked box35120_5_gram33_checked

def box35120_5_gram27 : Tree 11 := .split 21 0x648586536320607276539670632076536072632076536072632076536372607275815481847132707130 3 7 (125015222999831) box35120_5_gram28 box35120_5_gram31
private theorem box35120_5_gram27_checked : box35120_5_gram27.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box35120_5_gram27_run box35120_5_gram27_left_eq box35120_5_gram27_right_eq box35120_5_gram28_checked box35120_5_gram31_checked

def box35120_5_gram23 : Tree 11 := .split 1 0x9783 0 7 (171261116067000) box35120_5_gram24 box35120_5_gram27
private theorem box35120_5_gram23_checked : box35120_5_gram23.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box35120_5_gram23_run box35120_5_gram23_left_eq box35120_5_gram23_right_eq box35120_5_gram24_checked box35120_5_gram27_checked

private def box35120_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram22_right.bind (run row35120Orientation.signs 3 0x213032877581))).map Grid.toRows)
private def box35120_5_gram34_run0 : Option (Grid 11) := box35120_5_gram34_run0Rows.map Grid.ofRows
private theorem box35120_5_gram34_run0_eq : (box35120_5_gram22_right.bind (run row35120Orientation.signs 3 0x213032877581)) = box35120_5_gram34_run0 := by decide +kernel

private theorem box35120_5_gram34_run : box35120_5_gram22_right.bind (run row35120Orientation.signs 3 0x213032877581) = box35120_5_gram34_run0 :=
  box35120_5_gram34_run0_eq

private def box35120_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram34_run0 0 0 0 7 (171261116067000) false).map Grid.toRows)
private def box35120_5_gram34_left : Option (Grid 11) := box35120_5_gram34_leftRows.map Grid.ofRows
private theorem box35120_5_gram34_left_eq : splitChild? row35120Orientation.signs box35120_5_gram34_run0 0 0 0 7 (171261116067000) false = box35120_5_gram34_left := by decide +kernel

private def box35120_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_5_gram34_run0 0 0 0 7 (171261116067000) true).map Grid.toRows)
private def box35120_5_gram34_right : Option (Grid 11) := box35120_5_gram34_rightRows.map Grid.ofRows
private theorem box35120_5_gram34_right_eq : splitChild? row35120Orientation.signs box35120_5_gram34_run0 0 0 0 7 (171261116067000) true = box35120_5_gram34_right := by decide +kernel

private def box35120_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram34_left.bind (run row35120Orientation.signs 8 0x92a6a276a791967092709760762060976072762176206120607292816021918021808073738182717130))).map Grid.toRows)
private def box35120_5_gram35_run0 : Option (Grid 11) := box35120_5_gram35_run0Rows.map Grid.ofRows
private theorem box35120_5_gram35_run0_eq : (box35120_5_gram34_left.bind (run row35120Orientation.signs 8 0x92a6a276a791967092709760762060976072762176206120607292816021918021808073738182717130)) = box35120_5_gram35_run0 := by decide +kernel

private def box35120_5_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram35_run0.bind (run row35120Orientation.signs 8 0x92a6a276a7919670927097607620609760727621762061206072))).map Grid.toRows)
private def box35120_5_gram35_run8 : Option (Grid 11) := box35120_5_gram35_run8Rows.map Grid.ofRows
private theorem box35120_5_gram35_run8_eq : (box35120_5_gram35_run0.bind (run row35120Orientation.signs 8 0x92a6a276a7919670927097607620609760727621762061206072)) = box35120_5_gram35_run8 := by decide +kernel

private def box35120_5_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram35_run8.bind (run row35120Orientation.signs 5 0x92a6a276a79196709270))).map Grid.toRows)
private def box35120_5_gram35_run16 : Option (Grid 11) := box35120_5_gram35_run16Rows.map Grid.ofRows
private theorem box35120_5_gram35_run16_eq : (box35120_5_gram35_run8.bind (run row35120Orientation.signs 5 0x92a6a276a79196709270)) = box35120_5_gram35_run16 := by decide +kernel

private theorem box35120_5_gram35_run : box35120_5_gram34_left.bind (run row35120Orientation.signs 21 0x92a6a276a791967092709760762060976072762176206120607292816021918021808073738182717130) = box35120_5_gram35_run16 :=
  run_from_eq row35120Orientation.signs 8 13 0x92a6a276a791967092709760762060976072762176206120607292816021918021808073738182717130 box35120_5_gram35_run0_eq (run_from_eq row35120Orientation.signs 8 5 0x92a6a276a7919670927097607620609760727621762061206072 box35120_5_gram35_run8_eq (box35120_5_gram35_run16_eq))

def box35120_5_gram35 : Tree 11 := .close 21 0x92a6a276a791967092709760762060976072762176206120607292816021918021808073738182717130
private theorem box35120_5_gram35_checked : box35120_5_gram35.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box35120_5_gram35_run (by decide +kernel)

private def box35120_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram34_right.bind (run row35120Orientation.signs 8 0x92a69283a281964021306485a893908386536072a35252817651405163208073a543504380726072758154818471637143718271765132707130))).map Grid.toRows)
private def box35120_5_gram36_run0 : Option (Grid 11) := box35120_5_gram36_run0Rows.map Grid.ofRows
private theorem box35120_5_gram36_run0_eq : (box35120_5_gram34_right.bind (run row35120Orientation.signs 8 0x92a69283a281964021306485a893908386536072a35252817651405163208073a543504380726072758154818471637143718271765132707130)) = box35120_5_gram36_run0 := by decide +kernel

private def box35120_5_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram36_run0.bind (run row35120Orientation.signs 8 0x92a69283a281964021306485a893908386536072a35252817651405163208073a5435043807260727581))).map Grid.toRows)
private def box35120_5_gram36_run8 : Option (Grid 11) := box35120_5_gram36_run8Rows.map Grid.ofRows
private theorem box35120_5_gram36_run8_eq : (box35120_5_gram36_run0.bind (run row35120Orientation.signs 8 0x92a69283a281964021306485a893908386536072a35252817651405163208073a5435043807260727581)) = box35120_5_gram36_run8 := by decide +kernel

private def box35120_5_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram36_run8.bind (run row35120Orientation.signs 8 0x92a69283a281964021306485a893908386536072a35252817651))).map Grid.toRows)
private def box35120_5_gram36_run16 : Option (Grid 11) := box35120_5_gram36_run16Rows.map Grid.ofRows
private theorem box35120_5_gram36_run16_eq : (box35120_5_gram36_run8.bind (run row35120Orientation.signs 8 0x92a69283a281964021306485a893908386536072a35252817651)) = box35120_5_gram36_run16 := by decide +kernel

private def box35120_5_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_5_gram36_run16.bind (run row35120Orientation.signs 5 0x92a69283a28196402130))).map Grid.toRows)
private def box35120_5_gram36_run24 : Option (Grid 11) := box35120_5_gram36_run24Rows.map Grid.ofRows
private theorem box35120_5_gram36_run24_eq : (box35120_5_gram36_run16.bind (run row35120Orientation.signs 5 0x92a69283a28196402130)) = box35120_5_gram36_run24 := by decide +kernel

private theorem box35120_5_gram36_run : box35120_5_gram34_right.bind (run row35120Orientation.signs 29 0x92a69283a281964021306485a893908386536072a35252817651405163208073a543504380726072758154818471637143718271765132707130) = box35120_5_gram36_run24 :=
  run_from_eq row35120Orientation.signs 8 21 0x92a69283a281964021306485a893908386536072a35252817651405163208073a543504380726072758154818471637143718271765132707130 box35120_5_gram36_run0_eq (run_from_eq row35120Orientation.signs 8 13 0x92a69283a281964021306485a893908386536072a35252817651405163208073a5435043807260727581 box35120_5_gram36_run8_eq (run_from_eq row35120Orientation.signs 8 5 0x92a69283a281964021306485a893908386536072a35252817651 box35120_5_gram36_run16_eq (box35120_5_gram36_run24_eq)))

def box35120_5_gram36 : Tree 11 := .close 29 0x92a69283a281964021306485a893908386536072a35252817651405163208073a543504380726072758154818471637143718271765132707130
private theorem box35120_5_gram36_checked : box35120_5_gram36.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box35120_5_gram36_run (by decide +kernel)

def box35120_5_gram34 : Tree 11 := .split 3 0x213032877581 0 7 (171261116067000) box35120_5_gram35 box35120_5_gram36
private theorem box35120_5_gram34_checked : box35120_5_gram34.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box35120_5_gram34_run box35120_5_gram34_left_eq box35120_5_gram34_right_eq box35120_5_gram35_checked box35120_5_gram36_checked

def box35120_5_gram22 : Tree 11 := .split 2 0x92838253 3 7 (148033857988000) box35120_5_gram23 box35120_5_gram34
private theorem box35120_5_gram22_checked : box35120_5_gram22.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box35120_5_gram22_run box35120_5_gram22_left_eq box35120_5_gram22_right_eq box35120_5_gram23_checked box35120_5_gram34_checked

def box35120_5_gram16 : Tree 11 := .split 0 0x0 0 7 (145725307807677) box35120_5_gram17 box35120_5_gram22
private theorem box35120_5_gram16_checked : box35120_5_gram16.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box35120_5_gram16_run box35120_5_gram16_left_eq box35120_5_gram16_right_eq box35120_5_gram17_checked box35120_5_gram22_checked

def box35120_5_gram6 : Tree 11 := .split 1 0x6072 3 7 (101996588011663) box35120_5_gram7 box35120_5_gram16
private theorem box35120_5_gram6_checked : box35120_5_gram6.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box35120_5_gram6_run box35120_5_gram6_left_eq box35120_5_gram6_right_eq box35120_5_gram7_checked box35120_5_gram16_checked

def box35120_5_gram0 : Tree 11 := .split 9 0x321021303210738561859583918380315031 0 7 (94653691289030) box35120_5_gram1 box35120_5_gram6
private theorem box35120_5_gram0_checked : box35120_5_gram0.checkToFrom row35120Orientation.signs (fun _ => false) box35120_5_start = true :=
  Tree.checkToFrom_split_eq box35120_5_gram0_run box35120_5_gram0_left_eq box35120_5_gram0_right_eq box35120_5_gram1_checked box35120_5_gram6_checked

def box35120_5 : CoherenceTree 11 := .box box35120_5_gram0

theorem box35120_5_checked : box35120_5.withAngles row35120Pattern row35120Orientation.signs row35120Cuts
    (fun _ _ => false) (196367059260328, 196796924326324) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35120Pattern) (s := row35120Orientation.signs) (cuts := row35120Cuts)
    (finish := (fun _ _ => false)) (b := (196367059260328, 196796924326324)) (t := box35120_5_gram0)
    box35120_5_start_eq box35120_5_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
