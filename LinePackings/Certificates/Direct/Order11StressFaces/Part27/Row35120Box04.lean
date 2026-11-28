module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35120 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35120_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35120Pattern row35120Cuts (195937194194333, 196367059260328)))).map Grid.toRows)
private def box35120_4_start : Option (Grid 11) := box35120_4_startRows.map Grid.ofRows
private theorem box35120_4_start_eq : (some (angleStart row35120Pattern row35120Cuts (195937194194333, 196367059260328))) = box35120_4_start := by decide +kernel

private def box35120_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_start.bind (run row35120Orientation.signs 8 0x321021303210738563856185958391838031503121303210))).map Grid.toRows)
private def box35120_4_gram0_run0 : Option (Grid 11) := box35120_4_gram0_run0Rows.map Grid.ofRows
private theorem box35120_4_gram0_run0_eq : (box35120_4_start.bind (run row35120Orientation.signs 8 0x321021303210738563856185958391838031503121303210)) = box35120_4_gram0_run0 := by decide +kernel

private def box35120_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram0_run0.bind (run row35120Orientation.signs 4 0x3210213032107385))).map Grid.toRows)
private def box35120_4_gram0_run8 : Option (Grid 11) := box35120_4_gram0_run8Rows.map Grid.ofRows
private theorem box35120_4_gram0_run8_eq : (box35120_4_gram0_run0.bind (run row35120Orientation.signs 4 0x3210213032107385)) = box35120_4_gram0_run8 := by decide +kernel

private theorem box35120_4_gram0_run : box35120_4_start.bind (run row35120Orientation.signs 12 0x321021303210738563856185958391838031503121303210) = box35120_4_gram0_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x321021303210738563856185958391838031503121303210 box35120_4_gram0_run0_eq (box35120_4_gram0_run8_eq)

private def box35120_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram0_run8 0 0 0 7 (93839636603959) false).map Grid.toRows)
private def box35120_4_gram0_left : Option (Grid 11) := box35120_4_gram0_leftRows.map Grid.ofRows
private theorem box35120_4_gram0_left_eq : splitChild? row35120Orientation.signs box35120_4_gram0_run8 0 0 0 7 (93839636603959) false = box35120_4_gram0_left := by decide +kernel

private def box35120_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram0_run8 0 0 0 7 (93839636603959) true).map Grid.toRows)
private def box35120_4_gram0_right : Option (Grid 11) := box35120_4_gram0_rightRows.map Grid.ofRows
private theorem box35120_4_gram0_right_eq : splitChild? row35120Orientation.signs box35120_4_gram0_run8 0 0 0 7 (93839636603959) true = box35120_4_gram0_right := by decide +kernel

private def box35120_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram0_left.bind (run row35120Orientation.signs 3 0x849071909470))).map Grid.toRows)
private def box35120_4_gram1_run0 : Option (Grid 11) := box35120_4_gram1_run0Rows.map Grid.ofRows
private theorem box35120_4_gram1_run0_eq : (box35120_4_gram0_left.bind (run row35120Orientation.signs 3 0x849071909470)) = box35120_4_gram1_run0 := by decide +kernel

private theorem box35120_4_gram1_run : box35120_4_gram0_left.bind (run row35120Orientation.signs 3 0x849071909470) = box35120_4_gram1_run0 :=
  box35120_4_gram1_run0_eq

private def box35120_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram1_run0 0 0 3 7 (88868049801812) false).map Grid.toRows)
private def box35120_4_gram1_left : Option (Grid 11) := box35120_4_gram1_leftRows.map Grid.ofRows
private theorem box35120_4_gram1_left_eq : splitChild? row35120Orientation.signs box35120_4_gram1_run0 0 0 3 7 (88868049801812) false = box35120_4_gram1_left := by decide +kernel

private def box35120_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram1_run0 0 0 3 7 (88868049801812) true).map Grid.toRows)
private def box35120_4_gram1_right : Option (Grid 11) := box35120_4_gram1_rightRows.map Grid.ofRows
private theorem box35120_4_gram1_right_eq : splitChild? row35120Orientation.signs box35120_4_gram1_run0 0 0 3 7 (88868049801812) true = box35120_4_gram1_right := by decide +kernel

private def box35120_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram1_left.bind (run row35120Orientation.signs 8 0x765363209283825332505273507375817130))).map Grid.toRows)
private def box35120_4_gram2_run0 : Option (Grid 11) := box35120_4_gram2_run0Rows.map Grid.ofRows
private theorem box35120_4_gram2_run0_eq : (box35120_4_gram1_left.bind (run row35120Orientation.signs 8 0x765363209283825332505273507375817130)) = box35120_4_gram2_run0 := by decide +kernel

private def box35120_4_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram2_run0.bind (run row35120Orientation.signs 1 0x7653))).map Grid.toRows)
private def box35120_4_gram2_run8 : Option (Grid 11) := box35120_4_gram2_run8Rows.map Grid.ofRows
private theorem box35120_4_gram2_run8_eq : (box35120_4_gram2_run0.bind (run row35120Orientation.signs 1 0x7653)) = box35120_4_gram2_run8 := by decide +kernel

private theorem box35120_4_gram2_run : box35120_4_gram1_left.bind (run row35120Orientation.signs 9 0x765363209283825332505273507375817130) = box35120_4_gram2_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x765363209283825332505273507375817130 box35120_4_gram2_run0_eq (box35120_4_gram2_run8_eq)

private def box35120_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram2_run8 0 0 0 7 (42575925275774) false).map Grid.toRows)
private def box35120_4_gram2_left : Option (Grid 11) := box35120_4_gram2_leftRows.map Grid.ofRows
private theorem box35120_4_gram2_left_eq : splitChild? row35120Orientation.signs box35120_4_gram2_run8 0 0 0 7 (42575925275774) false = box35120_4_gram2_left := by decide +kernel

private def box35120_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram2_run8 0 0 0 7 (42575925275774) true).map Grid.toRows)
private def box35120_4_gram2_right : Option (Grid 11) := box35120_4_gram2_rightRows.map Grid.ofRows
private theorem box35120_4_gram2_right_eq : splitChild? row35120Orientation.signs box35120_4_gram2_run8 0 0 0 7 (42575925275774) true = box35120_4_gram2_right := by decide +kernel

private def box35120_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram2_left.bind (run row35120Orientation.signs 8 0x96a49670647064a976537581967094707130))).map Grid.toRows)
private def box35120_4_gram3_run0 : Option (Grid 11) := box35120_4_gram3_run0Rows.map Grid.ofRows
private theorem box35120_4_gram3_run0_eq : (box35120_4_gram2_left.bind (run row35120Orientation.signs 8 0x96a49670647064a976537581967094707130)) = box35120_4_gram3_run0 := by decide +kernel

private def box35120_4_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram3_run0.bind (run row35120Orientation.signs 1 0x96a4))).map Grid.toRows)
private def box35120_4_gram3_run8 : Option (Grid 11) := box35120_4_gram3_run8Rows.map Grid.ofRows
private theorem box35120_4_gram3_run8_eq : (box35120_4_gram3_run0.bind (run row35120Orientation.signs 1 0x96a4)) = box35120_4_gram3_run8 := by decide +kernel

private theorem box35120_4_gram3_run : box35120_4_gram2_left.bind (run row35120Orientation.signs 9 0x96a49670647064a976537581967094707130) = box35120_4_gram3_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x96a49670647064a976537581967094707130 box35120_4_gram3_run0_eq (box35120_4_gram3_run8_eq)

def box35120_4_gram3 : Tree 11 := .close 9 0x96a49670647064a976537581967094707130
private theorem box35120_4_gram3_checked : box35120_4_gram3.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box35120_4_gram3_run (by decide +kernel)

private def box35120_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram2_right.bind (run row35120Orientation.signs 8 0x64a99670609776537581632071849470847032707130))).map Grid.toRows)
private def box35120_4_gram4_run0 : Option (Grid 11) := box35120_4_gram4_run0Rows.map Grid.ofRows
private theorem box35120_4_gram4_run0_eq : (box35120_4_gram2_right.bind (run row35120Orientation.signs 8 0x64a99670609776537581632071849470847032707130)) = box35120_4_gram4_run0 := by decide +kernel

private def box35120_4_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram4_run0.bind (run row35120Orientation.signs 3 0x64a996706097))).map Grid.toRows)
private def box35120_4_gram4_run8 : Option (Grid 11) := box35120_4_gram4_run8Rows.map Grid.ofRows
private theorem box35120_4_gram4_run8_eq : (box35120_4_gram4_run0.bind (run row35120Orientation.signs 3 0x64a996706097)) = box35120_4_gram4_run8 := by decide +kernel

private theorem box35120_4_gram4_run : box35120_4_gram2_right.bind (run row35120Orientation.signs 11 0x64a99670609776537581632071849470847032707130) = box35120_4_gram4_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x64a99670609776537581632071849470847032707130 box35120_4_gram4_run0_eq (box35120_4_gram4_run8_eq)

private def box35120_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram4_run8 0 0 3 7 (45552344737932) false).map Grid.toRows)
private def box35120_4_gram4_left : Option (Grid 11) := box35120_4_gram4_leftRows.map Grid.ofRows
private theorem box35120_4_gram4_left_eq : splitChild? row35120Orientation.signs box35120_4_gram4_run8 0 0 3 7 (45552344737932) false = box35120_4_gram4_left := by decide +kernel

private def box35120_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram4_run8 0 0 3 7 (45552344737932) true).map Grid.toRows)
private def box35120_4_gram4_right : Option (Grid 11) := box35120_4_gram4_rightRows.map Grid.ofRows
private theorem box35120_4_gram4_right_eq : splitChild? row35120Orientation.signs box35120_4_gram4_run8 0 0 3 7 (45552344737932) true = box35120_4_gram4_right := by decide +kernel

private def box35120_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram4_left.bind (run row35120Orientation.signs 8 0x321021a9329792a6a27696a4a17476539253a7912180967094706470637060977385a194758392738273527391739073807376538253758132707130))).map Grid.toRows)
private def box35120_4_gram5_run0 : Option (Grid 11) := box35120_4_gram5_run0Rows.map Grid.ofRows
private theorem box35120_4_gram5_run0_eq : (box35120_4_gram4_left.bind (run row35120Orientation.signs 8 0x321021a9329792a6a27696a4a17476539253a7912180967094706470637060977385a194758392738273527391739073807376538253758132707130)) = box35120_4_gram5_run0 := by decide +kernel

private def box35120_4_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram5_run0.bind (run row35120Orientation.signs 8 0x321021a9329792a6a27696a4a17476539253a7912180967094706470637060977385a1947583927382735273))).map Grid.toRows)
private def box35120_4_gram5_run8 : Option (Grid 11) := box35120_4_gram5_run8Rows.map Grid.ofRows
private theorem box35120_4_gram5_run8_eq : (box35120_4_gram5_run0.bind (run row35120Orientation.signs 8 0x321021a9329792a6a27696a4a17476539253a7912180967094706470637060977385a1947583927382735273)) = box35120_4_gram5_run8 := by decide +kernel

private def box35120_4_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram5_run8.bind (run row35120Orientation.signs 8 0x321021a9329792a6a27696a4a17476539253a7912180967094706470))).map Grid.toRows)
private def box35120_4_gram5_run16 : Option (Grid 11) := box35120_4_gram5_run16Rows.map Grid.ofRows
private theorem box35120_4_gram5_run16_eq : (box35120_4_gram5_run8.bind (run row35120Orientation.signs 8 0x321021a9329792a6a27696a4a17476539253a7912180967094706470)) = box35120_4_gram5_run16 := by decide +kernel

private def box35120_4_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram5_run16.bind (run row35120Orientation.signs 6 0x321021a9329792a6a27696a4))).map Grid.toRows)
private def box35120_4_gram5_run24 : Option (Grid 11) := box35120_4_gram5_run24Rows.map Grid.ofRows
private theorem box35120_4_gram5_run24_eq : (box35120_4_gram5_run16.bind (run row35120Orientation.signs 6 0x321021a9329792a6a27696a4)) = box35120_4_gram5_run24 := by decide +kernel

private theorem box35120_4_gram5_run : box35120_4_gram4_left.bind (run row35120Orientation.signs 30 0x321021a9329792a6a27696a4a17476539253a7912180967094706470637060977385a194758392738273527391739073807376538253758132707130) = box35120_4_gram5_run24 :=
  run_from_eq row35120Orientation.signs 8 22 0x321021a9329792a6a27696a4a17476539253a7912180967094706470637060977385a194758392738273527391739073807376538253758132707130 box35120_4_gram5_run0_eq (run_from_eq row35120Orientation.signs 8 14 0x321021a9329792a6a27696a4a17476539253a7912180967094706470637060977385a1947583927382735273 box35120_4_gram5_run8_eq (run_from_eq row35120Orientation.signs 8 6 0x321021a9329792a6a27696a4a17476539253a7912180967094706470 box35120_4_gram5_run16_eq (box35120_4_gram5_run24_eq)))

def box35120_4_gram5 : Tree 11 := .close 30 0x321021a9329792a6a27696a4a17476539253a7912180967094706470637060977385a194758392738273527391739073807376538253758132707130
private theorem box35120_4_gram5_checked : box35120_4_gram5.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box35120_4_gram5_run (by decide +kernel)

private def box35120_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram4_right.bind (run row35120Orientation.signs 8 0x94a696a496709470647076206097978390737653758163707130))).map Grid.toRows)
private def box35120_4_gram6_run0 : Option (Grid 11) := box35120_4_gram6_run0Rows.map Grid.ofRows
private theorem box35120_4_gram6_run0_eq : (box35120_4_gram4_right.bind (run row35120Orientation.signs 8 0x94a696a496709470647076206097978390737653758163707130)) = box35120_4_gram6_run0 := by decide +kernel

private def box35120_4_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram6_run0.bind (run row35120Orientation.signs 5 0x94a696a4967094706470))).map Grid.toRows)
private def box35120_4_gram6_run8 : Option (Grid 11) := box35120_4_gram6_run8Rows.map Grid.ofRows
private theorem box35120_4_gram6_run8_eq : (box35120_4_gram6_run0.bind (run row35120Orientation.signs 5 0x94a696a4967094706470)) = box35120_4_gram6_run8 := by decide +kernel

private theorem box35120_4_gram6_run : box35120_4_gram4_right.bind (run row35120Orientation.signs 13 0x94a696a496709470647076206097978390737653758163707130) = box35120_4_gram6_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x94a696a496709470647076206097978390737653758163707130 box35120_4_gram6_run0_eq (box35120_4_gram6_run8_eq)

def box35120_4_gram6 : Tree 11 := .close 13 0x94a696a496709470647076206097978390737653758163707130
private theorem box35120_4_gram6_checked : box35120_4_gram6.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box35120_4_gram6_run (by decide +kernel)

def box35120_4_gram4 : Tree 11 := .split 11 0x64a99670609776537581632071849470847032707130 3 7 (45552344737932) box35120_4_gram5 box35120_4_gram6
private theorem box35120_4_gram4_checked : box35120_4_gram4.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box35120_4_gram4_run box35120_4_gram4_left_eq box35120_4_gram4_right_eq box35120_4_gram5_checked box35120_4_gram6_checked

def box35120_4_gram2 : Tree 11 := .split 9 0x765363209283825332505273507375817130 0 7 (42575925275774) box35120_4_gram3 box35120_4_gram4
private theorem box35120_4_gram2_checked : box35120_4_gram2.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box35120_4_gram2_run box35120_4_gram2_left_eq box35120_4_gram2_right_eq box35120_4_gram3_checked box35120_4_gram4_checked

private def box35120_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram1_right.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a194719380737653703275814081632191807180947084703270213073206320321060978073765370327581408163218470327021307320632032107193807370328251602121307320321021303270))).map Grid.toRows)
private def box35120_4_gram7_run0 : Option (Grid 11) := box35120_4_gram7_run0Rows.map Grid.ofRows
private theorem box35120_4_gram7_run0_eq : (box35120_4_gram1_right.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a194719380737653703275814081632191807180947084703270213073206320321060978073765370327581408163218470327021307320632032107193807370328251602121307320321021303270)) = box35120_4_gram7_run0 := by decide +kernel

private def box35120_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram7_run0.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a1947193807376537032758140816321918071809470847032702130732063203210609780737653703275814081632184703270213073206320321071938073))).map Grid.toRows)
private def box35120_4_gram7_run8 : Option (Grid 11) := box35120_4_gram7_run8Rows.map Grid.ofRows
private theorem box35120_4_gram7_run8_eq : (box35120_4_gram7_run0.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a1947193807376537032758140816321918071809470847032702130732063203210609780737653703275814081632184703270213073206320321071938073)) = box35120_4_gram7_run8 := by decide +kernel

private def box35120_4_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram7_run8.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a19471938073765370327581408163219180718094708470327021307320632032106097807376537032758140816321))).map Grid.toRows)
private def box35120_4_gram7_run16 : Option (Grid 11) := box35120_4_gram7_run16Rows.map Grid.ofRows
private theorem box35120_4_gram7_run16_eq : (box35120_4_gram7_run8.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a19471938073765370327581408163219180718094708470327021307320632032106097807376537032758140816321)) = box35120_4_gram7_run16 := by decide +kernel

private def box35120_4_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram7_run16.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a194719380737653703275814081632191807180947084703270213073206320))).map Grid.toRows)
private def box35120_4_gram7_run24 : Option (Grid 11) := box35120_4_gram7_run24Rows.map Grid.ofRows
private theorem box35120_4_gram7_run24_eq : (box35120_4_gram7_run16.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a194719380737653703275814081632191807180947084703270213073206320)) = box35120_4_gram7_run24 := by decide +kernel

private def box35120_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram7_run24.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a1947193807376537032758140816321))).map Grid.toRows)
private def box35120_4_gram7_run32 : Option (Grid 11) := box35120_4_gram7_run32Rows.map Grid.ofRows
private theorem box35120_4_gram7_run32_eq : (box35120_4_gram7_run24.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a1947193807376537032758140816321)) = box35120_4_gram7_run32 := by decide +kernel

private def box35120_4_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram7_run32.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097))).map Grid.toRows)
private def box35120_4_gram7_run40 : Option (Grid 11) := box35120_4_gram7_run40Rows.map Grid.ofRows
private theorem box35120_4_gram7_run40_eq : (box35120_4_gram7_run32.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097)) = box35120_4_gram7_run40 := by decide +kernel

private def box35120_4_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram7_run40.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a2814081))).map Grid.toRows)
private def box35120_4_gram7_run48 : Option (Grid 11) := box35120_4_gram7_run48Rows.map Grid.ofRows
private theorem box35120_4_gram7_run48_eq : (box35120_4_gram7_run40.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a2814081)) = box35120_4_gram7_run48 := by decide +kernel

private def box35120_4_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram7_run48.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097))).map Grid.toRows)
private def box35120_4_gram7_run56 : Option (Grid 11) := box35120_4_gram7_run56Rows.map Grid.ofRows
private theorem box35120_4_gram7_run56_eq : (box35120_4_gram7_run48.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097)) = box35120_4_gram7_run56 := by decide +kernel

private def box35120_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram7_run56.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271))).map Grid.toRows)
private def box35120_4_gram7_run64 : Option (Grid 11) := box35120_4_gram7_run64Rows.map Grid.ofRows
private theorem box35120_4_gram7_run64_eq : (box35120_4_gram7_run56.bind (run row35120Orientation.signs 8 0x90a4a0624081947084706097a2748073765370327581428140818271)) = box35120_4_gram7_run64 := by decide +kernel

private def box35120_4_gram7_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram7_run64.bind (run row35120Orientation.signs 6 0x90a4a0624081947084706097))).map Grid.toRows)
private def box35120_4_gram7_run72 : Option (Grid 11) := box35120_4_gram7_run72Rows.map Grid.ofRows
private theorem box35120_4_gram7_run72_eq : (box35120_4_gram7_run64.bind (run row35120Orientation.signs 6 0x90a4a0624081947084706097)) = box35120_4_gram7_run72 := by decide +kernel

private theorem box35120_4_gram7_run : box35120_4_gram1_right.bind (run row35120Orientation.signs 78 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a194719380737653703275814081632191807180947084703270213073206320321060978073765370327581408163218470327021307320632032107193807370328251602121307320321021303270) = box35120_4_gram7_run72 :=
  run_from_eq row35120Orientation.signs 8 70 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a194719380737653703275814081632191807180947084703270213073206320321060978073765370327581408163218470327021307320632032107193807370328251602121307320321021303270 box35120_4_gram7_run0_eq (run_from_eq row35120Orientation.signs 8 62 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a1947193807376537032758140816321918071809470847032702130732063203210609780737653703275814081632184703270213073206320321071938073 box35120_4_gram7_run8_eq (run_from_eq row35120Orientation.signs 8 54 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a19471938073765370327581408163219180718094708470327021307320632032106097807376537032758140816321 box35120_4_gram7_run16_eq (run_from_eq row35120Orientation.signs 8 46 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a194719380737653703275814081632191807180947084703270213073206320 box35120_4_gram7_run24_eq (run_from_eq row35120Orientation.signs 8 38 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a1947193807376537032758140816321 box35120_4_gram7_run32_eq (run_from_eq row35120Orientation.signs 8 30 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097 box35120_4_gram7_run40_eq (run_from_eq row35120Orientation.signs 8 22 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a2814081 box35120_4_gram7_run48_eq (run_from_eq row35120Orientation.signs 8 14 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097 box35120_4_gram7_run56_eq (run_from_eq row35120Orientation.signs 8 6 0x90a4a0624081947084706097a2748073765370327581428140818271 box35120_4_gram7_run64_eq (box35120_4_gram7_run72_eq)))))))))

def box35120_4_gram7 : Tree 11 := .close 78 0x90a4a0624081947084706097a2748073765370327581428140818271a7907180847021307320632032106097719380737653a0627032a791a28140818271a041327021307320632032106097a194719380737653703275814081632191807180947084703270213073206320321060978073765370327581408163218470327021307320632032107193807370328251602121307320321021303270
private theorem box35120_4_gram7_checked : box35120_4_gram7.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box35120_4_gram7_run (by decide +kernel)

def box35120_4_gram1 : Tree 11 := .split 3 0x849071909470 3 7 (88868049801812) box35120_4_gram2 box35120_4_gram7
private theorem box35120_4_gram1_checked : box35120_4_gram1.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box35120_4_gram1_run box35120_4_gram1_left_eq box35120_4_gram1_right_eq box35120_4_gram2_checked box35120_4_gram7_checked

private def box35120_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram0_right.bind (run row35120Orientation.signs 1 0x6072))).map Grid.toRows)
private def box35120_4_gram8_run0 : Option (Grid 11) := box35120_4_gram8_run0Rows.map Grid.ofRows
private theorem box35120_4_gram8_run0_eq : (box35120_4_gram0_right.bind (run row35120Orientation.signs 1 0x6072)) = box35120_4_gram8_run0 := by decide +kernel

private theorem box35120_4_gram8_run : box35120_4_gram0_right.bind (run row35120Orientation.signs 1 0x6072) = box35120_4_gram8_run0 :=
  box35120_4_gram8_run0_eq

private def box35120_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram8_run0 0 0 3 7 (99301849467190) false).map Grid.toRows)
private def box35120_4_gram8_left : Option (Grid 11) := box35120_4_gram8_leftRows.map Grid.ofRows
private theorem box35120_4_gram8_left_eq : splitChild? row35120Orientation.signs box35120_4_gram8_run0 0 0 3 7 (99301849467190) false = box35120_4_gram8_left := by decide +kernel

private def box35120_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram8_run0 0 0 3 7 (99301849467190) true).map Grid.toRows)
private def box35120_4_gram8_right : Option (Grid 11) := box35120_4_gram8_rightRows.map Grid.ofRows
private theorem box35120_4_gram8_right_eq : splitChild? row35120Orientation.signs box35120_4_gram8_run0 0 0 3 7 (99301849467190) true = box35120_4_gram8_right := by decide +kernel

private def box35120_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram8_left.bind (run row35120Orientation.signs 1 0x7583))).map Grid.toRows)
private def box35120_4_gram9_run0 : Option (Grid 11) := box35120_4_gram9_run0Rows.map Grid.ofRows
private theorem box35120_4_gram9_run0_eq : (box35120_4_gram8_left.bind (run row35120Orientation.signs 1 0x7583)) = box35120_4_gram9_run0 := by decide +kernel

private theorem box35120_4_gram9_run : box35120_4_gram8_left.bind (run row35120Orientation.signs 1 0x7583) = box35120_4_gram9_run0 :=
  box35120_4_gram9_run0_eq

private def box35120_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram9_run0 0 0 0 7 (145103347932143) false).map Grid.toRows)
private def box35120_4_gram9_left : Option (Grid 11) := box35120_4_gram9_leftRows.map Grid.ofRows
private theorem box35120_4_gram9_left_eq : splitChild? row35120Orientation.signs box35120_4_gram9_run0 0 0 0 7 (145103347932143) false = box35120_4_gram9_left := by decide +kernel

private def box35120_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram9_run0 0 0 0 7 (145103347932143) true).map Grid.toRows)
private def box35120_4_gram9_right : Option (Grid 11) := box35120_4_gram9_rightRows.map Grid.ofRows
private theorem box35120_4_gram9_right_eq : splitChild? row35120Orientation.signs box35120_4_gram9_run0 0 0 0 7 (145103347932143) true = box35120_4_gram9_right := by decide +kernel

private def box35120_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram9_left.bind (run row35120Orientation.signs 2 0x92838270))).map Grid.toRows)
private def box35120_4_gram10_run0 : Option (Grid 11) := box35120_4_gram10_run0Rows.map Grid.ofRows
private theorem box35120_4_gram10_run0_eq : (box35120_4_gram9_left.bind (run row35120Orientation.signs 2 0x92838270)) = box35120_4_gram10_run0 := by decide +kernel

private theorem box35120_4_gram10_run : box35120_4_gram9_left.bind (run row35120Orientation.signs 2 0x92838270) = box35120_4_gram10_run0 :=
  box35120_4_gram10_run0_eq

private def box35120_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram10_run0 0 0 3 7 (50769244570621) false).map Grid.toRows)
private def box35120_4_gram10_left : Option (Grid 11) := box35120_4_gram10_leftRows.map Grid.ofRows
private theorem box35120_4_gram10_left_eq : splitChild? row35120Orientation.signs box35120_4_gram10_run0 0 0 3 7 (50769244570621) false = box35120_4_gram10_left := by decide +kernel

private def box35120_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram10_run0 0 0 3 7 (50769244570621) true).map Grid.toRows)
private def box35120_4_gram10_right : Option (Grid 11) := box35120_4_gram10_rightRows.map Grid.ofRows
private theorem box35120_4_gram10_right_eq : splitChild? row35120Orientation.signs box35120_4_gram10_run0 0 0 3 7 (50769244570621) true = box35120_4_gram10_right := by decide +kernel

private def box35120_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram10_left.bind (run row35120Orientation.signs 8 0x92a6a274a793a35242818471719096709270213076206097a596908395735273807382539670327076206097768575837183))).map Grid.toRows)
private def box35120_4_gram11_run0 : Option (Grid 11) := box35120_4_gram11_run0Rows.map Grid.ofRows
private theorem box35120_4_gram11_run0_eq : (box35120_4_gram10_left.bind (run row35120Orientation.signs 8 0x92a6a274a793a35242818471719096709270213076206097a596908395735273807382539670327076206097768575837183)) = box35120_4_gram11_run0 := by decide +kernel

private def box35120_4_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram11_run0.bind (run row35120Orientation.signs 8 0x92a6a274a793a35242818471719096709270213076206097a5969083957352738073))).map Grid.toRows)
private def box35120_4_gram11_run8 : Option (Grid 11) := box35120_4_gram11_run8Rows.map Grid.ofRows
private theorem box35120_4_gram11_run8_eq : (box35120_4_gram11_run0.bind (run row35120Orientation.signs 8 0x92a6a274a793a35242818471719096709270213076206097a5969083957352738073)) = box35120_4_gram11_run8 := by decide +kernel

private def box35120_4_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram11_run8.bind (run row35120Orientation.signs 8 0x92a6a274a793a35242818471719096709270))).map Grid.toRows)
private def box35120_4_gram11_run16 : Option (Grid 11) := box35120_4_gram11_run16Rows.map Grid.ofRows
private theorem box35120_4_gram11_run16_eq : (box35120_4_gram11_run8.bind (run row35120Orientation.signs 8 0x92a6a274a793a35242818471719096709270)) = box35120_4_gram11_run16 := by decide +kernel

private def box35120_4_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram11_run16.bind (run row35120Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box35120_4_gram11_run24 : Option (Grid 11) := box35120_4_gram11_run24Rows.map Grid.ofRows
private theorem box35120_4_gram11_run24_eq : (box35120_4_gram11_run16.bind (run row35120Orientation.signs 1 0x92a6)) = box35120_4_gram11_run24 := by decide +kernel

private theorem box35120_4_gram11_run : box35120_4_gram10_left.bind (run row35120Orientation.signs 25 0x92a6a274a793a35242818471719096709270213076206097a596908395735273807382539670327076206097768575837183) = box35120_4_gram11_run24 :=
  run_from_eq row35120Orientation.signs 8 17 0x92a6a274a793a35242818471719096709270213076206097a596908395735273807382539670327076206097768575837183 box35120_4_gram11_run0_eq (run_from_eq row35120Orientation.signs 8 9 0x92a6a274a793a35242818471719096709270213076206097a5969083957352738073 box35120_4_gram11_run8_eq (run_from_eq row35120Orientation.signs 8 1 0x92a6a274a793a35242818471719096709270 box35120_4_gram11_run16_eq (box35120_4_gram11_run24_eq)))

def box35120_4_gram11 : Tree 11 := .close 25 0x92a6a274a793a35242818471719096709270213076206097a596908395735273807382539670327076206097768575837183
private theorem box35120_4_gram11_checked : box35120_4_gram11.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box35120_4_gram11_run (by decide +kernel)

private def box35120_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram10_right.bind (run row35120Orientation.signs 8 0x7320329792a6a253a596967092707620609790737653637297839573527376536372758132707130))).map Grid.toRows)
private def box35120_4_gram12_run0 : Option (Grid 11) := box35120_4_gram12_run0Rows.map Grid.ofRows
private theorem box35120_4_gram12_run0_eq : (box35120_4_gram10_right.bind (run row35120Orientation.signs 8 0x7320329792a6a253a596967092707620609790737653637297839573527376536372758132707130)) = box35120_4_gram12_run0 := by decide +kernel

private def box35120_4_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram12_run0.bind (run row35120Orientation.signs 8 0x7320329792a6a253a5969670927076206097907376536372))).map Grid.toRows)
private def box35120_4_gram12_run8 : Option (Grid 11) := box35120_4_gram12_run8Rows.map Grid.ofRows
private theorem box35120_4_gram12_run8_eq : (box35120_4_gram12_run0.bind (run row35120Orientation.signs 8 0x7320329792a6a253a5969670927076206097907376536372)) = box35120_4_gram12_run8 := by decide +kernel

private def box35120_4_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram12_run8.bind (run row35120Orientation.signs 4 0x7320329792a6a253))).map Grid.toRows)
private def box35120_4_gram12_run16 : Option (Grid 11) := box35120_4_gram12_run16Rows.map Grid.ofRows
private theorem box35120_4_gram12_run16_eq : (box35120_4_gram12_run8.bind (run row35120Orientation.signs 4 0x7320329792a6a253)) = box35120_4_gram12_run16 := by decide +kernel

private theorem box35120_4_gram12_run : box35120_4_gram10_right.bind (run row35120Orientation.signs 20 0x7320329792a6a253a596967092707620609790737653637297839573527376536372758132707130) = box35120_4_gram12_run16 :=
  run_from_eq row35120Orientation.signs 8 12 0x7320329792a6a253a596967092707620609790737653637297839573527376536372758132707130 box35120_4_gram12_run0_eq (run_from_eq row35120Orientation.signs 8 4 0x7320329792a6a253a5969670927076206097907376536372 box35120_4_gram12_run8_eq (box35120_4_gram12_run16_eq))

def box35120_4_gram12 : Tree 11 := .close 20 0x7320329792a6a253a596967092707620609790737653637297839573527376536372758132707130
private theorem box35120_4_gram12_checked : box35120_4_gram12.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box35120_4_gram12_run (by decide +kernel)

def box35120_4_gram10 : Tree 11 := .split 2 0x92838270 3 7 (50769244570621) box35120_4_gram11 box35120_4_gram12
private theorem box35120_4_gram10_checked : box35120_4_gram10.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box35120_4_gram10_run box35120_4_gram10_left_eq box35120_4_gram10_right_eq box35120_4_gram11_checked box35120_4_gram12_checked

private def box35120_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram9_right.bind (run row35120Orientation.signs 6 0x327092838253607273817190))).map Grid.toRows)
private def box35120_4_gram13_run0 : Option (Grid 11) := box35120_4_gram13_run0Rows.map Grid.ofRows
private theorem box35120_4_gram13_run0_eq : (box35120_4_gram9_right.bind (run row35120Orientation.signs 6 0x327092838253607273817190)) = box35120_4_gram13_run0 := by decide +kernel

private theorem box35120_4_gram13_run : box35120_4_gram9_right.bind (run row35120Orientation.signs 6 0x327092838253607273817190) = box35120_4_gram13_run0 :=
  box35120_4_gram13_run0_eq

private def box35120_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram13_run0 0 0 3 7 (58575464854721) false).map Grid.toRows)
private def box35120_4_gram13_left : Option (Grid 11) := box35120_4_gram13_leftRows.map Grid.ofRows
private theorem box35120_4_gram13_left_eq : splitChild? row35120Orientation.signs box35120_4_gram13_run0 0 0 3 7 (58575464854721) false = box35120_4_gram13_left := by decide +kernel

private def box35120_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram13_run0 0 0 3 7 (58575464854721) true).map Grid.toRows)
private def box35120_4_gram13_right : Option (Grid 11) := box35120_4_gram13_rightRows.map Grid.ofRows
private theorem box35120_4_gram13_right_eq : splitChild? row35120Orientation.signs box35120_4_gram13_run0 0 0 3 7 (58575464854721) true = box35120_4_gram13_right := by decide +kernel

private def box35120_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram13_left.bind (run row35120Orientation.signs 8 0x95609650609790838073507376536072968576857583957386536320))).map Grid.toRows)
private def box35120_4_gram14_run0 : Option (Grid 11) := box35120_4_gram14_run0Rows.map Grid.ofRows
private theorem box35120_4_gram14_run0_eq : (box35120_4_gram13_left.bind (run row35120Orientation.signs 8 0x95609650609790838073507376536072968576857583957386536320)) = box35120_4_gram14_run0 := by decide +kernel

private def box35120_4_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram14_run0.bind (run row35120Orientation.signs 6 0x956096506097908380735073))).map Grid.toRows)
private def box35120_4_gram14_run8 : Option (Grid 11) := box35120_4_gram14_run8Rows.map Grid.ofRows
private theorem box35120_4_gram14_run8_eq : (box35120_4_gram14_run0.bind (run row35120Orientation.signs 6 0x956096506097908380735073)) = box35120_4_gram14_run8 := by decide +kernel

private theorem box35120_4_gram14_run : box35120_4_gram13_left.bind (run row35120Orientation.signs 14 0x95609650609790838073507376536072968576857583957386536320) = box35120_4_gram14_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x95609650609790838073507376536072968576857583957386536320 box35120_4_gram14_run0_eq (box35120_4_gram14_run8_eq)

def box35120_4_gram14 : Tree 11 := .close 14 0x95609650609790838073507376536072968576857583957386536320
private theorem box35120_4_gram14_checked : box35120_4_gram14.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box35120_4_gram14_run (by decide +kernel)

private def box35120_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram13_right.bind (run row35120Orientation.signs 8 0x7653607263207653607263207653637260729783908395738073765363723270))).map Grid.toRows)
private def box35120_4_gram15_run0 : Option (Grid 11) := box35120_4_gram15_run0Rows.map Grid.ofRows
private theorem box35120_4_gram15_run0_eq : (box35120_4_gram13_right.bind (run row35120Orientation.signs 8 0x7653607263207653607263207653637260729783908395738073765363723270)) = box35120_4_gram15_run0 := by decide +kernel

private def box35120_4_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram15_run0.bind (run row35120Orientation.signs 8 0x76536072632076536072632076536372))).map Grid.toRows)
private def box35120_4_gram15_run8 : Option (Grid 11) := box35120_4_gram15_run8Rows.map Grid.ofRows
private theorem box35120_4_gram15_run8_eq : (box35120_4_gram15_run0.bind (run row35120Orientation.signs 8 0x76536072632076536072632076536372)) = box35120_4_gram15_run8 := by decide +kernel

private theorem box35120_4_gram15_run : box35120_4_gram13_right.bind (run row35120Orientation.signs 16 0x7653607263207653607263207653637260729783908395738073765363723270) = box35120_4_gram15_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x7653607263207653607263207653637260729783908395738073765363723270 box35120_4_gram15_run0_eq (box35120_4_gram15_run8_eq)

private def box35120_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram15_run8 0 0 0 7 (170735203596235) false).map Grid.toRows)
private def box35120_4_gram15_left : Option (Grid 11) := box35120_4_gram15_leftRows.map Grid.ofRows
private theorem box35120_4_gram15_left_eq : splitChild? row35120Orientation.signs box35120_4_gram15_run8 0 0 0 7 (170735203596235) false = box35120_4_gram15_left := by decide +kernel

private def box35120_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram15_run8 0 0 0 7 (170735203596235) true).map Grid.toRows)
private def box35120_4_gram15_right : Option (Grid 11) := box35120_4_gram15_rightRows.map Grid.ofRows
private theorem box35120_4_gram15_right_eq : splitChild? row35120Orientation.signs box35120_4_gram15_run8 0 0 0 7 (170735203596235) true = box35120_4_gram15_right := by decide +kernel

private def box35120_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram15_left.bind (run row35120Orientation.signs 7 0x92a6a253a5965273967092703270))).map Grid.toRows)
private def box35120_4_gram16_run0 : Option (Grid 11) := box35120_4_gram16_run0Rows.map Grid.ofRows
private theorem box35120_4_gram16_run0_eq : (box35120_4_gram15_left.bind (run row35120Orientation.signs 7 0x92a6a253a5965273967092703270)) = box35120_4_gram16_run0 := by decide +kernel

private theorem box35120_4_gram16_run : box35120_4_gram15_left.bind (run row35120Orientation.signs 7 0x92a6a253a5965273967092703270) = box35120_4_gram16_run0 :=
  box35120_4_gram16_run0_eq

def box35120_4_gram16 : Tree 11 := .close 7 0x92a6a253a5965273967092703270
private theorem box35120_4_gram16_checked : box35120_4_gram16.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box35120_4_gram16_run (by decide +kernel)

private def box35120_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram15_right.bind (run row35120Orientation.signs 8 0x92a6a253a59696509573607275815081719092709083527391738073719096703270))).map Grid.toRows)
private def box35120_4_gram17_run0 : Option (Grid 11) := box35120_4_gram17_run0Rows.map Grid.ofRows
private theorem box35120_4_gram17_run0_eq : (box35120_4_gram15_right.bind (run row35120Orientation.signs 8 0x92a6a253a59696509573607275815081719092709083527391738073719096703270)) = box35120_4_gram17_run0 := by decide +kernel

private def box35120_4_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram17_run0.bind (run row35120Orientation.signs 8 0x92a6a253a596965095736072758150817190))).map Grid.toRows)
private def box35120_4_gram17_run8 : Option (Grid 11) := box35120_4_gram17_run8Rows.map Grid.ofRows
private theorem box35120_4_gram17_run8_eq : (box35120_4_gram17_run0.bind (run row35120Orientation.signs 8 0x92a6a253a596965095736072758150817190)) = box35120_4_gram17_run8 := by decide +kernel

private def box35120_4_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram17_run8.bind (run row35120Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box35120_4_gram17_run16 : Option (Grid 11) := box35120_4_gram17_run16Rows.map Grid.ofRows
private theorem box35120_4_gram17_run16_eq : (box35120_4_gram17_run8.bind (run row35120Orientation.signs 1 0x92a6)) = box35120_4_gram17_run16 := by decide +kernel

private theorem box35120_4_gram17_run : box35120_4_gram15_right.bind (run row35120Orientation.signs 17 0x92a6a253a59696509573607275815081719092709083527391738073719096703270) = box35120_4_gram17_run16 :=
  run_from_eq row35120Orientation.signs 8 9 0x92a6a253a59696509573607275815081719092709083527391738073719096703270 box35120_4_gram17_run0_eq (run_from_eq row35120Orientation.signs 8 1 0x92a6a253a596965095736072758150817190 box35120_4_gram17_run8_eq (box35120_4_gram17_run16_eq))

def box35120_4_gram17 : Tree 11 := .close 17 0x92a6a253a59696509573607275815081719092709083527391738073719096703270
private theorem box35120_4_gram17_checked : box35120_4_gram17.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box35120_4_gram17_run (by decide +kernel)

def box35120_4_gram15 : Tree 11 := .split 16 0x7653607263207653607263207653637260729783908395738073765363723270 0 7 (170735203596235) box35120_4_gram16 box35120_4_gram17
private theorem box35120_4_gram15_checked : box35120_4_gram15.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box35120_4_gram15_run box35120_4_gram15_left_eq box35120_4_gram15_right_eq box35120_4_gram16_checked box35120_4_gram17_checked

def box35120_4_gram13 : Tree 11 := .split 6 0x327092838253607273817190 3 7 (58575464854721) box35120_4_gram14 box35120_4_gram15
private theorem box35120_4_gram13_checked : box35120_4_gram13.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box35120_4_gram13_run box35120_4_gram13_left_eq box35120_4_gram13_right_eq box35120_4_gram14_checked box35120_4_gram15_checked

def box35120_4_gram9 : Tree 11 := .split 1 0x7583 0 7 (145103347932143) box35120_4_gram10 box35120_4_gram13
private theorem box35120_4_gram9_checked : box35120_4_gram9.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box35120_4_gram9_run box35120_4_gram9_left_eq box35120_4_gram9_right_eq box35120_4_gram10_checked box35120_4_gram13_checked

private theorem box35120_4_gram18_run : box35120_4_gram8_right.bind (run row35120Orientation.signs 0 0x0) = box35120_4_gram8_right :=
  run_from_zero row35120Orientation.signs 0 box35120_4_gram8_right

private def box35120_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram8_right 0 0 0 7 (145103347932143) false).map Grid.toRows)
private def box35120_4_gram18_left : Option (Grid 11) := box35120_4_gram18_leftRows.map Grid.ofRows
private theorem box35120_4_gram18_left_eq : splitChild? row35120Orientation.signs box35120_4_gram8_right 0 0 0 7 (145103347932143) false = box35120_4_gram18_left := by decide +kernel

private def box35120_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram8_right 0 0 0 7 (145103347932143) true).map Grid.toRows)
private def box35120_4_gram18_right : Option (Grid 11) := box35120_4_gram18_rightRows.map Grid.ofRows
private theorem box35120_4_gram18_right_eq : splitChild? row35120Orientation.signs box35120_4_gram8_right 0 0 0 7 (145103347932143) true = box35120_4_gram18_right := by decide +kernel

private def box35120_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram18_left.bind (run row35120Orientation.signs 2 0x92838270))).map Grid.toRows)
private def box35120_4_gram19_run0 : Option (Grid 11) := box35120_4_gram19_run0Rows.map Grid.ofRows
private theorem box35120_4_gram19_run0_eq : (box35120_4_gram18_left.bind (run row35120Orientation.signs 2 0x92838270)) = box35120_4_gram19_run0 := by decide +kernel

private theorem box35120_4_gram19_run : box35120_4_gram18_left.bind (run row35120Orientation.signs 2 0x92838270) = box35120_4_gram19_run0 :=
  box35120_4_gram19_run0_eq

private def box35120_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram19_run0 0 0 3 7 (147834454363759) false).map Grid.toRows)
private def box35120_4_gram19_left : Option (Grid 11) := box35120_4_gram19_leftRows.map Grid.ofRows
private theorem box35120_4_gram19_left_eq : splitChild? row35120Orientation.signs box35120_4_gram19_run0 0 0 3 7 (147834454363759) false = box35120_4_gram19_left := by decide +kernel

private def box35120_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram19_run0 0 0 3 7 (147834454363759) true).map Grid.toRows)
private def box35120_4_gram19_right : Option (Grid 11) := box35120_4_gram19_rightRows.map Grid.ofRows
private theorem box35120_4_gram19_right_eq : splitChild? row35120Orientation.signs box35120_4_gram19_run0 0 0 3 7 (147834454363759) true = box35120_4_gram19_right := by decide +kernel

private def box35120_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram19_left.bind (run row35120Orientation.signs 3 0x978380733270))).map Grid.toRows)
private def box35120_4_gram20_run0 : Option (Grid 11) := box35120_4_gram20_run0Rows.map Grid.ofRows
private theorem box35120_4_gram20_run0_eq : (box35120_4_gram19_left.bind (run row35120Orientation.signs 3 0x978380733270)) = box35120_4_gram20_run0 := by decide +kernel

private theorem box35120_4_gram20_run : box35120_4_gram19_left.bind (run row35120Orientation.signs 3 0x978380733270) = box35120_4_gram20_run0 :=
  box35120_4_gram20_run0_eq

private def box35120_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram20_run0 0 0 0 7 (119471492268051) false).map Grid.toRows)
private def box35120_4_gram20_left : Option (Grid 11) := box35120_4_gram20_leftRows.map Grid.ofRows
private theorem box35120_4_gram20_left_eq : splitChild? row35120Orientation.signs box35120_4_gram20_run0 0 0 0 7 (119471492268051) false = box35120_4_gram20_left := by decide +kernel

private def box35120_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram20_run0 0 0 0 7 (119471492268051) true).map Grid.toRows)
private def box35120_4_gram20_right : Option (Grid 11) := box35120_4_gram20_rightRows.map Grid.ofRows
private theorem box35120_4_gram20_right_eq : splitChild? row35120Orientation.signs box35120_4_gram20_run0 0 0 0 7 (119471492268051) true = box35120_4_gram20_right := by decide +kernel

private def box35120_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram20_left.bind (run row35120Orientation.signs 8 0x907292a6a274a7914281918096708470a194807376537581602121809470827071306320))).map Grid.toRows)
private def box35120_4_gram21_run0 : Option (Grid 11) := box35120_4_gram21_run0Rows.map Grid.ofRows
private theorem box35120_4_gram21_run0_eq : (box35120_4_gram20_left.bind (run row35120Orientation.signs 8 0x907292a6a274a7914281918096708470a194807376537581602121809470827071306320)) = box35120_4_gram21_run0 := by decide +kernel

private def box35120_4_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram21_run0.bind (run row35120Orientation.signs 8 0x907292a6a274a7914281918096708470a1948073))).map Grid.toRows)
private def box35120_4_gram21_run8 : Option (Grid 11) := box35120_4_gram21_run8Rows.map Grid.ofRows
private theorem box35120_4_gram21_run8_eq : (box35120_4_gram21_run0.bind (run row35120Orientation.signs 8 0x907292a6a274a7914281918096708470a1948073)) = box35120_4_gram21_run8 := by decide +kernel

private def box35120_4_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram21_run8.bind (run row35120Orientation.signs 2 0x907292a6))).map Grid.toRows)
private def box35120_4_gram21_run16 : Option (Grid 11) := box35120_4_gram21_run16Rows.map Grid.ofRows
private theorem box35120_4_gram21_run16_eq : (box35120_4_gram21_run8.bind (run row35120Orientation.signs 2 0x907292a6)) = box35120_4_gram21_run16 := by decide +kernel

private theorem box35120_4_gram21_run : box35120_4_gram20_left.bind (run row35120Orientation.signs 18 0x907292a6a274a7914281918096708470a194807376537581602121809470827071306320) = box35120_4_gram21_run16 :=
  run_from_eq row35120Orientation.signs 8 10 0x907292a6a274a7914281918096708470a194807376537581602121809470827071306320 box35120_4_gram21_run0_eq (run_from_eq row35120Orientation.signs 8 2 0x907292a6a274a7914281918096708470a1948073 box35120_4_gram21_run8_eq (box35120_4_gram21_run16_eq))

def box35120_4_gram21 : Tree 11 := .close 18 0x907292a6a274a7914281918096708470a194807376537581602121809470827071306320
private theorem box35120_4_gram21_checked : box35120_4_gram21.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box35120_4_gram21_run (by decide +kernel)

private def box35120_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram20_right.bind (run row35120Orientation.signs 4 0x6320607221803270))).map Grid.toRows)
private def box35120_4_gram22_run0 : Option (Grid 11) := box35120_4_gram22_run0Rows.map Grid.ofRows
private theorem box35120_4_gram22_run0_eq : (box35120_4_gram20_right.bind (run row35120Orientation.signs 4 0x6320607221803270)) = box35120_4_gram22_run0 := by decide +kernel

private theorem box35120_4_gram22_run : box35120_4_gram20_right.bind (run row35120Orientation.signs 4 0x6320607221803270) = box35120_4_gram22_run0 :=
  box35120_4_gram22_run0_eq

private def box35120_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram22_run0 0 0 3 7 (123568151915474) false).map Grid.toRows)
private def box35120_4_gram22_left : Option (Grid 11) := box35120_4_gram22_leftRows.map Grid.ofRows
private theorem box35120_4_gram22_left_eq : splitChild? row35120Orientation.signs box35120_4_gram22_run0 0 0 3 7 (123568151915474) false = box35120_4_gram22_left := by decide +kernel

private def box35120_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram22_run0 0 0 3 7 (123568151915474) true).map Grid.toRows)
private def box35120_4_gram22_right : Option (Grid 11) := box35120_4_gram22_rightRows.map Grid.ofRows
private theorem box35120_4_gram22_right_eq : splitChild? row35120Orientation.signs box35120_4_gram22_run0 0 0 3 7 (123568151915474) true = box35120_4_gram22_right := by decide +kernel

private def box35120_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram22_left.bind (run row35120Orientation.signs 8 0x72a6a796a2967690967092707620609797839073765375817130))).map Grid.toRows)
private def box35120_4_gram23_run0 : Option (Grid 11) := box35120_4_gram23_run0Rows.map Grid.ofRows
private theorem box35120_4_gram23_run0_eq : (box35120_4_gram22_left.bind (run row35120Orientation.signs 8 0x72a6a796a2967690967092707620609797839073765375817130)) = box35120_4_gram23_run0 := by decide +kernel

private def box35120_4_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram23_run0.bind (run row35120Orientation.signs 5 0x72a6a796a29676909670))).map Grid.toRows)
private def box35120_4_gram23_run8 : Option (Grid 11) := box35120_4_gram23_run8Rows.map Grid.ofRows
private theorem box35120_4_gram23_run8_eq : (box35120_4_gram23_run0.bind (run row35120Orientation.signs 5 0x72a6a796a29676909670)) = box35120_4_gram23_run8 := by decide +kernel

private theorem box35120_4_gram23_run : box35120_4_gram22_left.bind (run row35120Orientation.signs 13 0x72a6a796a2967690967092707620609797839073765375817130) = box35120_4_gram23_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x72a6a796a2967690967092707620609797839073765375817130 box35120_4_gram23_run0_eq (box35120_4_gram23_run8_eq)

def box35120_4_gram23 : Tree 11 := .close 13 0x72a6a796a2967690967092707620609797839073765375817130
private theorem box35120_4_gram23_checked : box35120_4_gram23.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box35120_4_gram23_run (by decide +kernel)

private def box35120_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram22_right.bind (run row35120Orientation.signs 8 0xa29692a4a2749283a791428182719480918021809670762060979783807376537581847182717130))).map Grid.toRows)
private def box35120_4_gram24_run0 : Option (Grid 11) := box35120_4_gram24_run0Rows.map Grid.ofRows
private theorem box35120_4_gram24_run0_eq : (box35120_4_gram22_right.bind (run row35120Orientation.signs 8 0xa29692a4a2749283a791428182719480918021809670762060979783807376537581847182717130)) = box35120_4_gram24_run0 := by decide +kernel

private def box35120_4_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram24_run0.bind (run row35120Orientation.signs 8 0xa29692a4a2749283a7914281827194809180218096707620))).map Grid.toRows)
private def box35120_4_gram24_run8 : Option (Grid 11) := box35120_4_gram24_run8Rows.map Grid.ofRows
private theorem box35120_4_gram24_run8_eq : (box35120_4_gram24_run0.bind (run row35120Orientation.signs 8 0xa29692a4a2749283a7914281827194809180218096707620)) = box35120_4_gram24_run8 := by decide +kernel

private def box35120_4_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram24_run8.bind (run row35120Orientation.signs 4 0xa29692a4a2749283))).map Grid.toRows)
private def box35120_4_gram24_run16 : Option (Grid 11) := box35120_4_gram24_run16Rows.map Grid.ofRows
private theorem box35120_4_gram24_run16_eq : (box35120_4_gram24_run8.bind (run row35120Orientation.signs 4 0xa29692a4a2749283)) = box35120_4_gram24_run16 := by decide +kernel

private theorem box35120_4_gram24_run : box35120_4_gram22_right.bind (run row35120Orientation.signs 20 0xa29692a4a2749283a791428182719480918021809670762060979783807376537581847182717130) = box35120_4_gram24_run16 :=
  run_from_eq row35120Orientation.signs 8 12 0xa29692a4a2749283a791428182719480918021809670762060979783807376537581847182717130 box35120_4_gram24_run0_eq (run_from_eq row35120Orientation.signs 8 4 0xa29692a4a2749283a7914281827194809180218096707620 box35120_4_gram24_run8_eq (box35120_4_gram24_run16_eq))

def box35120_4_gram24 : Tree 11 := .close 20 0xa29692a4a2749283a791428182719480918021809670762060979783807376537581847182717130
private theorem box35120_4_gram24_checked : box35120_4_gram24.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box35120_4_gram24_run (by decide +kernel)

def box35120_4_gram22 : Tree 11 := .split 4 0x6320607221803270 3 7 (123568151915474) box35120_4_gram23 box35120_4_gram24
private theorem box35120_4_gram22_checked : box35120_4_gram22.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box35120_4_gram22_run box35120_4_gram22_left_eq box35120_4_gram22_right_eq box35120_4_gram23_checked box35120_4_gram24_checked

def box35120_4_gram20 : Tree 11 := .split 3 0x978380733270 0 7 (119471492268051) box35120_4_gram21 box35120_4_gram22
private theorem box35120_4_gram20_checked : box35120_4_gram20.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box35120_4_gram20_run box35120_4_gram20_left_eq box35120_4_gram20_right_eq box35120_4_gram21_checked box35120_4_gram22_checked

private def box35120_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram19_right.bind (run row35120Orientation.signs 8 0x43a5a395a365a543a5929582437292818271425195216321523021306320329892a6967076203210a274928152814281827160212180a7915481847182719180218084707183807384717130))).map Grid.toRows)
private def box35120_4_gram25_run0 : Option (Grid 11) := box35120_4_gram25_run0Rows.map Grid.ofRows
private theorem box35120_4_gram25_run0_eq : (box35120_4_gram19_right.bind (run row35120Orientation.signs 8 0x43a5a395a365a543a5929582437292818271425195216321523021306320329892a6967076203210a274928152814281827160212180a7915481847182719180218084707183807384717130)) = box35120_4_gram25_run0 := by decide +kernel

private def box35120_4_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram25_run0.bind (run row35120Orientation.signs 8 0x43a5a395a365a543a5929582437292818271425195216321523021306320329892a6967076203210a274928152814281827160212180a79154818471))).map Grid.toRows)
private def box35120_4_gram25_run8 : Option (Grid 11) := box35120_4_gram25_run8Rows.map Grid.ofRows
private theorem box35120_4_gram25_run8_eq : (box35120_4_gram25_run0.bind (run row35120Orientation.signs 8 0x43a5a395a365a543a5929582437292818271425195216321523021306320329892a6967076203210a274928152814281827160212180a79154818471)) = box35120_4_gram25_run8 := by decide +kernel

private def box35120_4_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram25_run8.bind (run row35120Orientation.signs 8 0x43a5a395a365a543a5929582437292818271425195216321523021306320329892a6967076203210a2749281))).map Grid.toRows)
private def box35120_4_gram25_run16 : Option (Grid 11) := box35120_4_gram25_run16Rows.map Grid.ofRows
private theorem box35120_4_gram25_run16_eq : (box35120_4_gram25_run8.bind (run row35120Orientation.signs 8 0x43a5a395a365a543a5929582437292818271425195216321523021306320329892a6967076203210a2749281)) = box35120_4_gram25_run16 := by decide +kernel

private def box35120_4_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram25_run16.bind (run row35120Orientation.signs 8 0x43a5a395a365a543a592958243729281827142519521632152302130))).map Grid.toRows)
private def box35120_4_gram25_run24 : Option (Grid 11) := box35120_4_gram25_run24Rows.map Grid.ofRows
private theorem box35120_4_gram25_run24_eq : (box35120_4_gram25_run16.bind (run row35120Orientation.signs 8 0x43a5a395a365a543a592958243729281827142519521632152302130)) = box35120_4_gram25_run24 := by decide +kernel

private def box35120_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram25_run24.bind (run row35120Orientation.signs 6 0x43a5a395a365a543a5929582))).map Grid.toRows)
private def box35120_4_gram25_run32 : Option (Grid 11) := box35120_4_gram25_run32Rows.map Grid.ofRows
private theorem box35120_4_gram25_run32_eq : (box35120_4_gram25_run24.bind (run row35120Orientation.signs 6 0x43a5a395a365a543a5929582)) = box35120_4_gram25_run32 := by decide +kernel

private theorem box35120_4_gram25_run : box35120_4_gram19_right.bind (run row35120Orientation.signs 38 0x43a5a395a365a543a5929582437292818271425195216321523021306320329892a6967076203210a274928152814281827160212180a7915481847182719180218084707183807384717130) = box35120_4_gram25_run32 :=
  run_from_eq row35120Orientation.signs 8 30 0x43a5a395a365a543a5929582437292818271425195216321523021306320329892a6967076203210a274928152814281827160212180a7915481847182719180218084707183807384717130 box35120_4_gram25_run0_eq (run_from_eq row35120Orientation.signs 8 22 0x43a5a395a365a543a5929582437292818271425195216321523021306320329892a6967076203210a274928152814281827160212180a79154818471 box35120_4_gram25_run8_eq (run_from_eq row35120Orientation.signs 8 14 0x43a5a395a365a543a5929582437292818271425195216321523021306320329892a6967076203210a2749281 box35120_4_gram25_run16_eq (run_from_eq row35120Orientation.signs 8 6 0x43a5a395a365a543a592958243729281827142519521632152302130 box35120_4_gram25_run24_eq (box35120_4_gram25_run32_eq))))

def box35120_4_gram25 : Tree 11 := .close 38 0x43a5a395a365a543a5929582437292818271425195216321523021306320329892a6967076203210a274928152814281827160212180a7915481847182719180218084707183807384717130
private theorem box35120_4_gram25_checked : box35120_4_gram25.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box35120_4_gram25_run (by decide +kernel)

def box35120_4_gram19 : Tree 11 := .split 2 0x92838270 3 7 (147834454363759) box35120_4_gram20 box35120_4_gram25
private theorem box35120_4_gram19_checked : box35120_4_gram19.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box35120_4_gram19_run box35120_4_gram19_left_eq box35120_4_gram19_right_eq box35120_4_gram20_checked box35120_4_gram25_checked

private def box35120_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram18_right.bind (run row35120Orientation.signs 2 0x92838253))).map Grid.toRows)
private def box35120_4_gram26_run0 : Option (Grid 11) := box35120_4_gram26_run0Rows.map Grid.ofRows
private theorem box35120_4_gram26_run0_eq : (box35120_4_gram18_right.bind (run row35120Orientation.signs 2 0x92838253)) = box35120_4_gram26_run0 := by decide +kernel

private theorem box35120_4_gram26_run : box35120_4_gram18_right.bind (run row35120Orientation.signs 2 0x92838253) = box35120_4_gram26_run0 :=
  box35120_4_gram26_run0_eq

private def box35120_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram26_run0 0 0 3 7 (147834454363759) false).map Grid.toRows)
private def box35120_4_gram26_left : Option (Grid 11) := box35120_4_gram26_leftRows.map Grid.ofRows
private theorem box35120_4_gram26_left_eq : splitChild? row35120Orientation.signs box35120_4_gram26_run0 0 0 3 7 (147834454363759) false = box35120_4_gram26_left := by decide +kernel

private def box35120_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram26_run0 0 0 3 7 (147834454363759) true).map Grid.toRows)
private def box35120_4_gram26_right : Option (Grid 11) := box35120_4_gram26_rightRows.map Grid.ofRows
private theorem box35120_4_gram26_right_eq : splitChild? row35120Orientation.signs box35120_4_gram26_run0 0 0 3 7 (147834454363759) true = box35120_4_gram26_right := by decide +kernel

private theorem box35120_4_gram27_run : box35120_4_gram26_left.bind (run row35120Orientation.signs 0 0x0) = box35120_4_gram26_left :=
  run_from_zero row35120Orientation.signs 0 box35120_4_gram26_left

private def box35120_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram26_left 0 0 0 7 (170735203596235) false).map Grid.toRows)
private def box35120_4_gram27_left : Option (Grid 11) := box35120_4_gram27_leftRows.map Grid.ofRows
private theorem box35120_4_gram27_left_eq : splitChild? row35120Orientation.signs box35120_4_gram26_left 0 0 0 7 (170735203596235) false = box35120_4_gram27_left := by decide +kernel

private def box35120_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram26_left 0 0 0 7 (170735203596235) true).map Grid.toRows)
private def box35120_4_gram27_right : Option (Grid 11) := box35120_4_gram27_rightRows.map Grid.ofRows
private theorem box35120_4_gram27_right_eq : splitChild? row35120Orientation.signs box35120_4_gram26_left 0 0 0 7 (170735203596235) true = box35120_4_gram27_right := by decide +kernel

private def box35120_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram27_left.bind (run row35120Orientation.signs 8 0x765363206072765363206072758132707130))).map Grid.toRows)
private def box35120_4_gram28_run0 : Option (Grid 11) := box35120_4_gram28_run0Rows.map Grid.ofRows
private theorem box35120_4_gram28_run0_eq : (box35120_4_gram27_left.bind (run row35120Orientation.signs 8 0x765363206072765363206072758132707130)) = box35120_4_gram28_run0 := by decide +kernel

private def box35120_4_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram28_run0.bind (run row35120Orientation.signs 1 0x7653))).map Grid.toRows)
private def box35120_4_gram28_run8 : Option (Grid 11) := box35120_4_gram28_run8Rows.map Grid.ofRows
private theorem box35120_4_gram28_run8_eq : (box35120_4_gram28_run0.bind (run row35120Orientation.signs 1 0x7653)) = box35120_4_gram28_run8 := by decide +kernel

private theorem box35120_4_gram28_run : box35120_4_gram27_left.bind (run row35120Orientation.signs 9 0x765363206072765363206072758132707130) = box35120_4_gram28_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x765363206072765363206072758132707130 box35120_4_gram28_run0_eq (box35120_4_gram28_run8_eq)

private def box35120_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram28_run8 0 0 3 7 (123568151915474) false).map Grid.toRows)
private def box35120_4_gram28_left : Option (Grid 11) := box35120_4_gram28_leftRows.map Grid.ofRows
private theorem box35120_4_gram28_left_eq : splitChild? row35120Orientation.signs box35120_4_gram28_run8 0 0 3 7 (123568151915474) false = box35120_4_gram28_left := by decide +kernel

private def box35120_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram28_run8 0 0 3 7 (123568151915474) true).map Grid.toRows)
private def box35120_4_gram28_right : Option (Grid 11) := box35120_4_gram28_rightRows.map Grid.ofRows
private theorem box35120_4_gram28_right_eq : splitChild? row35120Orientation.signs box35120_4_gram28_run8 0 0 3 7 (123568151915474) true = box35120_4_gram28_right := by decide +kernel

private def box35120_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram28_left.bind (run row35120Orientation.signs 8 0x907660727690762060979783908380737653607275817130))).map Grid.toRows)
private def box35120_4_gram29_run0 : Option (Grid 11) := box35120_4_gram29_run0Rows.map Grid.ofRows
private theorem box35120_4_gram29_run0_eq : (box35120_4_gram28_left.bind (run row35120Orientation.signs 8 0x907660727690762060979783908380737653607275817130)) = box35120_4_gram29_run0 := by decide +kernel

private def box35120_4_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram29_run0.bind (run row35120Orientation.signs 4 0x9076607276907620))).map Grid.toRows)
private def box35120_4_gram29_run8 : Option (Grid 11) := box35120_4_gram29_run8Rows.map Grid.ofRows
private theorem box35120_4_gram29_run8_eq : (box35120_4_gram29_run0.bind (run row35120Orientation.signs 4 0x9076607276907620)) = box35120_4_gram29_run8 := by decide +kernel

private theorem box35120_4_gram29_run : box35120_4_gram28_left.bind (run row35120Orientation.signs 12 0x907660727690762060979783908380737653607275817130) = box35120_4_gram29_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x907660727690762060979783908380737653607275817130 box35120_4_gram29_run0_eq (box35120_4_gram29_run8_eq)

def box35120_4_gram29 : Tree 11 := .close 12 0x907660727690762060979783908380737653607275817130
private theorem box35120_4_gram29_checked : box35120_4_gram29.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box35120_4_gram29_run (by decide +kernel)

private def box35120_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram28_right.bind (run row35120Orientation.signs 8 0x92a6a276769096707620609792837653827160212180637097838073765382717130))).map Grid.toRows)
private def box35120_4_gram30_run0 : Option (Grid 11) := box35120_4_gram30_run0Rows.map Grid.ofRows
private theorem box35120_4_gram30_run0_eq : (box35120_4_gram28_right.bind (run row35120Orientation.signs 8 0x92a6a276769096707620609792837653827160212180637097838073765382717130)) = box35120_4_gram30_run0 := by decide +kernel

private def box35120_4_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram30_run0.bind (run row35120Orientation.signs 8 0x92a6a2767690967076206097928376538271))).map Grid.toRows)
private def box35120_4_gram30_run8 : Option (Grid 11) := box35120_4_gram30_run8Rows.map Grid.ofRows
private theorem box35120_4_gram30_run8_eq : (box35120_4_gram30_run0.bind (run row35120Orientation.signs 8 0x92a6a2767690967076206097928376538271)) = box35120_4_gram30_run8 := by decide +kernel

private def box35120_4_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram30_run8.bind (run row35120Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box35120_4_gram30_run16 : Option (Grid 11) := box35120_4_gram30_run16Rows.map Grid.ofRows
private theorem box35120_4_gram30_run16_eq : (box35120_4_gram30_run8.bind (run row35120Orientation.signs 1 0x92a6)) = box35120_4_gram30_run16 := by decide +kernel

private theorem box35120_4_gram30_run : box35120_4_gram28_right.bind (run row35120Orientation.signs 17 0x92a6a276769096707620609792837653827160212180637097838073765382717130) = box35120_4_gram30_run16 :=
  run_from_eq row35120Orientation.signs 8 9 0x92a6a276769096707620609792837653827160212180637097838073765382717130 box35120_4_gram30_run0_eq (run_from_eq row35120Orientation.signs 8 1 0x92a6a2767690967076206097928376538271 box35120_4_gram30_run8_eq (box35120_4_gram30_run16_eq))

def box35120_4_gram30 : Tree 11 := .close 17 0x92a6a276769096707620609792837653827160212180637097838073765382717130
private theorem box35120_4_gram30_checked : box35120_4_gram30.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box35120_4_gram30_run (by decide +kernel)

def box35120_4_gram28 : Tree 11 := .split 9 0x765363206072765363206072758132707130 3 7 (123568151915474) box35120_4_gram29 box35120_4_gram30
private theorem box35120_4_gram28_checked : box35120_4_gram28.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box35120_4_gram28_run box35120_4_gram28_left_eq box35120_4_gram28_right_eq box35120_4_gram29_checked box35120_4_gram30_checked

private def box35120_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram27_right.bind (run row35120Orientation.signs 5 0x76536320607275813270))).map Grid.toRows)
private def box35120_4_gram31_run0 : Option (Grid 11) := box35120_4_gram31_run0Rows.map Grid.ofRows
private theorem box35120_4_gram31_run0_eq : (box35120_4_gram27_right.bind (run row35120Orientation.signs 5 0x76536320607275813270)) = box35120_4_gram31_run0 := by decide +kernel

private theorem box35120_4_gram31_run : box35120_4_gram27_right.bind (run row35120Orientation.signs 5 0x76536320607275813270) = box35120_4_gram31_run0 :=
  box35120_4_gram31_run0_eq

private def box35120_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram31_run0 0 0 3 7 (123568151915474) false).map Grid.toRows)
private def box35120_4_gram31_left : Option (Grid 11) := box35120_4_gram31_leftRows.map Grid.ofRows
private theorem box35120_4_gram31_left_eq : splitChild? row35120Orientation.signs box35120_4_gram31_run0 0 0 3 7 (123568151915474) false = box35120_4_gram31_left := by decide +kernel

private def box35120_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram31_run0 0 0 3 7 (123568151915474) true).map Grid.toRows)
private def box35120_4_gram31_right : Option (Grid 11) := box35120_4_gram31_rightRows.map Grid.ofRows
private theorem box35120_4_gram31_right_eq : splitChild? row35120Orientation.signs box35120_4_gram31_run0 0 0 3 7 (123568151915474) true = box35120_4_gram31_right := by decide +kernel

private def box35120_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram31_left.bind (run row35120Orientation.signs 8 0x7653632060727653632060727653632097839083807360723270))).map Grid.toRows)
private def box35120_4_gram32_run0 : Option (Grid 11) := box35120_4_gram32_run0Rows.map Grid.ofRows
private theorem box35120_4_gram32_run0_eq : (box35120_4_gram31_left.bind (run row35120Orientation.signs 8 0x7653632060727653632060727653632097839083807360723270)) = box35120_4_gram32_run0 := by decide +kernel

private def box35120_4_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram32_run0.bind (run row35120Orientation.signs 5 0x76536320607276536320))).map Grid.toRows)
private def box35120_4_gram32_run8 : Option (Grid 11) := box35120_4_gram32_run8Rows.map Grid.ofRows
private theorem box35120_4_gram32_run8_eq : (box35120_4_gram32_run0.bind (run row35120Orientation.signs 5 0x76536320607276536320)) = box35120_4_gram32_run8 := by decide +kernel

private theorem box35120_4_gram32_run : box35120_4_gram31_left.bind (run row35120Orientation.signs 13 0x7653632060727653632060727653632097839083807360723270) = box35120_4_gram32_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x7653632060727653632060727653632097839083807360723270 box35120_4_gram32_run0_eq (box35120_4_gram32_run8_eq)

private def box35120_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram32_run8 0 0 0 7 (183551131428281) false).map Grid.toRows)
private def box35120_4_gram32_left : Option (Grid 11) := box35120_4_gram32_leftRows.map Grid.ofRows
private theorem box35120_4_gram32_left_eq : splitChild? row35120Orientation.signs box35120_4_gram32_run8 0 0 0 7 (183551131428281) false = box35120_4_gram32_left := by decide +kernel

private def box35120_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram32_run8 0 0 0 7 (183551131428281) true).map Grid.toRows)
private def box35120_4_gram32_right : Option (Grid 11) := box35120_4_gram32_rightRows.map Grid.ofRows
private theorem box35120_4_gram32_right_eq : splitChild? row35120Orientation.signs box35120_4_gram32_run8 0 0 0 7 (183551131428281) true = box35120_4_gram32_right := by decide +kernel

private def box35120_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram32_left.bind (run row35120Orientation.signs 8 0x769363727690967060977653637090838073765360727581637032707130))).map Grid.toRows)
private def box35120_4_gram33_run0 : Option (Grid 11) := box35120_4_gram33_run0Rows.map Grid.ofRows
private theorem box35120_4_gram33_run0_eq : (box35120_4_gram32_left.bind (run row35120Orientation.signs 8 0x769363727690967060977653637090838073765360727581637032707130)) = box35120_4_gram33_run0 := by decide +kernel

private def box35120_4_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram33_run0.bind (run row35120Orientation.signs 7 0x7693637276909670609776536370))).map Grid.toRows)
private def box35120_4_gram33_run8 : Option (Grid 11) := box35120_4_gram33_run8Rows.map Grid.ofRows
private theorem box35120_4_gram33_run8_eq : (box35120_4_gram33_run0.bind (run row35120Orientation.signs 7 0x7693637276909670609776536370)) = box35120_4_gram33_run8 := by decide +kernel

private theorem box35120_4_gram33_run : box35120_4_gram32_left.bind (run row35120Orientation.signs 15 0x769363727690967060977653637090838073765360727581637032707130) = box35120_4_gram33_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x769363727690967060977653637090838073765360727581637032707130 box35120_4_gram33_run0_eq (box35120_4_gram33_run8_eq)

def box35120_4_gram33 : Tree 11 := .close 15 0x769363727690967060977653637090838073765360727581637032707130
private theorem box35120_4_gram33_checked : box35120_4_gram33.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box35120_4_gram33_run (by decide +kernel)

private def box35120_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram32_right.bind (run row35120Orientation.signs 8 0x92a6a253a5969640408764859283528395738653758154818471827194707130))).map Grid.toRows)
private def box35120_4_gram34_run0 : Option (Grid 11) := box35120_4_gram34_run0Rows.map Grid.ofRows
private theorem box35120_4_gram34_run0_eq : (box35120_4_gram32_right.bind (run row35120Orientation.signs 8 0x92a6a253a5969640408764859283528395738653758154818471827194707130)) = box35120_4_gram34_run0 := by decide +kernel

private def box35120_4_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram34_run0.bind (run row35120Orientation.signs 8 0x92a6a253a59696404087648592835283))).map Grid.toRows)
private def box35120_4_gram34_run8 : Option (Grid 11) := box35120_4_gram34_run8Rows.map Grid.ofRows
private theorem box35120_4_gram34_run8_eq : (box35120_4_gram34_run0.bind (run row35120Orientation.signs 8 0x92a6a253a59696404087648592835283)) = box35120_4_gram34_run8 := by decide +kernel

private theorem box35120_4_gram34_run : box35120_4_gram32_right.bind (run row35120Orientation.signs 16 0x92a6a253a5969640408764859283528395738653758154818471827194707130) = box35120_4_gram34_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x92a6a253a5969640408764859283528395738653758154818471827194707130 box35120_4_gram34_run0_eq (box35120_4_gram34_run8_eq)

def box35120_4_gram34 : Tree 11 := .close 16 0x92a6a253a5969640408764859283528395738653758154818471827194707130
private theorem box35120_4_gram34_checked : box35120_4_gram34.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box35120_4_gram34_run (by decide +kernel)

def box35120_4_gram32 : Tree 11 := .split 13 0x7653632060727653632060727653632097839083807360723270 0 7 (183551131428281) box35120_4_gram33 box35120_4_gram34
private theorem box35120_4_gram32_checked : box35120_4_gram32.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box35120_4_gram32_run box35120_4_gram32_left_eq box35120_4_gram32_right_eq box35120_4_gram33_checked box35120_4_gram34_checked

private def box35120_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram31_right.bind (run row35120Orientation.signs 8 0x52812180967097839083807376536072758182717130))).map Grid.toRows)
private def box35120_4_gram35_run0 : Option (Grid 11) := box35120_4_gram35_run0Rows.map Grid.ofRows
private theorem box35120_4_gram35_run0_eq : (box35120_4_gram31_right.bind (run row35120Orientation.signs 8 0x52812180967097839083807376536072758182717130)) = box35120_4_gram35_run0 := by decide +kernel

private def box35120_4_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram35_run0.bind (run row35120Orientation.signs 3 0x528121809670))).map Grid.toRows)
private def box35120_4_gram35_run8 : Option (Grid 11) := box35120_4_gram35_run8Rows.map Grid.ofRows
private theorem box35120_4_gram35_run8_eq : (box35120_4_gram35_run0.bind (run row35120Orientation.signs 3 0x528121809670)) = box35120_4_gram35_run8 := by decide +kernel

private theorem box35120_4_gram35_run : box35120_4_gram31_right.bind (run row35120Orientation.signs 11 0x52812180967097839083807376536072758182717130) = box35120_4_gram35_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x52812180967097839083807376536072758182717130 box35120_4_gram35_run0_eq (box35120_4_gram35_run8_eq)

private def box35120_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram35_run8 0 0 0 7 (183551131428281) false).map Grid.toRows)
private def box35120_4_gram35_left : Option (Grid 11) := box35120_4_gram35_leftRows.map Grid.ofRows
private theorem box35120_4_gram35_left_eq : splitChild? row35120Orientation.signs box35120_4_gram35_run8 0 0 0 7 (183551131428281) false = box35120_4_gram35_left := by decide +kernel

private def box35120_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram35_run8 0 0 0 7 (183551131428281) true).map Grid.toRows)
private def box35120_4_gram35_right : Option (Grid 11) := box35120_4_gram35_rightRows.map Grid.ofRows
private theorem box35120_4_gram35_right_eq : splitChild? row35120Orientation.signs box35120_4_gram35_run8 0 0 0 7 (183551131428281) true = box35120_4_gram35_right := by decide +kernel

private def box35120_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram35_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281827191802180967090839173807384717130))).map Grid.toRows)
private def box35120_4_gram36_run0 : Option (Grid 11) := box35120_4_gram36_run0Rows.map Grid.ofRows
private theorem box35120_4_gram36_run0_eq : (box35120_4_gram35_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281827191802180967090839173807384717130)) = box35120_4_gram36_run0 := by decide +kernel

private def box35120_4_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram36_run0.bind (run row35120Orientation.signs 6 0x92a6a2749283a79142818271))).map Grid.toRows)
private def box35120_4_gram36_run8 : Option (Grid 11) := box35120_4_gram36_run8Rows.map Grid.ofRows
private theorem box35120_4_gram36_run8_eq : (box35120_4_gram36_run0.bind (run row35120Orientation.signs 6 0x92a6a2749283a79142818271)) = box35120_4_gram36_run8 := by decide +kernel

private theorem box35120_4_gram36_run : box35120_4_gram35_left.bind (run row35120Orientation.signs 14 0x92a6a2749283a7914281827191802180967090839173807384717130) = box35120_4_gram36_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x92a6a2749283a7914281827191802180967090839173807384717130 box35120_4_gram36_run0_eq (box35120_4_gram36_run8_eq)

def box35120_4_gram36 : Tree 11 := .close 14 0x92a6a2749283a7914281827191802180967090839173807384717130
private theorem box35120_4_gram36_checked : box35120_4_gram36.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box35120_4_gram36_run (by decide +kernel)

private def box35120_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram35_right.bind (run row35120Orientation.signs 8 0x92a69283a253a543548184714371827132707130))).map Grid.toRows)
private def box35120_4_gram37_run0 : Option (Grid 11) := box35120_4_gram37_run0Rows.map Grid.ofRows
private theorem box35120_4_gram37_run0_eq : (box35120_4_gram35_right.bind (run row35120Orientation.signs 8 0x92a69283a253a543548184714371827132707130)) = box35120_4_gram37_run0 := by decide +kernel

private def box35120_4_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram37_run0.bind (run row35120Orientation.signs 2 0x92a69283))).map Grid.toRows)
private def box35120_4_gram37_run8 : Option (Grid 11) := box35120_4_gram37_run8Rows.map Grid.ofRows
private theorem box35120_4_gram37_run8_eq : (box35120_4_gram37_run0.bind (run row35120Orientation.signs 2 0x92a69283)) = box35120_4_gram37_run8 := by decide +kernel

private theorem box35120_4_gram37_run : box35120_4_gram35_right.bind (run row35120Orientation.signs 10 0x92a69283a253a543548184714371827132707130) = box35120_4_gram37_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x92a69283a253a543548184714371827132707130 box35120_4_gram37_run0_eq (box35120_4_gram37_run8_eq)

def box35120_4_gram37 : Tree 11 := .close 10 0x92a69283a253a543548184714371827132707130
private theorem box35120_4_gram37_checked : box35120_4_gram37.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box35120_4_gram37_run (by decide +kernel)

def box35120_4_gram35 : Tree 11 := .split 11 0x52812180967097839083807376536072758182717130 0 7 (183551131428281) box35120_4_gram36 box35120_4_gram37
private theorem box35120_4_gram35_checked : box35120_4_gram35.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box35120_4_gram35_run box35120_4_gram35_left_eq box35120_4_gram35_right_eq box35120_4_gram36_checked box35120_4_gram37_checked

def box35120_4_gram31 : Tree 11 := .split 5 0x76536320607275813270 3 7 (123568151915474) box35120_4_gram32 box35120_4_gram35
private theorem box35120_4_gram31_checked : box35120_4_gram31.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box35120_4_gram31_run box35120_4_gram31_left_eq box35120_4_gram31_right_eq box35120_4_gram32_checked box35120_4_gram35_checked

def box35120_4_gram27 : Tree 11 := .split 0 0x0 0 7 (170735203596235) box35120_4_gram28 box35120_4_gram31
private theorem box35120_4_gram27_checked : box35120_4_gram27.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box35120_4_gram27_run box35120_4_gram27_left_eq box35120_4_gram27_right_eq box35120_4_gram28_checked box35120_4_gram31_checked

private def box35120_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram26_right.bind (run row35120Orientation.signs 6 0x213032102130328780737581))).map Grid.toRows)
private def box35120_4_gram38_run0 : Option (Grid 11) := box35120_4_gram38_run0Rows.map Grid.ofRows
private theorem box35120_4_gram38_run0_eq : (box35120_4_gram26_right.bind (run row35120Orientation.signs 6 0x213032102130328780737581)) = box35120_4_gram38_run0 := by decide +kernel

private theorem box35120_4_gram38_run : box35120_4_gram26_right.bind (run row35120Orientation.signs 6 0x213032102130328780737581) = box35120_4_gram38_run0 :=
  box35120_4_gram38_run0_eq

private def box35120_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram38_run0 0 0 0 7 (170735203596235) false).map Grid.toRows)
private def box35120_4_gram38_left : Option (Grid 11) := box35120_4_gram38_leftRows.map Grid.ofRows
private theorem box35120_4_gram38_left_eq : splitChild? row35120Orientation.signs box35120_4_gram38_run0 0 0 0 7 (170735203596235) false = box35120_4_gram38_left := by decide +kernel

private def box35120_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_4_gram38_run0 0 0 0 7 (170735203596235) true).map Grid.toRows)
private def box35120_4_gram38_right : Option (Grid 11) := box35120_4_gram38_rightRows.map Grid.ofRows
private theorem box35120_4_gram38_right_eq : splitChild? row35120Orientation.signs box35120_4_gram38_run0 0 0 0 7 (170735203596235) true = box35120_4_gram38_right := by decide +kernel

private def box35120_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram38_left.bind (run row35120Orientation.signs 8 0x92a6a27696709270976076206097607276217620612060727681862160216120607276512180807382717130))).map Grid.toRows)
private def box35120_4_gram39_run0 : Option (Grid 11) := box35120_4_gram39_run0Rows.map Grid.ofRows
private theorem box35120_4_gram39_run0_eq : (box35120_4_gram38_left.bind (run row35120Orientation.signs 8 0x92a6a27696709270976076206097607276217620612060727681862160216120607276512180807382717130)) = box35120_4_gram39_run0 := by decide +kernel

private def box35120_4_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram39_run0.bind (run row35120Orientation.signs 8 0x92a6a276967092709760762060976072762176206120607276818621))).map Grid.toRows)
private def box35120_4_gram39_run8 : Option (Grid 11) := box35120_4_gram39_run8Rows.map Grid.ofRows
private theorem box35120_4_gram39_run8_eq : (box35120_4_gram39_run0.bind (run row35120Orientation.signs 8 0x92a6a276967092709760762060976072762176206120607276818621)) = box35120_4_gram39_run8 := by decide +kernel

private def box35120_4_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram39_run8.bind (run row35120Orientation.signs 6 0x92a6a2769670927097607620))).map Grid.toRows)
private def box35120_4_gram39_run16 : Option (Grid 11) := box35120_4_gram39_run16Rows.map Grid.ofRows
private theorem box35120_4_gram39_run16_eq : (box35120_4_gram39_run8.bind (run row35120Orientation.signs 6 0x92a6a2769670927097607620)) = box35120_4_gram39_run16 := by decide +kernel

private theorem box35120_4_gram39_run : box35120_4_gram38_left.bind (run row35120Orientation.signs 22 0x92a6a27696709270976076206097607276217620612060727681862160216120607276512180807382717130) = box35120_4_gram39_run16 :=
  run_from_eq row35120Orientation.signs 8 14 0x92a6a27696709270976076206097607276217620612060727681862160216120607276512180807382717130 box35120_4_gram39_run0_eq (run_from_eq row35120Orientation.signs 8 6 0x92a6a276967092709760762060976072762176206120607276818621 box35120_4_gram39_run8_eq (box35120_4_gram39_run16_eq))

def box35120_4_gram39 : Tree 11 := .close 22 0x92a6a27696709270976076206097607276217620612060727681862160216120607276512180807382717130
private theorem box35120_4_gram39_checked : box35120_4_gram39.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box35120_4_gram39_run (by decide +kernel)

private def box35120_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram38_right.bind (run row35120Orientation.signs 8 0x8230329892a6a253a54196707682a18260727651862160216120a893908380726072a35252818271765121306120a54360727581548184714371765132707130))).map Grid.toRows)
private def box35120_4_gram40_run0 : Option (Grid 11) := box35120_4_gram40_run0Rows.map Grid.ofRows
private theorem box35120_4_gram40_run0_eq : (box35120_4_gram38_right.bind (run row35120Orientation.signs 8 0x8230329892a6a253a54196707682a18260727651862160216120a893908380726072a35252818271765121306120a54360727581548184714371765132707130)) = box35120_4_gram40_run0 := by decide +kernel

private def box35120_4_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram40_run0.bind (run row35120Orientation.signs 8 0x8230329892a6a253a54196707682a18260727651862160216120a893908380726072a35252818271765121306120a543))).map Grid.toRows)
private def box35120_4_gram40_run8 : Option (Grid 11) := box35120_4_gram40_run8Rows.map Grid.ofRows
private theorem box35120_4_gram40_run8_eq : (box35120_4_gram40_run0.bind (run row35120Orientation.signs 8 0x8230329892a6a253a54196707682a18260727651862160216120a893908380726072a35252818271765121306120a543)) = box35120_4_gram40_run8 := by decide +kernel

private def box35120_4_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram40_run8.bind (run row35120Orientation.signs 8 0x8230329892a6a253a54196707682a18260727651862160216120a89390838072))).map Grid.toRows)
private def box35120_4_gram40_run16 : Option (Grid 11) := box35120_4_gram40_run16Rows.map Grid.ofRows
private theorem box35120_4_gram40_run16_eq : (box35120_4_gram40_run8.bind (run row35120Orientation.signs 8 0x8230329892a6a253a54196707682a18260727651862160216120a89390838072)) = box35120_4_gram40_run16 := by decide +kernel

private def box35120_4_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_4_gram40_run16.bind (run row35120Orientation.signs 8 0x8230329892a6a253a54196707682a182))).map Grid.toRows)
private def box35120_4_gram40_run24 : Option (Grid 11) := box35120_4_gram40_run24Rows.map Grid.ofRows
private theorem box35120_4_gram40_run24_eq : (box35120_4_gram40_run16.bind (run row35120Orientation.signs 8 0x8230329892a6a253a54196707682a182)) = box35120_4_gram40_run24 := by decide +kernel

private theorem box35120_4_gram40_run : box35120_4_gram38_right.bind (run row35120Orientation.signs 32 0x8230329892a6a253a54196707682a18260727651862160216120a893908380726072a35252818271765121306120a54360727581548184714371765132707130) = box35120_4_gram40_run24 :=
  run_from_eq row35120Orientation.signs 8 24 0x8230329892a6a253a54196707682a18260727651862160216120a893908380726072a35252818271765121306120a54360727581548184714371765132707130 box35120_4_gram40_run0_eq (run_from_eq row35120Orientation.signs 8 16 0x8230329892a6a253a54196707682a18260727651862160216120a893908380726072a35252818271765121306120a543 box35120_4_gram40_run8_eq (run_from_eq row35120Orientation.signs 8 8 0x8230329892a6a253a54196707682a18260727651862160216120a89390838072 box35120_4_gram40_run16_eq (box35120_4_gram40_run24_eq)))

def box35120_4_gram40 : Tree 11 := .close 32 0x8230329892a6a253a54196707682a18260727651862160216120a893908380726072a35252818271765121306120a54360727581548184714371765132707130
private theorem box35120_4_gram40_checked : box35120_4_gram40.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box35120_4_gram40_run (by decide +kernel)

def box35120_4_gram38 : Tree 11 := .split 6 0x213032102130328780737581 0 7 (170735203596235) box35120_4_gram39 box35120_4_gram40
private theorem box35120_4_gram38_checked : box35120_4_gram38.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box35120_4_gram38_run box35120_4_gram38_left_eq box35120_4_gram38_right_eq box35120_4_gram39_checked box35120_4_gram40_checked

def box35120_4_gram26 : Tree 11 := .split 2 0x92838253 3 7 (147834454363759) box35120_4_gram27 box35120_4_gram38
private theorem box35120_4_gram26_checked : box35120_4_gram26.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box35120_4_gram26_run box35120_4_gram26_left_eq box35120_4_gram26_right_eq box35120_4_gram27_checked box35120_4_gram38_checked

def box35120_4_gram18 : Tree 11 := .split 0 0x0 0 7 (145103347932143) box35120_4_gram19 box35120_4_gram26
private theorem box35120_4_gram18_checked : box35120_4_gram18.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box35120_4_gram18_run box35120_4_gram18_left_eq box35120_4_gram18_right_eq box35120_4_gram19_checked box35120_4_gram26_checked

def box35120_4_gram8 : Tree 11 := .split 1 0x6072 3 7 (99301849467190) box35120_4_gram9 box35120_4_gram18
private theorem box35120_4_gram8_checked : box35120_4_gram8.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box35120_4_gram8_run box35120_4_gram8_left_eq box35120_4_gram8_right_eq box35120_4_gram9_checked box35120_4_gram18_checked

def box35120_4_gram0 : Tree 11 := .split 12 0x321021303210738563856185958391838031503121303210 0 7 (93839636603959) box35120_4_gram1 box35120_4_gram8
private theorem box35120_4_gram0_checked : box35120_4_gram0.checkToFrom row35120Orientation.signs (fun _ => false) box35120_4_start = true :=
  Tree.checkToFrom_split_eq box35120_4_gram0_run box35120_4_gram0_left_eq box35120_4_gram0_right_eq box35120_4_gram1_checked box35120_4_gram8_checked

def box35120_4 : CoherenceTree 11 := .box box35120_4_gram0

theorem box35120_4_checked : box35120_4.withAngles row35120Pattern row35120Orientation.signs row35120Cuts
    (fun _ _ => false) (195937194194333, 196367059260328) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35120Pattern) (s := row35120Orientation.signs) (cuts := row35120Cuts)
    (finish := (fun _ _ => false)) (b := (195937194194333, 196367059260328)) (t := box35120_4_gram0)
    box35120_4_start_eq box35120_4_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
