module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27477_2_start : Option (Grid 12) := box27477_2_startRows.map Grid.ofRows
private theorem box27477_2_start_eq : (some (angleStart row27477Pattern row27477Cuts (204526754952379, 204896190859312))) = box27477_2_start := by decide +kernel

private theorem box27477_2_gram0_run : box27477_2_start.bind (run row27477Orientation.signs 0 0x0) = box27477_2_start :=
  run_from_zero row27477Orientation.signs 0 box27477_2_start

private def box27477_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_start 0 0 1 7 (-112690954108126) false).map Grid.toRows)
private def box27477_2_gram0_left : Option (Grid 12) := box27477_2_gram0_leftRows.map Grid.ofRows
private theorem box27477_2_gram0_left_eq : splitChild? row27477Orientation.signs box27477_2_start 0 0 1 7 (-112690954108126) false = box27477_2_gram0_left := by decide +kernel

private def box27477_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_start 0 0 1 7 (-112690954108126) true).map Grid.toRows)
private def box27477_2_gram0_right : Option (Grid 12) := box27477_2_gram0_rightRows.map Grid.ofRows
private theorem box27477_2_gram0_right_eq : splitChild? row27477Orientation.signs box27477_2_start 0 0 1 7 (-112690954108126) true = box27477_2_gram0_right := by decide +kernel

private def box27477_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram0_left.bind (run row27477Orientation.signs 2 0x70417621))).map Grid.toRows)
private def box27477_2_gram1_run0 : Option (Grid 12) := box27477_2_gram1_run0Rows.map Grid.ofRows
private theorem box27477_2_gram1_run0_eq : (box27477_2_gram0_left.bind (run row27477Orientation.signs 2 0x70417621)) = box27477_2_gram1_run0 := by decide +kernel

private theorem box27477_2_gram1_run : box27477_2_gram0_left.bind (run row27477Orientation.signs 2 0x70417621) = box27477_2_gram1_run0 :=
  box27477_2_gram1_run0_eq

private def box27477_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram1_run0 0 0 0 7 (80279733086211) false).map Grid.toRows)
private def box27477_2_gram1_left : Option (Grid 12) := box27477_2_gram1_leftRows.map Grid.ofRows
private theorem box27477_2_gram1_left_eq : splitChild? row27477Orientation.signs box27477_2_gram1_run0 0 0 0 7 (80279733086211) false = box27477_2_gram1_left := by decide +kernel

private def box27477_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram1_run0 0 0 0 7 (80279733086211) true).map Grid.toRows)
private def box27477_2_gram1_right : Option (Grid 12) := box27477_2_gram1_rightRows.map Grid.ofRows
private theorem box27477_2_gram1_right_eq : splitChild? row27477Orientation.signs box27477_2_gram1_run0 0 0 0 7 (80279733086211) true = box27477_2_gram1_right := by decide +kernel

private def box27477_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram1_left.bind (run row27477Orientation.signs 6 0x602121303210213032707130))).map Grid.toRows)
private def box27477_2_gram2_run0 : Option (Grid 12) := box27477_2_gram2_run0Rows.map Grid.ofRows
private theorem box27477_2_gram2_run0_eq : (box27477_2_gram1_left.bind (run row27477Orientation.signs 6 0x602121303210213032707130)) = box27477_2_gram2_run0 := by decide +kernel

private theorem box27477_2_gram2_run : box27477_2_gram1_left.bind (run row27477Orientation.signs 6 0x602121303210213032707130) = box27477_2_gram2_run0 :=
  box27477_2_gram2_run0_eq

private def box27477_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram2_run0 0 0 1 7 (-147811183203274) false).map Grid.toRows)
private def box27477_2_gram2_left : Option (Grid 12) := box27477_2_gram2_leftRows.map Grid.ofRows
private theorem box27477_2_gram2_left_eq : splitChild? row27477Orientation.signs box27477_2_gram2_run0 0 0 1 7 (-147811183203274) false = box27477_2_gram2_left := by decide +kernel

private def box27477_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram2_run0 0 0 1 7 (-147811183203274) true).map Grid.toRows)
private def box27477_2_gram2_right : Option (Grid 12) := box27477_2_gram2_rightRows.map Grid.ofRows
private theorem box27477_2_gram2_right_eq : splitChild? row27477Orientation.signs box27477_2_gram2_run0 0 0 1 7 (-147811183203274) true = box27477_2_gram2_right := by decide +kernel

private def box27477_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram2_left.bind (run row27477Orientation.signs 28 0x6193916291329631923163212130321092649173428142519631732163219670213032106174917321737653637254718271327176217310))).map Grid.toRows)
private def box27477_2_gram3_run0 : Option (Grid 12) := box27477_2_gram3_run0Rows.map Grid.ofRows
private theorem box27477_2_gram3_run0_eq : (box27477_2_gram2_left.bind (run row27477Orientation.signs 28 0x6193916291329631923163212130321092649173428142519631732163219670213032106174917321737653637254718271327176217310)) = box27477_2_gram3_run0 := by decide +kernel

private theorem box27477_2_gram3_run : box27477_2_gram2_left.bind (run row27477Orientation.signs 28 0x6193916291329631923163212130321092649173428142519631732163219670213032106174917321737653637254718271327176217310) = box27477_2_gram3_run0 :=
  box27477_2_gram3_run0_eq

def box27477_2_gram3 : Tree 12 := .close 28 0x6193916291329631923163212130321092649173428142519631732163219670213032106174917321737653637254718271327176217310
private theorem box27477_2_gram3_checked : box27477_2_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27477_2_gram3_run (by decide +kernel)

private def box27477_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram2_right.bind (run row27477Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27477_2_gram4_run0 : Option (Grid 12) := box27477_2_gram4_run0Rows.map Grid.ofRows
private theorem box27477_2_gram4_run0_eq : (box27477_2_gram2_right.bind (run row27477Orientation.signs 1 0x9174)) = box27477_2_gram4_run0 := by decide +kernel

private theorem box27477_2_gram4_run : box27477_2_gram2_right.bind (run row27477Orientation.signs 1 0x9174) = box27477_2_gram4_run0 :=
  box27477_2_gram4_run0_eq

private def box27477_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram4_run0 0 0 0 7 (48016631505048) false).map Grid.toRows)
private def box27477_2_gram4_left : Option (Grid 12) := box27477_2_gram4_leftRows.map Grid.ofRows
private theorem box27477_2_gram4_left_eq : splitChild? row27477Orientation.signs box27477_2_gram4_run0 0 0 0 7 (48016631505048) false = box27477_2_gram4_left := by decide +kernel

private def box27477_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram4_run0 0 0 0 7 (48016631505048) true).map Grid.toRows)
private def box27477_2_gram4_right : Option (Grid 12) := box27477_2_gram4_rightRows.map Grid.ofRows
private theorem box27477_2_gram4_right_eq : splitChild? row27477Orientation.signs box27477_2_gram4_run0 0 0 0 7 (48016631505048) true = box27477_2_gram4_right := by decide +kernel

private def box27477_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram4_left.bind (run row27477Orientation.signs 32 0x916361929672637291629132613263217690967021303210639763946094926492739073427142514231762196705470437021307320321092317621602150212130321021309270327091709740))).map Grid.toRows)
private def box27477_2_gram5_run0 : Option (Grid 12) := box27477_2_gram5_run0Rows.map Grid.ofRows
private theorem box27477_2_gram5_run0_eq : (box27477_2_gram4_left.bind (run row27477Orientation.signs 32 0x916361929672637291629132613263217690967021303210639763946094926492739073427142514231762196705470437021307320321092317621602150212130321021309270327091709740)) = box27477_2_gram5_run0 := by decide +kernel

private def box27477_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram5_run0.bind (run row27477Orientation.signs 7 0x9163619296726372916291326132))).map Grid.toRows)
private def box27477_2_gram5_run32 : Option (Grid 12) := box27477_2_gram5_run32Rows.map Grid.ofRows
private theorem box27477_2_gram5_run32_eq : (box27477_2_gram5_run0.bind (run row27477Orientation.signs 7 0x9163619296726372916291326132)) = box27477_2_gram5_run32 := by decide +kernel

private theorem box27477_2_gram5_run : box27477_2_gram4_left.bind (run row27477Orientation.signs 39 0x916361929672637291629132613263217690967021303210639763946094926492739073427142514231762196705470437021307320321092317621602150212130321021309270327091709740) = box27477_2_gram5_run32 :=
  run_from_eq row27477Orientation.signs 32 7 0x916361929672637291629132613263217690967021303210639763946094926492739073427142514231762196705470437021307320321092317621602150212130321021309270327091709740 box27477_2_gram5_run0_eq (box27477_2_gram5_run32_eq)

def box27477_2_gram5 : Tree 12 := .close 39 0x916361929672637291629132613263217690967021303210639763946094926492739073427142514231762196705470437021307320321092317621602150212130321021309270327091709740
private theorem box27477_2_gram5_checked : box27477_2_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27477_2_gram5_run (by decide +kernel)

private def box27477_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram4_right.bind (run row27477Orientation.signs 21 0x976496709764926496707620321042766072764021307620321060945021967076206094967060723270))).map Grid.toRows)
private def box27477_2_gram6_run0 : Option (Grid 12) := box27477_2_gram6_run0Rows.map Grid.ofRows
private theorem box27477_2_gram6_run0_eq : (box27477_2_gram4_right.bind (run row27477Orientation.signs 21 0x976496709764926496707620321042766072764021307620321060945021967076206094967060723270)) = box27477_2_gram6_run0 := by decide +kernel

private theorem box27477_2_gram6_run : box27477_2_gram4_right.bind (run row27477Orientation.signs 21 0x976496709764926496707620321042766072764021307620321060945021967076206094967060723270) = box27477_2_gram6_run0 :=
  box27477_2_gram6_run0_eq

private def box27477_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram6_run0 0 0 1 7 (-130251068655700) false).map Grid.toRows)
private def box27477_2_gram6_left : Option (Grid 12) := box27477_2_gram6_leftRows.map Grid.ofRows
private theorem box27477_2_gram6_left_eq : splitChild? row27477Orientation.signs box27477_2_gram6_run0 0 0 1 7 (-130251068655700) false = box27477_2_gram6_left := by decide +kernel

private def box27477_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram6_run0 0 0 1 7 (-130251068655700) true).map Grid.toRows)
private def box27477_2_gram6_right : Option (Grid 12) := box27477_2_gram6_rightRows.map Grid.ofRows
private theorem box27477_2_gram6_right_eq : splitChild? row27477Orientation.signs box27477_2_gram6_run0 0 0 1 7 (-130251068655700) true = box27477_2_gram6_right := by decide +kernel

private def box27477_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram6_left.bind (run row27477Orientation.signs 32 0x9762769096709270976076207096907660949073607270629231403176909670435076209176609497649073405150414031502196704350213076206094976490735073607254714371327176217310))).map Grid.toRows)
private def box27477_2_gram7_run0 : Option (Grid 12) := box27477_2_gram7_run0Rows.map Grid.ofRows
private theorem box27477_2_gram7_run0_eq : (box27477_2_gram6_left.bind (run row27477Orientation.signs 32 0x9762769096709270976076207096907660949073607270629231403176909670435076209176609497649073405150414031502196704350213076206094976490735073607254714371327176217310)) = box27477_2_gram7_run0 := by decide +kernel

private def box27477_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram7_run0.bind (run row27477Orientation.signs 8 0x97627690967092709760762070969076))).map Grid.toRows)
private def box27477_2_gram7_run32 : Option (Grid 12) := box27477_2_gram7_run32Rows.map Grid.ofRows
private theorem box27477_2_gram7_run32_eq : (box27477_2_gram7_run0.bind (run row27477Orientation.signs 8 0x97627690967092709760762070969076)) = box27477_2_gram7_run32 := by decide +kernel

private theorem box27477_2_gram7_run : box27477_2_gram6_left.bind (run row27477Orientation.signs 40 0x9762769096709270976076207096907660949073607270629231403176909670435076209176609497649073405150414031502196704350213076206094976490735073607254714371327176217310) = box27477_2_gram7_run32 :=
  run_from_eq row27477Orientation.signs 32 8 0x9762769096709270976076207096907660949073607270629231403176909670435076209176609497649073405150414031502196704350213076206094976490735073607254714371327176217310 box27477_2_gram7_run0_eq (box27477_2_gram7_run32_eq)

def box27477_2_gram7 : Tree 12 := .close 40 0x9762769096709270976076207096907660949073607270629231403176909670435076209176609497649073405150414031502196704350213076206094976490735073607254714371327176217310
private theorem box27477_2_gram7_checked : box27477_2_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27477_2_gram7_run (by decide +kernel)

private def box27477_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram6_right.bind (run row27477Orientation.signs 4 0x9231917661745471))).map Grid.toRows)
private def box27477_2_gram8_run0 : Option (Grid 12) := box27477_2_gram8_run0Rows.map Grid.ofRows
private theorem box27477_2_gram8_run0_eq : (box27477_2_gram6_right.bind (run row27477Orientation.signs 4 0x9231917661745471)) = box27477_2_gram8_run0 := by decide +kernel

private theorem box27477_2_gram8_run : box27477_2_gram6_right.bind (run row27477Orientation.signs 4 0x9231917661745471) = box27477_2_gram8_run0 :=
  box27477_2_gram8_run0_eq

private def box27477_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram8_run0 0 0 0 7 (64148182295629) false).map Grid.toRows)
private def box27477_2_gram8_left : Option (Grid 12) := box27477_2_gram8_leftRows.map Grid.ofRows
private theorem box27477_2_gram8_left_eq : splitChild? row27477Orientation.signs box27477_2_gram8_run0 0 0 0 7 (64148182295629) false = box27477_2_gram8_left := by decide +kernel

private def box27477_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram8_run0 0 0 0 7 (64148182295629) true).map Grid.toRows)
private def box27477_2_gram8_right : Option (Grid 12) := box27477_2_gram8_rightRows.map Grid.ofRows
private theorem box27477_2_gram8_right_eq : splitChild? row27477Orientation.signs box27477_2_gram8_run0 0 0 0 7 (64148182295629) true = box27477_2_gram8_right := by decide +kernel

private def box27477_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram8_left.bind (run row27477Orientation.signs 29 0x90737392907232619270217021309720321063979076617497649264425160219670637042707640213076206120639742766094407132707310))).map Grid.toRows)
private def box27477_2_gram9_run0 : Option (Grid 12) := box27477_2_gram9_run0Rows.map Grid.ofRows
private theorem box27477_2_gram9_run0_eq : (box27477_2_gram8_left.bind (run row27477Orientation.signs 29 0x90737392907232619270217021309720321063979076617497649264425160219670637042707640213076206120639742766094407132707310)) = box27477_2_gram9_run0 := by decide +kernel

private theorem box27477_2_gram9_run : box27477_2_gram8_left.bind (run row27477Orientation.signs 29 0x90737392907232619270217021309720321063979076617497649264425160219670637042707640213076206120639742766094407132707310) = box27477_2_gram9_run0 :=
  box27477_2_gram9_run0_eq

def box27477_2_gram9 : Tree 12 := .close 29 0x90737392907232619270217021309720321063979076617497649264425160219670637042707640213076206120639742766094407132707310
private theorem box27477_2_gram9_checked : box27477_2_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27477_2_gram9_run (by decide +kernel)

private def box27477_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram8_right.bind (run row27477Orientation.signs 8 0x90767694607297629670927076407620))).map Grid.toRows)
private def box27477_2_gram10_run0 : Option (Grid 12) := box27477_2_gram10_run0Rows.map Grid.ofRows
private theorem box27477_2_gram10_run0_eq : (box27477_2_gram8_right.bind (run row27477Orientation.signs 8 0x90767694607297629670927076407620)) = box27477_2_gram10_run0 := by decide +kernel

private theorem box27477_2_gram10_run : box27477_2_gram8_right.bind (run row27477Orientation.signs 8 0x90767694607297629670927076407620) = box27477_2_gram10_run0 :=
  box27477_2_gram10_run0_eq

def box27477_2_gram10 : Tree 12 := .close 8 0x90767694607297629670927076407620
private theorem box27477_2_gram10_checked : box27477_2_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box27477_2_gram10_run (by decide +kernel)

def box27477_2_gram8 : Tree 12 := .split 4 0x9231917661745471 0 7 (64148182295629) box27477_2_gram9 box27477_2_gram10
private theorem box27477_2_gram8_checked : box27477_2_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27477_2_gram8_run box27477_2_gram8_left_eq box27477_2_gram8_right_eq box27477_2_gram9_checked box27477_2_gram10_checked

def box27477_2_gram6 : Tree 12 := .split 21 0x976496709764926496707620321042766072764021307620321060945021967076206094967060723270 1 7 (-130251068655700) box27477_2_gram7 box27477_2_gram8
private theorem box27477_2_gram6_checked : box27477_2_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27477_2_gram6_run box27477_2_gram6_left_eq box27477_2_gram6_right_eq box27477_2_gram7_checked box27477_2_gram8_checked

def box27477_2_gram4 : Tree 12 := .split 1 0x9174 0 7 (48016631505048) box27477_2_gram5 box27477_2_gram6
private theorem box27477_2_gram4_checked : box27477_2_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_2_gram4_run box27477_2_gram4_left_eq box27477_2_gram4_right_eq box27477_2_gram5_checked box27477_2_gram6_checked

def box27477_2_gram2 : Tree 12 := .split 6 0x602121303210213032707130 1 7 (-147811183203274) box27477_2_gram3 box27477_2_gram4
private theorem box27477_2_gram2_checked : box27477_2_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_2_gram2_run box27477_2_gram2_left_eq box27477_2_gram2_right_eq box27477_2_gram3_checked box27477_2_gram4_checked

private def box27477_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram1_right.bind (run row27477Orientation.signs 8 0x90646072769096706072703171307310))).map Grid.toRows)
private def box27477_2_gram11_run0 : Option (Grid 12) := box27477_2_gram11_run0Rows.map Grid.ofRows
private theorem box27477_2_gram11_run0_eq : (box27477_2_gram1_right.bind (run row27477Orientation.signs 8 0x90646072769096706072703171307310)) = box27477_2_gram11_run0 := by decide +kernel

private theorem box27477_2_gram11_run : box27477_2_gram1_right.bind (run row27477Orientation.signs 8 0x90646072769096706072703171307310) = box27477_2_gram11_run0 :=
  box27477_2_gram11_run0_eq

def box27477_2_gram11 : Tree 12 := .close 8 0x90646072769096706072703171307310
private theorem box27477_2_gram11_checked : box27477_2_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_2_gram11_run (by decide +kernel)

def box27477_2_gram1 : Tree 12 := .split 2 0x70417621 0 7 (80279733086211) box27477_2_gram2 box27477_2_gram11
private theorem box27477_2_gram1_checked : box27477_2_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_2_gram1_run box27477_2_gram1_left_eq box27477_2_gram1_right_eq box27477_2_gram2_checked box27477_2_gram11_checked

private def box27477_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651))).map Grid.toRows)
private def box27477_2_gram12_run0 : Option (Grid 12) := box27477_2_gram12_run0Rows.map Grid.ofRows
private theorem box27477_2_gram12_run0_eq : (box27477_2_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651)) = box27477_2_gram12_run0 := by decide +kernel

private theorem box27477_2_gram12_run : box27477_2_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651) = box27477_2_gram12_run0 :=
  box27477_2_gram12_run0_eq

private def box27477_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram12_run0 0 0 0 7 (75684793006379) false).map Grid.toRows)
private def box27477_2_gram12_left : Option (Grid 12) := box27477_2_gram12_leftRows.map Grid.ofRows
private theorem box27477_2_gram12_left_eq : splitChild? row27477Orientation.signs box27477_2_gram12_run0 0 0 0 7 (75684793006379) false = box27477_2_gram12_left := by decide +kernel

private def box27477_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram12_run0 0 0 0 7 (75684793006379) true).map Grid.toRows)
private def box27477_2_gram12_right : Option (Grid 12) := box27477_2_gram12_rightRows.map Grid.ofRows
private theorem box27477_2_gram12_right_eq : splitChild? row27477Orientation.signs box27477_2_gram12_run0 0 0 0 7 (75684793006379) true = box27477_2_gram12_right := by decide +kernel

private def box27477_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram12_left.bind (run row27477Orientation.signs 5 0x60212130321021303270))).map Grid.toRows)
private def box27477_2_gram13_run0 : Option (Grid 12) := box27477_2_gram13_run0Rows.map Grid.ofRows
private theorem box27477_2_gram13_run0_eq : (box27477_2_gram12_left.bind (run row27477Orientation.signs 5 0x60212130321021303270)) = box27477_2_gram13_run0 := by decide +kernel

private theorem box27477_2_gram13_run : box27477_2_gram12_left.bind (run row27477Orientation.signs 5 0x60212130321021303270) = box27477_2_gram13_run0 :=
  box27477_2_gram13_run0_eq

private def box27477_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram13_run0 0 0 1 7 (-67958171815355) false).map Grid.toRows)
private def box27477_2_gram13_left : Option (Grid 12) := box27477_2_gram13_leftRows.map Grid.ofRows
private theorem box27477_2_gram13_left_eq : splitChild? row27477Orientation.signs box27477_2_gram13_run0 0 0 1 7 (-67958171815355) false = box27477_2_gram13_left := by decide +kernel

private def box27477_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram13_run0 0 0 1 7 (-67958171815355) true).map Grid.toRows)
private def box27477_2_gram13_right : Option (Grid 12) := box27477_2_gram13_rightRows.map Grid.ofRows
private theorem box27477_2_gram13_right_eq : splitChild? row27477Orientation.signs box27477_2_gram13_run0 0 0 1 7 (-67958171815355) true = box27477_2_gram13_right := by decide +kernel

private def box27477_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram13_left.bind (run row27477Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27477_2_gram14_run0 : Option (Grid 12) := box27477_2_gram14_run0Rows.map Grid.ofRows
private theorem box27477_2_gram14_run0_eq : (box27477_2_gram13_left.bind (run row27477Orientation.signs 1 0x5471)) = box27477_2_gram14_run0 := by decide +kernel

private theorem box27477_2_gram14_run : box27477_2_gram13_left.bind (run row27477Orientation.signs 1 0x5471) = box27477_2_gram14_run0 :=
  box27477_2_gram14_run0_eq

private def box27477_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram14_run0 0 0 0 7 (45719161465132) false).map Grid.toRows)
private def box27477_2_gram14_left : Option (Grid 12) := box27477_2_gram14_leftRows.map Grid.ofRows
private theorem box27477_2_gram14_left_eq : splitChild? row27477Orientation.signs box27477_2_gram14_run0 0 0 0 7 (45719161465132) false = box27477_2_gram14_left := by decide +kernel

private def box27477_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram14_run0 0 0 0 7 (45719161465132) true).map Grid.toRows)
private def box27477_2_gram14_right : Option (Grid 12) := box27477_2_gram14_rightRows.map Grid.ofRows
private theorem box27477_2_gram14_right_eq : splitChild? row27477Orientation.signs box27477_2_gram14_run0 0 0 0 7 (45719161465132) true = box27477_2_gram14_right := by decide +kernel

private def box27477_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram14_left.bind (run row27477Orientation.signs 3 0x312032707310))).map Grid.toRows)
private def box27477_2_gram15_run0 : Option (Grid 12) := box27477_2_gram15_run0Rows.map Grid.ofRows
private theorem box27477_2_gram15_run0_eq : (box27477_2_gram14_left.bind (run row27477Orientation.signs 3 0x312032707310)) = box27477_2_gram15_run0 := by decide +kernel

private theorem box27477_2_gram15_run : box27477_2_gram14_left.bind (run row27477Orientation.signs 3 0x312032707310) = box27477_2_gram15_run0 :=
  box27477_2_gram15_run0_eq

def box27477_2_gram15 : Tree 12 := .close 3 0x312032707310
private theorem box27477_2_gram15_checked : box27477_2_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27477_2_gram15_run (by decide +kernel)

private def box27477_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram14_right.bind (run row27477Orientation.signs 30 0x425153216021732032106394617497649670213076203210602121303210213032106174213076203210602176402130609496703270764076207310))).map Grid.toRows)
private def box27477_2_gram16_run0 : Option (Grid 12) := box27477_2_gram16_run0Rows.map Grid.ofRows
private theorem box27477_2_gram16_run0_eq : (box27477_2_gram14_right.bind (run row27477Orientation.signs 30 0x425153216021732032106394617497649670213076203210602121303210213032106174213076203210602176402130609496703270764076207310)) = box27477_2_gram16_run0 := by decide +kernel

private theorem box27477_2_gram16_run : box27477_2_gram14_right.bind (run row27477Orientation.signs 30 0x425153216021732032106394617497649670213076203210602121303210213032106174213076203210602176402130609496703270764076207310) = box27477_2_gram16_run0 :=
  box27477_2_gram16_run0_eq

private def box27477_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram16_run0 0 0 1 7 (-90324562961741) false).map Grid.toRows)
private def box27477_2_gram16_left : Option (Grid 12) := box27477_2_gram16_leftRows.map Grid.ofRows
private theorem box27477_2_gram16_left_eq : splitChild? row27477Orientation.signs box27477_2_gram16_run0 0 0 1 7 (-90324562961741) false = box27477_2_gram16_left := by decide +kernel

private def box27477_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_2_gram16_run0 0 0 1 7 (-90324562961741) true).map Grid.toRows)
private def box27477_2_gram16_right : Option (Grid 12) := box27477_2_gram16_rightRows.map Grid.ofRows
private theorem box27477_2_gram16_right_eq : splitChild? row27477Orientation.signs box27477_2_gram16_run0 0 0 1 7 (-90324562961741) true = box27477_2_gram16_right := by decide +kernel

private def box27477_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram16_left.bind (run row27477Orientation.signs 32 0x7641762121306120321032956094617492644051954021307620531052974296329560949253427150714051532150212130509732959541916496707620917660219670617497647640762060949264547142714071))).map Grid.toRows)
private def box27477_2_gram17_run0 : Option (Grid 12) := box27477_2_gram17_run0Rows.map Grid.ofRows
private theorem box27477_2_gram17_run0_eq : (box27477_2_gram16_left.bind (run row27477Orientation.signs 32 0x7641762121306120321032956094617492644051954021307620531052974296329560949253427150714051532150212130509732959541916496707620917660219670617497647640762060949264547142714071)) = box27477_2_gram17_run0 := by decide +kernel

private def box27477_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram17_run0.bind (run row27477Orientation.signs 11 0x76417621213061203210329560946174926440519540))).map Grid.toRows)
private def box27477_2_gram17_run32 : Option (Grid 12) := box27477_2_gram17_run32Rows.map Grid.ofRows
private theorem box27477_2_gram17_run32_eq : (box27477_2_gram17_run0.bind (run row27477Orientation.signs 11 0x76417621213061203210329560946174926440519540)) = box27477_2_gram17_run32 := by decide +kernel

private theorem box27477_2_gram17_run : box27477_2_gram16_left.bind (run row27477Orientation.signs 43 0x7641762121306120321032956094617492644051954021307620531052974296329560949253427150714051532150212130509732959541916496707620917660219670617497647640762060949264547142714071) = box27477_2_gram17_run32 :=
  run_from_eq row27477Orientation.signs 32 11 0x7641762121306120321032956094617492644051954021307620531052974296329560949253427150714051532150212130509732959541916496707620917660219670617497647640762060949264547142714071 box27477_2_gram17_run0_eq (box27477_2_gram17_run32_eq)

def box27477_2_gram17 : Tree 12 := .close 43 0x7641762121306120321032956094617492644051954021307620531052974296329560949253427150714051532150212130509732959541916496707620917660219670617497647640762060949264547142714071
private theorem box27477_2_gram17_checked : box27477_2_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27477_2_gram17_run (by decide +kernel)

private def box27477_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram16_right.bind (run row27477Orientation.signs 22 0x7362736176417621213061206397639460946174976440714361764176216321967063704370327076207310))).map Grid.toRows)
private def box27477_2_gram18_run0 : Option (Grid 12) := box27477_2_gram18_run0Rows.map Grid.ofRows
private theorem box27477_2_gram18_run0_eq : (box27477_2_gram16_right.bind (run row27477Orientation.signs 22 0x7362736176417621213061206397639460946174976440714361764176216321967063704370327076207310)) = box27477_2_gram18_run0 := by decide +kernel

private theorem box27477_2_gram18_run : box27477_2_gram16_right.bind (run row27477Orientation.signs 22 0x7362736176417621213061206397639460946174976440714361764176216321967063704370327076207310) = box27477_2_gram18_run0 :=
  box27477_2_gram18_run0_eq

def box27477_2_gram18 : Tree 12 := .close 22 0x7362736176417621213061206397639460946174976440714361764176216321967063704370327076207310
private theorem box27477_2_gram18_checked : box27477_2_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27477_2_gram18_run (by decide +kernel)

def box27477_2_gram16 : Tree 12 := .split 30 0x425153216021732032106394617497649670213076203210602121303210213032106174213076203210602176402130609496703270764076207310 1 7 (-90324562961741) box27477_2_gram17 box27477_2_gram18
private theorem box27477_2_gram16_checked : box27477_2_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box27477_2_gram16_run box27477_2_gram16_left_eq box27477_2_gram16_right_eq box27477_2_gram17_checked box27477_2_gram18_checked

def box27477_2_gram14 : Tree 12 := .split 1 0x5471 0 7 (45719161465132) box27477_2_gram15 box27477_2_gram16
private theorem box27477_2_gram14_checked : box27477_2_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box27477_2_gram14_run box27477_2_gram14_left_eq box27477_2_gram14_right_eq box27477_2_gram15_checked box27477_2_gram16_checked

private def box27477_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram13_right.bind (run row27477Orientation.signs 2 0x60545471))).map Grid.toRows)
private def box27477_2_gram19_run0 : Option (Grid 12) := box27477_2_gram19_run0Rows.map Grid.ofRows
private theorem box27477_2_gram19_run0_eq : (box27477_2_gram13_right.bind (run row27477Orientation.signs 2 0x60545471)) = box27477_2_gram19_run0 := by decide +kernel

private theorem box27477_2_gram19_run : box27477_2_gram13_right.bind (run row27477Orientation.signs 2 0x60545471) = box27477_2_gram19_run0 :=
  box27477_2_gram19_run0_eq

def box27477_2_gram19 : Tree 12 := .close 2 0x60545471
private theorem box27477_2_gram19_checked : box27477_2_gram19.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27477_2_gram19_run (by decide +kernel)

def box27477_2_gram13 : Tree 12 := .split 5 0x60212130321021303270 1 7 (-67958171815355) box27477_2_gram14 box27477_2_gram19
private theorem box27477_2_gram13_checked : box27477_2_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box27477_2_gram13_run box27477_2_gram13_left_eq box27477_2_gram13_right_eq box27477_2_gram14_checked box27477_2_gram19_checked

private def box27477_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_2_gram12_right.bind (run row27477Orientation.signs 7 0x9760762060946072706296717640))).map Grid.toRows)
private def box27477_2_gram20_run0 : Option (Grid 12) := box27477_2_gram20_run0Rows.map Grid.ofRows
private theorem box27477_2_gram20_run0_eq : (box27477_2_gram12_right.bind (run row27477Orientation.signs 7 0x9760762060946072706296717640)) = box27477_2_gram20_run0 := by decide +kernel

private theorem box27477_2_gram20_run : box27477_2_gram12_right.bind (run row27477Orientation.signs 7 0x9760762060946072706296717640) = box27477_2_gram20_run0 :=
  box27477_2_gram20_run0_eq

def box27477_2_gram20 : Tree 12 := .close 7 0x9760762060946072706296717640
private theorem box27477_2_gram20_checked : box27477_2_gram20.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27477_2_gram20_run (by decide +kernel)

def box27477_2_gram12 : Tree 12 := .split 3 0x609496717651 0 7 (75684793006379) box27477_2_gram13 box27477_2_gram20
private theorem box27477_2_gram12_checked : box27477_2_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27477_2_gram12_run box27477_2_gram12_left_eq box27477_2_gram12_right_eq box27477_2_gram13_checked box27477_2_gram20_checked

def box27477_2_gram0 : Tree 12 := .split 0 0x0 1 7 (-112690954108126) box27477_2_gram1 box27477_2_gram12
private theorem box27477_2_gram0_checked : box27477_2_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_2_start = true :=
  Tree.checkToFrom_split_eq box27477_2_gram0_run box27477_2_gram0_left_eq box27477_2_gram0_right_eq box27477_2_gram1_checked box27477_2_gram12_checked

def box27477_2 : CoherenceTree 12 := .box box27477_2_gram0

theorem box27477_2_checked : box27477_2.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27477_2_gram0)
    box27477_2_start_eq box27477_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
