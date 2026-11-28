module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box25292_11_start : Option (Grid 12) := box25292_11_startRows.map Grid.ofRows
private theorem box25292_11_start_eq : (some (angleStart row25292Pattern row25292Cuts (207851678114774, 208221114021707))) = box25292_11_start := by decide +kernel

private def box25292_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_start.bind (run row25292Orientation.signs 7 0x7483807398539043876176317531))).map Grid.toRows)
private def box25292_11_gram0_run0 : Option (Grid 12) := box25292_11_gram0_run0Rows.map Grid.ofRows
private theorem box25292_11_gram0_run0_eq : (box25292_11_start.bind (run row25292Orientation.signs 7 0x7483807398539043876176317531)) = box25292_11_gram0_run0 := by decide +kernel

private theorem box25292_11_gram0_run : box25292_11_start.bind (run row25292Orientation.signs 7 0x7483807398539043876176317531) = box25292_11_gram0_run0 :=
  box25292_11_gram0_run0_eq

private def box25292_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram0_run0 0 0 0 9 (-51334559333186) false).map Grid.toRows)
private def box25292_11_gram0_left : Option (Grid 12) := box25292_11_gram0_leftRows.map Grid.ofRows
private theorem box25292_11_gram0_left_eq : splitChild? row25292Orientation.signs box25292_11_gram0_run0 0 0 0 9 (-51334559333186) false = box25292_11_gram0_left := by decide +kernel

private def box25292_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram0_run0 0 0 0 9 (-51334559333186) true).map Grid.toRows)
private def box25292_11_gram0_right : Option (Grid 12) := box25292_11_gram0_rightRows.map Grid.ofRows
private theorem box25292_11_gram0_right_eq : splitChild? row25292Orientation.signs box25292_11_gram0_run0 0 0 0 9 (-51334559333186) true = box25292_11_gram0_right := by decide +kernel

private def box25292_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram0_left.bind (run row25292Orientation.signs 14 0x42313210826121303210327121303210327121303210327154902130))).map Grid.toRows)
private def box25292_11_gram1_run0 : Option (Grid 12) := box25292_11_gram1_run0Rows.map Grid.ofRows
private theorem box25292_11_gram1_run0_eq : (box25292_11_gram0_left.bind (run row25292Orientation.signs 14 0x42313210826121303210327121303210327121303210327154902130)) = box25292_11_gram1_run0 := by decide +kernel

private theorem box25292_11_gram1_run : box25292_11_gram0_left.bind (run row25292Orientation.signs 14 0x42313210826121303210327121303210327121303210327154902130) = box25292_11_gram1_run0 :=
  box25292_11_gram1_run0_eq

private def box25292_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram1_run0 0 0 2 4 (-86302220980055) false).map Grid.toRows)
private def box25292_11_gram1_left : Option (Grid 12) := box25292_11_gram1_leftRows.map Grid.ofRows
private theorem box25292_11_gram1_left_eq : splitChild? row25292Orientation.signs box25292_11_gram1_run0 0 0 2 4 (-86302220980055) false = box25292_11_gram1_left := by decide +kernel

private def box25292_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram1_run0 0 0 2 4 (-86302220980055) true).map Grid.toRows)
private def box25292_11_gram1_right : Option (Grid 12) := box25292_11_gram1_rightRows.map Grid.ofRows
private theorem box25292_11_gram1_right_eq : splitChild? row25292Orientation.signs box25292_11_gram1_run0 0 0 2 4 (-86302220980055) true = box25292_11_gram1_right := by decide +kernel

private def box25292_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram1_left.bind (run row25292Orientation.signs 13 0x60749264826176212130608232712130b07232712130b2743240))).map Grid.toRows)
private def box25292_11_gram2_run0 : Option (Grid 12) := box25292_11_gram2_run0Rows.map Grid.ofRows
private theorem box25292_11_gram2_run0_eq : (box25292_11_gram1_left.bind (run row25292Orientation.signs 13 0x60749264826176212130608232712130b07232712130b2743240)) = box25292_11_gram2_run0 := by decide +kernel

private theorem box25292_11_gram2_run : box25292_11_gram1_left.bind (run row25292Orientation.signs 13 0x60749264826176212130608232712130b07232712130b2743240) = box25292_11_gram2_run0 :=
  box25292_11_gram2_run0_eq

private def box25292_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram2_run0 0 0 0 9 (-93714504761838) false).map Grid.toRows)
private def box25292_11_gram2_left : Option (Grid 12) := box25292_11_gram2_leftRows.map Grid.ofRows
private theorem box25292_11_gram2_left_eq : splitChild? row25292Orientation.signs box25292_11_gram2_run0 0 0 0 9 (-93714504761838) false = box25292_11_gram2_left := by decide +kernel

private def box25292_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram2_run0 0 0 0 9 (-93714504761838) true).map Grid.toRows)
private def box25292_11_gram2_right : Option (Grid 12) := box25292_11_gram2_rightRows.map Grid.ofRows
private theorem box25292_11_gram2_right_eq : splitChild? row25292Orientation.signs box25292_11_gram2_run0 0 0 0 9 (-93714504761838) true = box25292_11_gram2_right := by decide +kernel

private def box25292_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram2_left.bind (run row25292Orientation.signs 14 0x90729280983098209720978370929062986197619640924091409830))).map Grid.toRows)
private def box25292_11_gram3_run0 : Option (Grid 12) := box25292_11_gram3_run0Rows.map Grid.ofRows
private theorem box25292_11_gram3_run0_eq : (box25292_11_gram2_left.bind (run row25292Orientation.signs 14 0x90729280983098209720978370929062986197619640924091409830)) = box25292_11_gram3_run0 := by decide +kernel

private theorem box25292_11_gram3_run : box25292_11_gram2_left.bind (run row25292Orientation.signs 14 0x90729280983098209720978370929062986197619640924091409830) = box25292_11_gram3_run0 :=
  box25292_11_gram3_run0_eq

def box25292_11_gram3 : Tree 12 := .close 14 0x90729280983098209720978370929062986197619640924091409830
private theorem box25292_11_gram3_checked : box25292_11_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box25292_11_gram3_run (by decide +kernel)

private def box25292_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram2_right.bind (run row25292Orientation.signs 5 0x4276b190914091309340))).map Grid.toRows)
private def box25292_11_gram4_run0 : Option (Grid 12) := box25292_11_gram4_run0Rows.map Grid.ofRows
private theorem box25292_11_gram4_run0_eq : (box25292_11_gram2_right.bind (run row25292Orientation.signs 5 0x4276b190914091309340)) = box25292_11_gram4_run0 := by decide +kernel

private theorem box25292_11_gram4_run : box25292_11_gram2_right.bind (run row25292Orientation.signs 5 0x4276b190914091309340) = box25292_11_gram4_run0 :=
  box25292_11_gram4_run0_eq

private def box25292_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram4_run0 0 0 2 4 (-107721755961314) false).map Grid.toRows)
private def box25292_11_gram4_left : Option (Grid 12) := box25292_11_gram4_leftRows.map Grid.ofRows
private theorem box25292_11_gram4_left_eq : splitChild? row25292Orientation.signs box25292_11_gram4_run0 0 0 2 4 (-107721755961314) false = box25292_11_gram4_left := by decide +kernel

private def box25292_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram4_run0 0 0 2 4 (-107721755961314) true).map Grid.toRows)
private def box25292_11_gram4_right : Option (Grid 12) := box25292_11_gram4_rightRows.map Grid.ofRows
private theorem box25292_11_gram4_right_eq : splitChild? row25292Orientation.signs box25292_11_gram4_run0 0 0 2 4 (-107721755961314) true = box25292_11_gram4_right := by decide +kernel

private def box25292_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram4_left.bind (run row25292Orientation.signs 32 0x51b9b576b176b195b694b691b681b571756176216521b8909640914098206194986452938073b1729062964291426042826187219640324021404276b1946574617460749264b472b072964275419231762196405294b27461742174607492647462764271427042))).map Grid.toRows)
private def box25292_11_gram5_run0 : Option (Grid 12) := box25292_11_gram5_run0Rows.map Grid.ofRows
private theorem box25292_11_gram5_run0_eq : (box25292_11_gram4_left.bind (run row25292Orientation.signs 32 0x51b9b576b176b195b694b691b681b571756176216521b8909640914098206194986452938073b1729062964291426042826187219640324021404276b1946574617460749264b472b072964275419231762196405294b27461742174607492647462764271427042)) = box25292_11_gram5_run0 := by decide +kernel

private def box25292_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram5_run0.bind (run row25292Orientation.signs 20 0x51b9b576b176b195b694b691b681b571756176216521b8909640914098206194986452938073b172))).map Grid.toRows)
private def box25292_11_gram5_run32 : Option (Grid 12) := box25292_11_gram5_run32Rows.map Grid.ofRows
private theorem box25292_11_gram5_run32_eq : (box25292_11_gram5_run0.bind (run row25292Orientation.signs 20 0x51b9b576b176b195b694b691b681b571756176216521b8909640914098206194986452938073b172)) = box25292_11_gram5_run32 := by decide +kernel

private theorem box25292_11_gram5_run : box25292_11_gram4_left.bind (run row25292Orientation.signs 52 0x51b9b576b176b195b694b691b681b571756176216521b8909640914098206194986452938073b1729062964291426042826187219640324021404276b1946574617460749264b472b072964275419231762196405294b27461742174607492647462764271427042) = box25292_11_gram5_run32 :=
  run_from_eq row25292Orientation.signs 32 20 0x51b9b576b176b195b694b691b681b571756176216521b8909640914098206194986452938073b1729062964291426042826187219640324021404276b1946574617460749264b472b072964275419231762196405294b27461742174607492647462764271427042 box25292_11_gram5_run0_eq (box25292_11_gram5_run32_eq)

def box25292_11_gram5 : Tree 12 := .close 52 0x51b9b576b176b195b694b691b681b571756176216521b8909640914098206194986452938073b1729062964291426042826187219640324021404276b1946574617460749264b472b072964275419231762196405294b27461742174607492647462764271427042
private theorem box25292_11_gram5_checked : box25292_11_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box25292_11_gram5_run (by decide +kernel)

private def box25292_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram4_right.bind (run row25292Orientation.signs 16 0x74b9978393418721984082409820842091428042923182319840324021408420))).map Grid.toRows)
private def box25292_11_gram6_run0 : Option (Grid 12) := box25292_11_gram6_run0Rows.map Grid.ofRows
private theorem box25292_11_gram6_run0_eq : (box25292_11_gram4_right.bind (run row25292Orientation.signs 16 0x74b9978393418721984082409820842091428042923182319840324021408420)) = box25292_11_gram6_run0 := by decide +kernel

private theorem box25292_11_gram6_run : box25292_11_gram4_right.bind (run row25292Orientation.signs 16 0x74b9978393418721984082409820842091428042923182319840324021408420) = box25292_11_gram6_run0 :=
  box25292_11_gram6_run0_eq

def box25292_11_gram6 : Tree 12 := .close 16 0x74b9978393418721984082409820842091428042923182319840324021408420
private theorem box25292_11_gram6_checked : box25292_11_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box25292_11_gram6_run (by decide +kernel)

def box25292_11_gram4 : Tree 12 := .split 5 0x4276b190914091309340 2 4 (-107721755961314) box25292_11_gram5 box25292_11_gram6
private theorem box25292_11_gram4_checked : box25292_11_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box25292_11_gram4_run box25292_11_gram4_left_eq box25292_11_gram4_right_eq box25292_11_gram5_checked box25292_11_gram6_checked

def box25292_11_gram2 : Tree 12 := .split 13 0x60749264826176212130608232712130b07232712130b2743240 0 9 (-93714504761838) box25292_11_gram3 box25292_11_gram4
private theorem box25292_11_gram2_checked : box25292_11_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box25292_11_gram2_run box25292_11_gram2_left_eq box25292_11_gram2_right_eq box25292_11_gram3_checked box25292_11_gram4_checked

private def box25292_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram1_right.bind (run row25292Orientation.signs 4 0x8261824021408420))).map Grid.toRows)
private def box25292_11_gram7_run0 : Option (Grid 12) := box25292_11_gram7_run0Rows.map Grid.ofRows
private theorem box25292_11_gram7_run0_eq : (box25292_11_gram1_right.bind (run row25292Orientation.signs 4 0x8261824021408420)) = box25292_11_gram7_run0 := by decide +kernel

private theorem box25292_11_gram7_run : box25292_11_gram1_right.bind (run row25292Orientation.signs 4 0x8261824021408420) = box25292_11_gram7_run0 :=
  box25292_11_gram7_run0_eq

def box25292_11_gram7 : Tree 12 := .close 4 0x8261824021408420
private theorem box25292_11_gram7_checked : box25292_11_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box25292_11_gram7_run (by decide +kernel)

def box25292_11_gram1 : Tree 12 := .split 14 0x42313210826121303210327121303210327121303210327154902130 2 4 (-86302220980055) box25292_11_gram2 box25292_11_gram7
private theorem box25292_11_gram1_checked : box25292_11_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_11_gram1_run box25292_11_gram1_left_eq box25292_11_gram1_right_eq box25292_11_gram2_checked box25292_11_gram7_checked

private def box25292_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram0_right.bind (run row25292Orientation.signs 16 0x4231321082612130321032712130321032712130321032719041918098402130))).map Grid.toRows)
private def box25292_11_gram8_run0 : Option (Grid 12) := box25292_11_gram8_run0Rows.map Grid.ofRows
private theorem box25292_11_gram8_run0_eq : (box25292_11_gram0_right.bind (run row25292Orientation.signs 16 0x4231321082612130321032712130321032712130321032719041918098402130)) = box25292_11_gram8_run0 := by decide +kernel

private theorem box25292_11_gram8_run : box25292_11_gram0_right.bind (run row25292Orientation.signs 16 0x4231321082612130321032712130321032712130321032719041918098402130) = box25292_11_gram8_run0 :=
  box25292_11_gram8_run0_eq

private def box25292_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram8_run0 0 0 2 4 (-86302220980055) false).map Grid.toRows)
private def box25292_11_gram8_left : Option (Grid 12) := box25292_11_gram8_leftRows.map Grid.ofRows
private theorem box25292_11_gram8_left_eq : splitChild? row25292Orientation.signs box25292_11_gram8_run0 0 0 2 4 (-86302220980055) false = box25292_11_gram8_left := by decide +kernel

private def box25292_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram8_run0 0 0 2 4 (-86302220980055) true).map Grid.toRows)
private def box25292_11_gram8_right : Option (Grid 12) := box25292_11_gram8_rightRows.map Grid.ofRows
private theorem box25292_11_gram8_right_eq : splitChild? row25292Orientation.signs box25292_11_gram8_run0 0 0 2 4 (-86302220980055) true = box25292_11_gram8_right := by decide +kernel

private def box25292_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram8_left.bind (run row25292Orientation.signs 5 0x4276b0727621b2749274))).map Grid.toRows)
private def box25292_11_gram9_run0 : Option (Grid 12) := box25292_11_gram9_run0Rows.map Grid.ofRows
private theorem box25292_11_gram9_run0_eq : (box25292_11_gram8_left.bind (run row25292Orientation.signs 5 0x4276b0727621b2749274)) = box25292_11_gram9_run0 := by decide +kernel

private theorem box25292_11_gram9_run : box25292_11_gram8_left.bind (run row25292Orientation.signs 5 0x4276b0727621b2749274) = box25292_11_gram9_run0 :=
  box25292_11_gram9_run0_eq

private def box25292_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram9_run0 0 0 0 9 (-9373921704086) false).map Grid.toRows)
private def box25292_11_gram9_left : Option (Grid 12) := box25292_11_gram9_leftRows.map Grid.ofRows
private theorem box25292_11_gram9_left_eq : splitChild? row25292Orientation.signs box25292_11_gram9_run0 0 0 0 9 (-9373921704086) false = box25292_11_gram9_left := by decide +kernel

private def box25292_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram9_run0 0 0 0 9 (-9373921704086) true).map Grid.toRows)
private def box25292_11_gram9_right : Option (Grid 12) := box25292_11_gram9_rightRows.map Grid.ofRows
private theorem box25292_11_gram9_right_eq : splitChild? row25292Orientation.signs box25292_11_gram9_run0 0 0 0 9 (-9373921704086) true = box25292_11_gram9_right := by decide +kernel

private def box25292_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram9_left.bind (run row25292Orientation.signs 8 0x54905210504150935491b19093409140))).map Grid.toRows)
private def box25292_11_gram10_run0 : Option (Grid 12) := box25292_11_gram10_run0Rows.map Grid.ofRows
private theorem box25292_11_gram10_run0_eq : (box25292_11_gram9_left.bind (run row25292Orientation.signs 8 0x54905210504150935491b19093409140)) = box25292_11_gram10_run0 := by decide +kernel

private theorem box25292_11_gram10_run : box25292_11_gram9_left.bind (run row25292Orientation.signs 8 0x54905210504150935491b19093409140) = box25292_11_gram10_run0 :=
  box25292_11_gram10_run0_eq

private def box25292_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram10_run0 0 0 2 4 (-107766450789602) false).map Grid.toRows)
private def box25292_11_gram10_left : Option (Grid 12) := box25292_11_gram10_leftRows.map Grid.ofRows
private theorem box25292_11_gram10_left_eq : splitChild? row25292Orientation.signs box25292_11_gram10_run0 0 0 2 4 (-107766450789602) false = box25292_11_gram10_left := by decide +kernel

private def box25292_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram10_run0 0 0 2 4 (-107766450789602) true).map Grid.toRows)
private def box25292_11_gram10_right : Option (Grid 12) := box25292_11_gram10_rightRows.map Grid.ofRows
private theorem box25292_11_gram10_right_eq : splitChild? row25292Orientation.signs box25292_11_gram10_run0 0 0 2 4 (-107766450789602) true = box25292_11_gram10_right := by decide +kernel

private def box25292_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram10_left.bind (run row25292Orientation.signs 25 0x21b7b195b541b490b540b176b194b674b0747621b4902140b49742766174b07297417621b274617421747462764271427042))).map Grid.toRows)
private def box25292_11_gram11_run0 : Option (Grid 12) := box25292_11_gram11_run0Rows.map Grid.ofRows
private theorem box25292_11_gram11_run0_eq : (box25292_11_gram10_left.bind (run row25292Orientation.signs 25 0x21b7b195b541b490b540b176b194b674b0747621b4902140b49742766174b07297417621b274617421747462764271427042)) = box25292_11_gram11_run0 := by decide +kernel

private theorem box25292_11_gram11_run : box25292_11_gram10_left.bind (run row25292Orientation.signs 25 0x21b7b195b541b490b540b176b194b674b0747621b4902140b49742766174b07297417621b274617421747462764271427042) = box25292_11_gram11_run0 :=
  box25292_11_gram11_run0_eq

def box25292_11_gram11 : Tree 12 := .close 25 0x21b7b195b541b490b540b176b194b674b0747621b4902140b49742766174b07297417621b274617421747462764271427042
private theorem box25292_11_gram11_checked : box25292_11_gram11.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box25292_11_gram11_run (by decide +kernel)

private def box25292_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram10_right.bind (run row25292Orientation.signs 32 0x407575b450b45094b59354b1b541b4905490b540934075b974b9b0a8b598b376b176b07697b4b694b194b6746174748380739042604271327032a081504142318721762154216321b890b490984097409640914021303210b076a185b6946174b4837483807390426042813271327032b68142318721762185218421b890984096406140213032106174529374836082b372b172b0728042604281327032924082409230213084203210b1a5a185607482318721762132402140))).map Grid.toRows)
private def box25292_11_gram12_run0 : Option (Grid 12) := box25292_11_gram12_run0Rows.map Grid.ofRows
private theorem box25292_11_gram12_run0_eq : (box25292_11_gram10_right.bind (run row25292Orientation.signs 32 0x407575b450b45094b59354b1b541b4905490b540934075b974b9b0a8b598b376b176b07697b4b694b194b6746174748380739042604271327032a081504142318721762154216321b890b490984097409640914021303210b076a185b6946174b4837483807390426042813271327032b68142318721762185218421b890984096406140213032106174529374836082b372b172b0728042604281327032924082409230213084203210b1a5a185607482318721762132402140)) = box25292_11_gram12_run0 := by decide +kernel

private def box25292_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram12_run0.bind (run row25292Orientation.signs 32 0x407575b450b45094b59354b1b541b4905490b540934075b974b9b0a8b598b376b176b07697b4b694b194b6746174748380739042604271327032a081504142318721762154216321b890b490984097409640914021303210b076a185b6946174b4837483807390426042813271327032b6814231872176218521))).map Grid.toRows)
private def box25292_11_gram12_run32 : Option (Grid 12) := box25292_11_gram12_run32Rows.map Grid.ofRows
private theorem box25292_11_gram12_run32_eq : (box25292_11_gram12_run0.bind (run row25292Orientation.signs 32 0x407575b450b45094b59354b1b541b4905490b540934075b974b9b0a8b598b376b176b07697b4b694b194b6746174748380739042604271327032a081504142318721762154216321b890b490984097409640914021303210b076a185b6946174b4837483807390426042813271327032b6814231872176218521)) = box25292_11_gram12_run32 := by decide +kernel

private def box25292_11_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram12_run32.bind (run row25292Orientation.signs 29 0x407575b450b45094b59354b1b541b4905490b540934075b974b9b0a8b598b376b176b07697b4b694b194b6746174748380739042604271327032))).map Grid.toRows)
private def box25292_11_gram12_run64 : Option (Grid 12) := box25292_11_gram12_run64Rows.map Grid.ofRows
private theorem box25292_11_gram12_run64_eq : (box25292_11_gram12_run32.bind (run row25292Orientation.signs 29 0x407575b450b45094b59354b1b541b4905490b540934075b974b9b0a8b598b376b176b07697b4b694b194b6746174748380739042604271327032)) = box25292_11_gram12_run64 := by decide +kernel

private theorem box25292_11_gram12_run : box25292_11_gram10_right.bind (run row25292Orientation.signs 93 0x407575b450b45094b59354b1b541b4905490b540934075b974b9b0a8b598b376b176b07697b4b694b194b6746174748380739042604271327032a081504142318721762154216321b890b490984097409640914021303210b076a185b6946174b4837483807390426042813271327032b68142318721762185218421b890984096406140213032106174529374836082b372b172b0728042604281327032924082409230213084203210b1a5a185607482318721762132402140) = box25292_11_gram12_run64 :=
  run_from_eq row25292Orientation.signs 32 61 0x407575b450b45094b59354b1b541b4905490b540934075b974b9b0a8b598b376b176b07697b4b694b194b6746174748380739042604271327032a081504142318721762154216321b890b490984097409640914021303210b076a185b6946174b4837483807390426042813271327032b68142318721762185218421b890984096406140213032106174529374836082b372b172b0728042604281327032924082409230213084203210b1a5a185607482318721762132402140 box25292_11_gram12_run0_eq (run_from_eq row25292Orientation.signs 32 29 0x407575b450b45094b59354b1b541b4905490b540934075b974b9b0a8b598b376b176b07697b4b694b194b6746174748380739042604271327032a081504142318721762154216321b890b490984097409640914021303210b076a185b6946174b4837483807390426042813271327032b6814231872176218521 box25292_11_gram12_run32_eq (box25292_11_gram12_run64_eq))

def box25292_11_gram12 : Tree 12 := .close 93 0x407575b450b45094b59354b1b541b4905490b540934075b974b9b0a8b598b376b176b07697b4b694b194b6746174748380739042604271327032a081504142318721762154216321b890b490984097409640914021303210b076a185b6946174b4837483807390426042813271327032b68142318721762185218421b890984096406140213032106174529374836082b372b172b0728042604281327032924082409230213084203210b1a5a185607482318721762132402140
private theorem box25292_11_gram12_checked : box25292_11_gram12.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box25292_11_gram12_run (by decide +kernel)

def box25292_11_gram10 : Tree 12 := .split 8 0x54905210504150935491b19093409140 2 4 (-107766450789602) box25292_11_gram11 box25292_11_gram12
private theorem box25292_11_gram10_checked : box25292_11_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box25292_11_gram10_run box25292_11_gram10_left_eq box25292_11_gram10_right_eq box25292_11_gram11_checked box25292_11_gram12_checked

private def box25292_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram9_right.bind (run row25292Orientation.signs 9 0x8510a0515041549350935491b19093409140))).map Grid.toRows)
private def box25292_11_gram13_run0 : Option (Grid 12) := box25292_11_gram13_run0Rows.map Grid.ofRows
private theorem box25292_11_gram13_run0_eq : (box25292_11_gram9_right.bind (run row25292Orientation.signs 9 0x8510a0515041549350935491b19093409140)) = box25292_11_gram13_run0 := by decide +kernel

private theorem box25292_11_gram13_run : box25292_11_gram9_right.bind (run row25292Orientation.signs 9 0x8510a0515041549350935491b19093409140) = box25292_11_gram13_run0 :=
  box25292_11_gram13_run0_eq

private def box25292_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram13_run0 0 0 2 4 (-107766450789602) false).map Grid.toRows)
private def box25292_11_gram13_left : Option (Grid 12) := box25292_11_gram13_leftRows.map Grid.ofRows
private theorem box25292_11_gram13_left_eq : splitChild? row25292Orientation.signs box25292_11_gram13_run0 0 0 2 4 (-107766450789602) false = box25292_11_gram13_left := by decide +kernel

private def box25292_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_11_gram13_run0 0 0 2 4 (-107766450789602) true).map Grid.toRows)
private def box25292_11_gram13_right : Option (Grid 12) := box25292_11_gram13_rightRows.map Grid.ofRows
private theorem box25292_11_gram13_right_eq : splitChild? row25292Orientation.signs box25292_11_gram13_run0 0 0 2 4 (-107766450789602) true = box25292_11_gram13_right := by decide +kernel

private def box25292_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram13_left.bind (run row25292Orientation.signs 32 0x852152802140521085ba50b94276b07482617621b890b4909840b540214042766174b07480737621b4902140b4974276b072974187217621b274617421747462764271427042))).map Grid.toRows)
private def box25292_11_gram14_run0 : Option (Grid 12) := box25292_11_gram14_run0Rows.map Grid.ofRows
private theorem box25292_11_gram14_run0_eq : (box25292_11_gram13_left.bind (run row25292Orientation.signs 32 0x852152802140521085ba50b94276b07482617621b890b4909840b540214042766174b07480737621b4902140b4974276b072974187217621b274617421747462764271427042)) = box25292_11_gram14_run0 := by decide +kernel

private def box25292_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram14_run0.bind (run row25292Orientation.signs 3 0x852152802140))).map Grid.toRows)
private def box25292_11_gram14_run32 : Option (Grid 12) := box25292_11_gram14_run32Rows.map Grid.ofRows
private theorem box25292_11_gram14_run32_eq : (box25292_11_gram14_run0.bind (run row25292Orientation.signs 3 0x852152802140)) = box25292_11_gram14_run32 := by decide +kernel

private theorem box25292_11_gram14_run : box25292_11_gram13_left.bind (run row25292Orientation.signs 35 0x852152802140521085ba50b94276b07482617621b890b4909840b540214042766174b07480737621b4902140b4974276b072974187217621b274617421747462764271427042) = box25292_11_gram14_run32 :=
  run_from_eq row25292Orientation.signs 32 3 0x852152802140521085ba50b94276b07482617621b890b4909840b540214042766174b07480737621b4902140b4974276b072974187217621b274617421747462764271427042 box25292_11_gram14_run0_eq (box25292_11_gram14_run32_eq)

def box25292_11_gram14 : Tree 12 := .close 35 0x852152802140521085ba50b94276b07482617621b890b4909840b540214042766174b07480737621b4902140b4974276b072974187217621b274617421747462764271427042
private theorem box25292_11_gram14_checked : box25292_11_gram14.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box25292_11_gram14_run (by decide +kernel)

private def box25292_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram13_right.bind (run row25292Orientation.signs 32 0xb176b674617474837132b6a1a68187217621b4903210b1a8b0a8a195617474838073b472b172b072813271327032a081423187217621b890a9809840213084203210a185b674617474838073b07281327032a08187217621852182405230213085103210a185529385438042843281329241823132402140))).map Grid.toRows)
private def box25292_11_gram15_run0 : Option (Grid 12) := box25292_11_gram15_run0Rows.map Grid.ofRows
private theorem box25292_11_gram15_run0_eq : (box25292_11_gram13_right.bind (run row25292Orientation.signs 32 0xb176b674617474837132b6a1a68187217621b4903210b1a8b0a8a195617474838073b472b172b072813271327032a081423187217621b890a9809840213084203210a185b674617474838073b07281327032a08187217621852182405230213085103210a185529385438042843281329241823132402140)) = box25292_11_gram15_run0 := by decide +kernel

private def box25292_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram15_run0.bind (run row25292Orientation.signs 28 0xb176b674617474837132b6a1a68187217621b4903210b1a8b0a8a195617474838073b472b172b072813271327032a081423187217621b890))).map Grid.toRows)
private def box25292_11_gram15_run32 : Option (Grid 12) := box25292_11_gram15_run32Rows.map Grid.ofRows
private theorem box25292_11_gram15_run32_eq : (box25292_11_gram15_run0.bind (run row25292Orientation.signs 28 0xb176b674617474837132b6a1a68187217621b4903210b1a8b0a8a195617474838073b472b172b072813271327032a081423187217621b890)) = box25292_11_gram15_run32 := by decide +kernel

private theorem box25292_11_gram15_run : box25292_11_gram13_right.bind (run row25292Orientation.signs 60 0xb176b674617474837132b6a1a68187217621b4903210b1a8b0a8a195617474838073b472b172b072813271327032a081423187217621b890a9809840213084203210a185b674617474838073b07281327032a08187217621852182405230213085103210a185529385438042843281329241823132402140) = box25292_11_gram15_run32 :=
  run_from_eq row25292Orientation.signs 32 28 0xb176b674617474837132b6a1a68187217621b4903210b1a8b0a8a195617474838073b472b172b072813271327032a081423187217621b890a9809840213084203210a185b674617474838073b07281327032a08187217621852182405230213085103210a185529385438042843281329241823132402140 box25292_11_gram15_run0_eq (box25292_11_gram15_run32_eq)

def box25292_11_gram15 : Tree 12 := .close 60 0xb176b674617474837132b6a1a68187217621b4903210b1a8b0a8a195617474838073b472b172b072813271327032a081423187217621b890a9809840213084203210a185b674617474838073b07281327032a08187217621852182405230213085103210a185529385438042843281329241823132402140
private theorem box25292_11_gram15_checked : box25292_11_gram15.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box25292_11_gram15_run (by decide +kernel)

def box25292_11_gram13 : Tree 12 := .split 9 0x8510a0515041549350935491b19093409140 2 4 (-107766450789602) box25292_11_gram14 box25292_11_gram15
private theorem box25292_11_gram13_checked : box25292_11_gram13.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box25292_11_gram13_run box25292_11_gram13_left_eq box25292_11_gram13_right_eq box25292_11_gram14_checked box25292_11_gram15_checked

def box25292_11_gram9 : Tree 12 := .split 5 0x4276b0727621b2749274 0 9 (-9373921704086) box25292_11_gram10 box25292_11_gram13
private theorem box25292_11_gram9_checked : box25292_11_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box25292_11_gram9_run box25292_11_gram9_left_eq box25292_11_gram9_right_eq box25292_11_gram10_checked box25292_11_gram13_checked

private def box25292_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_11_gram8_right.bind (run row25292Orientation.signs 4 0x8261824021408420))).map Grid.toRows)
private def box25292_11_gram16_run0 : Option (Grid 12) := box25292_11_gram16_run0Rows.map Grid.ofRows
private theorem box25292_11_gram16_run0_eq : (box25292_11_gram8_right.bind (run row25292Orientation.signs 4 0x8261824021408420)) = box25292_11_gram16_run0 := by decide +kernel

private theorem box25292_11_gram16_run : box25292_11_gram8_right.bind (run row25292Orientation.signs 4 0x8261824021408420) = box25292_11_gram16_run0 :=
  box25292_11_gram16_run0_eq

def box25292_11_gram16 : Tree 12 := .close 4 0x8261824021408420
private theorem box25292_11_gram16_checked : box25292_11_gram16.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box25292_11_gram16_run (by decide +kernel)

def box25292_11_gram8 : Tree 12 := .split 16 0x4231321082612130321032712130321032712130321032719041918098402130 2 4 (-86302220980055) box25292_11_gram9 box25292_11_gram16
private theorem box25292_11_gram8_checked : box25292_11_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_11_gram8_run box25292_11_gram8_left_eq box25292_11_gram8_right_eq box25292_11_gram9_checked box25292_11_gram16_checked

def box25292_11_gram0 : Tree 12 := .split 7 0x7483807398539043876176317531 0 9 (-51334559333186) box25292_11_gram1 box25292_11_gram8
private theorem box25292_11_gram0_checked : box25292_11_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_11_start = true :=
  Tree.checkToFrom_split_eq box25292_11_gram0_run box25292_11_gram0_left_eq box25292_11_gram0_right_eq box25292_11_gram1_checked box25292_11_gram8_checked

def box25292_11 : CoherenceTree 12 := .box box25292_11_gram0

theorem box25292_11_checked : box25292_11.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box25292_11_gram0)
    box25292_11_start_eq box25292_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
