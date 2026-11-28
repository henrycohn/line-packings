module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27061_13_start : Option (Grid 12) := box27061_13_startRows.map Grid.ofRows
private theorem box27061_13_start_eq : (some (angleStart row27061Pattern row27061Cuts (208590549928640, 208959985835573))) = box27061_13_start := by decide +kernel

private def box27061_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_start.bind (run row27061Orientation.signs 15 0xa89797a832102160b061a041603161a4869465a384a3a653a04390439041))).map Grid.toRows)
private def box27061_13_gram0_run0 : Option (Grid 12) := box27061_13_gram0_run0Rows.map Grid.ofRows
private theorem box27061_13_gram0_run0_eq : (box27061_13_start.bind (run row27061Orientation.signs 15 0xa89797a832102160b061a041603161a4869465a384a3a653a04390439041)) = box27061_13_gram0_run0 := by decide +kernel

private theorem box27061_13_gram0_run : box27061_13_start.bind (run row27061Orientation.signs 15 0xa89797a832102160b061a041603161a4869465a384a3a653a04390439041) = box27061_13_gram0_run0 :=
  box27061_13_gram0_run0_eq

private def box27061_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_13_gram0_run0 0 0 4 11 (-107789984942206) false).map Grid.toRows)
private def box27061_13_gram0_left : Option (Grid 12) := box27061_13_gram0_leftRows.map Grid.ofRows
private theorem box27061_13_gram0_left_eq : splitChild? row27061Orientation.signs box27061_13_gram0_run0 0 0 4 11 (-107789984942206) false = box27061_13_gram0_left := by decide +kernel

private def box27061_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_13_gram0_run0 0 0 4 11 (-107789984942206) true).map Grid.toRows)
private def box27061_13_gram0_right : Option (Grid 12) := box27061_13_gram0_rightRows.map Grid.ofRows
private theorem box27061_13_gram0_right_eq : splitChild? row27061Orientation.signs box27061_13_gram0_run0 0 0 4 11 (-107789984942206) true = box27061_13_gram0_right := by decide +kernel

private def box27061_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram0_left.bind (run row27061Orientation.signs 12 0x40b990b4b4a0a0b4b0949043b4a093b6b3a4b0a4b394b094))).map Grid.toRows)
private def box27061_13_gram1_run0 : Option (Grid 12) := box27061_13_gram1_run0Rows.map Grid.ofRows
private theorem box27061_13_gram1_run0_eq : (box27061_13_gram0_left.bind (run row27061Orientation.signs 12 0x40b990b4b4a0a0b4b0949043b4a093b6b3a4b0a4b394b094)) = box27061_13_gram1_run0 := by decide +kernel

private theorem box27061_13_gram1_run : box27061_13_gram0_left.bind (run row27061Orientation.signs 12 0x40b990b4b4a0a0b4b0949043b4a093b6b3a4b0a4b394b094) = box27061_13_gram1_run0 :=
  box27061_13_gram1_run0_eq

def box27061_13_gram1 : Tree 12 := .close 12 0x40b990b4b4a0a0b4b0949043b4a093b6b3a4b0a4b394b094
private theorem box27061_13_gram1_checked : box27061_13_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_13_gram1_run (by decide +kernel)

private theorem box27061_13_gram2_run : box27061_13_gram0_right.bind (run row27061Orientation.signs 0 0x0) = box27061_13_gram0_right :=
  run_from_zero row27061Orientation.signs 0 box27061_13_gram0_right

private def box27061_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_13_gram0_right 0 0 1 11 (78438981736112) false).map Grid.toRows)
private def box27061_13_gram2_left : Option (Grid 12) := box27061_13_gram2_leftRows.map Grid.ofRows
private theorem box27061_13_gram2_left_eq : splitChild? row27061Orientation.signs box27061_13_gram0_right 0 0 1 11 (78438981736112) false = box27061_13_gram2_left := by decide +kernel

private def box27061_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_13_gram0_right 0 0 1 11 (78438981736112) true).map Grid.toRows)
private def box27061_13_gram2_right : Option (Grid 12) := box27061_13_gram2_rightRows.map Grid.ofRows
private theorem box27061_13_gram2_right_eq : splitChild? row27061Orientation.signs box27061_13_gram0_right 0 0 1 11 (78438981736112) true = box27061_13_gram2_right := by decide +kernel

private def box27061_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1))).map Grid.toRows)
private def box27061_13_gram3_run0 : Option (Grid 12) := box27061_13_gram3_run0Rows.map Grid.ofRows
private theorem box27061_13_gram3_run0_eq : (box27061_13_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1)) = box27061_13_gram3_run0 := by decide +kernel

private theorem box27061_13_gram3_run : box27061_13_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1) = box27061_13_gram3_run0 :=
  box27061_13_gram3_run0_eq

def box27061_13_gram3 : Tree 12 := .close 2 0xb96496b1
private theorem box27061_13_gram3_checked : box27061_13_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_13_gram3_run (by decide +kernel)

private def box27061_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram2_right.bind (run row27061Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27061_13_gram4_run0 : Option (Grid 12) := box27061_13_gram4_run0Rows.map Grid.ofRows
private theorem box27061_13_gram4_run0_eq : (box27061_13_gram2_right.bind (run row27061Orientation.signs 1 0xb261)) = box27061_13_gram4_run0 := by decide +kernel

private theorem box27061_13_gram4_run : box27061_13_gram2_right.bind (run row27061Orientation.signs 1 0xb261) = box27061_13_gram4_run0 :=
  box27061_13_gram4_run0_eq

private def box27061_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_13_gram4_run0 0 0 4 11 (-67736138522267) false).map Grid.toRows)
private def box27061_13_gram4_left : Option (Grid 12) := box27061_13_gram4_leftRows.map Grid.ofRows
private theorem box27061_13_gram4_left_eq : splitChild? row27061Orientation.signs box27061_13_gram4_run0 0 0 4 11 (-67736138522267) false = box27061_13_gram4_left := by decide +kernel

private def box27061_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_13_gram4_run0 0 0 4 11 (-67736138522267) true).map Grid.toRows)
private def box27061_13_gram4_right : Option (Grid 12) := box27061_13_gram4_rightRows.map Grid.ofRows
private theorem box27061_13_gram4_right_eq : splitChild? row27061Orientation.signs box27061_13_gram4_run0 0 0 4 11 (-67736138522267) true = box27061_13_gram4_right := by decide +kernel

private def box27061_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram4_left.bind (run row27061Orientation.signs 3 0x96b4b3a4b394))).map Grid.toRows)
private def box27061_13_gram5_run0 : Option (Grid 12) := box27061_13_gram5_run0Rows.map Grid.ofRows
private theorem box27061_13_gram5_run0_eq : (box27061_13_gram4_left.bind (run row27061Orientation.signs 3 0x96b4b3a4b394)) = box27061_13_gram5_run0 := by decide +kernel

private theorem box27061_13_gram5_run : box27061_13_gram4_left.bind (run row27061Orientation.signs 3 0x96b4b3a4b394) = box27061_13_gram5_run0 :=
  box27061_13_gram5_run0_eq

private def box27061_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_13_gram5_run0 0 0 1 11 (103817326553004) false).map Grid.toRows)
private def box27061_13_gram5_left : Option (Grid 12) := box27061_13_gram5_leftRows.map Grid.ofRows
private theorem box27061_13_gram5_left_eq : splitChild? row27061Orientation.signs box27061_13_gram5_run0 0 0 1 11 (103817326553004) false = box27061_13_gram5_left := by decide +kernel

private def box27061_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_13_gram5_run0 0 0 1 11 (103817326553004) true).map Grid.toRows)
private def box27061_13_gram5_right : Option (Grid 12) := box27061_13_gram5_rightRows.map Grid.ofRows
private theorem box27061_13_gram5_right_eq : splitChild? row27061Orientation.signs box27061_13_gram5_run0 0 0 1 11 (103817326553004) true = box27061_13_gram5_right := by decide +kernel

private def box27061_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram5_left.bind (run row27061Orientation.signs 2 0x90a4a964))).map Grid.toRows)
private def box27061_13_gram6_run0 : Option (Grid 12) := box27061_13_gram6_run0Rows.map Grid.ofRows
private theorem box27061_13_gram6_run0_eq : (box27061_13_gram5_left.bind (run row27061Orientation.signs 2 0x90a4a964)) = box27061_13_gram6_run0 := by decide +kernel

private theorem box27061_13_gram6_run : box27061_13_gram5_left.bind (run row27061Orientation.signs 2 0x90a4a964) = box27061_13_gram6_run0 :=
  box27061_13_gram6_run0_eq

private def box27061_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_13_gram6_run0 0 0 4 11 (-87763061732237) false).map Grid.toRows)
private def box27061_13_gram6_left : Option (Grid 12) := box27061_13_gram6_leftRows.map Grid.ofRows
private theorem box27061_13_gram6_left_eq : splitChild? row27061Orientation.signs box27061_13_gram6_run0 0 0 4 11 (-87763061732237) false = box27061_13_gram6_left := by decide +kernel

private def box27061_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_13_gram6_run0 0 0 4 11 (-87763061732237) true).map Grid.toRows)
private def box27061_13_gram6_right : Option (Grid 12) := box27061_13_gram6_rightRows.map Grid.ofRows
private theorem box27061_13_gram6_right_eq : splitChild? row27061Orientation.signs box27061_13_gram6_run0 0 0 4 11 (-87763061732237) true = box27061_13_gram6_right := by decide +kernel

private def box27061_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram6_left.bind (run row27061Orientation.signs 32 0xa873a8637382a87286728691a29182917681867182719261762132402130321073ba91ba71bab7a9b3a997a882a742b632b671a56394a194a8938163a9b196b1ba918691a290a1402130b210321075a992b632b6a0b461a46394b094a964ba539140213032b6a6b496b4a3b493b490b4b3a4b0a4b394b094))).map Grid.toRows)
private def box27061_13_gram7_run0 : Option (Grid 12) := box27061_13_gram7_run0Rows.map Grid.ofRows
private theorem box27061_13_gram7_run0_eq : (box27061_13_gram6_left.bind (run row27061Orientation.signs 32 0xa873a8637382a87286728691a29182917681867182719261762132402130321073ba91ba71bab7a9b3a997a882a742b632b671a56394a194a8938163a9b196b1ba918691a290a1402130b210321075a992b632b6a0b461a46394b094a964ba539140213032b6a6b496b4a3b493b490b4b3a4b0a4b394b094)) = box27061_13_gram7_run0 := by decide +kernel

private def box27061_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram7_run0.bind (run row27061Orientation.signs 28 0xa873a8637382a87286728691a29182917681867182719261762132402130321073ba91ba71bab7a9b3a997a882a742b632b671a56394a194))).map Grid.toRows)
private def box27061_13_gram7_run32 : Option (Grid 12) := box27061_13_gram7_run32Rows.map Grid.ofRows
private theorem box27061_13_gram7_run32_eq : (box27061_13_gram7_run0.bind (run row27061Orientation.signs 28 0xa873a8637382a87286728691a29182917681867182719261762132402130321073ba91ba71bab7a9b3a997a882a742b632b671a56394a194)) = box27061_13_gram7_run32 := by decide +kernel

private theorem box27061_13_gram7_run : box27061_13_gram6_left.bind (run row27061Orientation.signs 60 0xa873a8637382a87286728691a29182917681867182719261762132402130321073ba91ba71bab7a9b3a997a882a742b632b671a56394a194a8938163a9b196b1ba918691a290a1402130b210321075a992b632b6a0b461a46394b094a964ba539140213032b6a6b496b4a3b493b490b4b3a4b0a4b394b094) = box27061_13_gram7_run32 :=
  run_from_eq row27061Orientation.signs 32 28 0xa873a8637382a87286728691a29182917681867182719261762132402130321073ba91ba71bab7a9b3a997a882a742b632b671a56394a194a8938163a9b196b1ba918691a290a1402130b210321075a992b632b6a0b461a46394b094a964ba539140213032b6a6b496b4a3b493b490b4b3a4b0a4b394b094 box27061_13_gram7_run0_eq (box27061_13_gram7_run32_eq)

def box27061_13_gram7 : Tree 12 := .close 60 0xa873a8637382a87286728691a29182917681867182719261762132402130321073ba91ba71bab7a9b3a997a882a742b632b671a56394a194a8938163a9b196b1ba918691a290a1402130b210321075a992b632b6a0b461a46394b094a964ba539140213032b6a6b496b4a3b493b490b4b3a4b0a4b394b094
private theorem box27061_13_gram7_checked : box27061_13_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27061_13_gram7_run (by decide +kernel)

private def box27061_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram6_right.bind (run row27061Orientation.signs 13 0x10b990b4b094b143914390b1b041914093b490b4b394b043b341))).map Grid.toRows)
private def box27061_13_gram8_run0 : Option (Grid 12) := box27061_13_gram8_run0Rows.map Grid.ofRows
private theorem box27061_13_gram8_run0_eq : (box27061_13_gram6_right.bind (run row27061Orientation.signs 13 0x10b990b4b094b143914390b1b041914093b490b4b394b043b341)) = box27061_13_gram8_run0 := by decide +kernel

private theorem box27061_13_gram8_run : box27061_13_gram6_right.bind (run row27061Orientation.signs 13 0x10b990b4b094b143914390b1b041914093b490b4b394b043b341) = box27061_13_gram8_run0 :=
  box27061_13_gram8_run0_eq

def box27061_13_gram8 : Tree 12 := .close 13 0x10b990b4b094b143914390b1b041914093b490b4b394b043b341
private theorem box27061_13_gram8_checked : box27061_13_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27061_13_gram8_run (by decide +kernel)

def box27061_13_gram6 : Tree 12 := .split 2 0x90a4a964 4 11 (-87763061732237) box27061_13_gram7 box27061_13_gram8
private theorem box27061_13_gram6_checked : box27061_13_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box27061_13_gram6_run box27061_13_gram6_left_eq box27061_13_gram6_right_eq box27061_13_gram7_checked box27061_13_gram8_checked

private def box27061_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram5_right.bind (run row27061Orientation.signs 32 0x806380a260a2a092a872a6429042a8328032a2918291928192614231862163212130321082a7a287a194a964a8638163a653a2918291536192613261862163216021924042302130321082a765b1a2918291926132619240423021303210b165a194a96465b1326121303210b16565b1326121303210b16586913261a041213092b632b6a1b561b5b261))).map Grid.toRows)
private def box27061_13_gram9_run0 : Option (Grid 12) := box27061_13_gram9_run0Rows.map Grid.ofRows
private theorem box27061_13_gram9_run0_eq : (box27061_13_gram5_right.bind (run row27061Orientation.signs 32 0x806380a260a2a092a872a6429042a8328032a2918291928192614231862163212130321082a7a287a194a964a8638163a653a2918291536192613261862163216021924042302130321082a765b1a2918291926132619240423021303210b165a194a96465b1326121303210b16565b1326121303210b16586913261a041213092b632b6a1b561b5b261)) = box27061_13_gram9_run0 := by decide +kernel

private def box27061_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram9_run0.bind (run row27061Orientation.signs 32 0x806380a260a2a092a872a6429042a8328032a2918291928192614231862163212130321082a7a287a194a964a8638163a653a29182915361926132618621632160219240423021303210))).map Grid.toRows)
private def box27061_13_gram9_run32 : Option (Grid 12) := box27061_13_gram9_run32Rows.map Grid.ofRows
private theorem box27061_13_gram9_run32_eq : (box27061_13_gram9_run0.bind (run row27061Orientation.signs 32 0x806380a260a2a092a872a6429042a8328032a2918291928192614231862163212130321082a7a287a194a964a8638163a653a29182915361926132618621632160219240423021303210)) = box27061_13_gram9_run32 := by decide +kernel

private def box27061_13_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram9_run32.bind (run row27061Orientation.signs 5 0x806380a260a2a092a872))).map Grid.toRows)
private def box27061_13_gram9_run64 : Option (Grid 12) := box27061_13_gram9_run64Rows.map Grid.ofRows
private theorem box27061_13_gram9_run64_eq : (box27061_13_gram9_run32.bind (run row27061Orientation.signs 5 0x806380a260a2a092a872)) = box27061_13_gram9_run64 := by decide +kernel

private theorem box27061_13_gram9_run : box27061_13_gram5_right.bind (run row27061Orientation.signs 69 0x806380a260a2a092a872a6429042a8328032a2918291928192614231862163212130321082a7a287a194a964a8638163a653a2918291536192613261862163216021924042302130321082a765b1a2918291926132619240423021303210b165a194a96465b1326121303210b16565b1326121303210b16586913261a041213092b632b6a1b561b5b261) = box27061_13_gram9_run64 :=
  run_from_eq row27061Orientation.signs 32 37 0x806380a260a2a092a872a6429042a8328032a2918291928192614231862163212130321082a7a287a194a964a8638163a653a2918291536192613261862163216021924042302130321082a765b1a2918291926132619240423021303210b165a194a96465b1326121303210b16565b1326121303210b16586913261a041213092b632b6a1b561b5b261 box27061_13_gram9_run0_eq (run_from_eq row27061Orientation.signs 32 5 0x806380a260a2a092a872a6429042a8328032a2918291928192614231862163212130321082a7a287a194a964a8638163a653a29182915361926132618621632160219240423021303210 box27061_13_gram9_run32_eq (box27061_13_gram9_run64_eq))

def box27061_13_gram9 : Tree 12 := .close 69 0x806380a260a2a092a872a6429042a8328032a2918291928192614231862163212130321082a7a287a194a964a8638163a653a2918291536192613261862163216021924042302130321082a765b1a2918291926132619240423021303210b165a194a96465b1326121303210b16565b1326121303210b16586913261a041213092b632b6a1b561b5b261
private theorem box27061_13_gram9_checked : box27061_13_gram9.checkToFrom row27061Orientation.signs (fun _ => false) box27061_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box27061_13_gram9_run (by decide +kernel)

def box27061_13_gram5 : Tree 12 := .split 3 0x96b4b3a4b394 1 11 (103817326553004) box27061_13_gram6 box27061_13_gram9
private theorem box27061_13_gram5_checked : box27061_13_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_13_gram5_run box27061_13_gram5_left_eq box27061_13_gram5_right_eq box27061_13_gram6_checked box27061_13_gram9_checked

private def box27061_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_13_gram4_right.bind (run row27061Orientation.signs 2 0xb49696b4))).map Grid.toRows)
private def box27061_13_gram10_run0 : Option (Grid 12) := box27061_13_gram10_run0Rows.map Grid.ofRows
private theorem box27061_13_gram10_run0_eq : (box27061_13_gram4_right.bind (run row27061Orientation.signs 2 0xb49696b4)) = box27061_13_gram10_run0 := by decide +kernel

private theorem box27061_13_gram10_run : box27061_13_gram4_right.bind (run row27061Orientation.signs 2 0xb49696b4) = box27061_13_gram10_run0 :=
  box27061_13_gram10_run0_eq

def box27061_13_gram10 : Tree 12 := .close 2 0xb49696b4
private theorem box27061_13_gram10_checked : box27061_13_gram10.checkToFrom row27061Orientation.signs (fun _ => false) box27061_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_13_gram10_run (by decide +kernel)

def box27061_13_gram4 : Tree 12 := .split 1 0xb261 4 11 (-67736138522267) box27061_13_gram5 box27061_13_gram10
private theorem box27061_13_gram4_checked : box27061_13_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_13_gram4_run box27061_13_gram4_left_eq box27061_13_gram4_right_eq box27061_13_gram5_checked box27061_13_gram10_checked

def box27061_13_gram2 : Tree 12 := .split 0 0x0 1 11 (78438981736112) box27061_13_gram3 box27061_13_gram4
private theorem box27061_13_gram2_checked : box27061_13_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_13_gram2_run box27061_13_gram2_left_eq box27061_13_gram2_right_eq box27061_13_gram3_checked box27061_13_gram4_checked

def box27061_13_gram0 : Tree 12 := .split 15 0xa89797a832102160b061a041603161a4869465a384a3a653a04390439041 4 11 (-107789984942206) box27061_13_gram1 box27061_13_gram2
private theorem box27061_13_gram0_checked : box27061_13_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_13_start = true :=
  Tree.checkToFrom_split_eq box27061_13_gram0_run box27061_13_gram0_left_eq box27061_13_gram0_right_eq box27061_13_gram1_checked box27061_13_gram2_checked

def box27061_13 : CoherenceTree 12 := .box box27061_13_gram0

theorem box27061_13_checked : box27061_13.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27061_13_gram0)
    box27061_13_start_eq box27061_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
