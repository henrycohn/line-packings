module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box16955_8_start : Option (Grid 12) := box16955_8_startRows.map Grid.ofRows
private theorem box16955_8_start_eq : (some (angleStart row16955Pattern row16955Cuts (207112806300908, 207482242207841))) = box16955_8_start := by decide +kernel

private def box16955_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_start.bind (run row16955Orientation.signs 5 0x40212140a8b665425142))).map Grid.toRows)
private def box16955_8_gram0_run0 : Option (Grid 12) := box16955_8_gram0_run0Rows.map Grid.ofRows
private theorem box16955_8_gram0_run0_eq : (box16955_8_start.bind (run row16955Orientation.signs 5 0x40212140a8b665425142)) = box16955_8_gram0_run0 := by decide +kernel

private theorem box16955_8_gram0_run : box16955_8_start.bind (run row16955Orientation.signs 5 0x40212140a8b665425142) = box16955_8_gram0_run0 :=
  box16955_8_gram0_run0_eq

private def box16955_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_8_gram0_run0 0 0 0 4 (69109507392352) false).map Grid.toRows)
private def box16955_8_gram0_left : Option (Grid 12) := box16955_8_gram0_leftRows.map Grid.ofRows
private theorem box16955_8_gram0_left_eq : splitChild? row16955Orientation.signs box16955_8_gram0_run0 0 0 0 4 (69109507392352) false = box16955_8_gram0_left := by decide +kernel

private def box16955_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_8_gram0_run0 0 0 0 4 (69109507392352) true).map Grid.toRows)
private def box16955_8_gram0_right : Option (Grid 12) := box16955_8_gram0_rightRows.map Grid.ofRows
private theorem box16955_8_gram0_right_eq : splitChild? row16955Orientation.signs box16955_8_gram0_run0 0 0 0 4 (69109507392352) true = box16955_8_gram0_right := by decide +kernel

private def box16955_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064))).map Grid.toRows)
private def box16955_8_gram1_run0 : Option (Grid 12) := box16955_8_gram1_run0Rows.map Grid.ofRows
private theorem box16955_8_gram1_run0_eq : (box16955_8_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064)) = box16955_8_gram1_run0 := by decide +kernel

private theorem box16955_8_gram1_run : box16955_8_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064) = box16955_8_gram1_run0 :=
  box16955_8_gram1_run0_eq

private def box16955_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_8_gram1_run0 0 0 0 4 (46213457127133) false).map Grid.toRows)
private def box16955_8_gram1_left : Option (Grid 12) := box16955_8_gram1_leftRows.map Grid.ofRows
private theorem box16955_8_gram1_left_eq : splitChild? row16955Orientation.signs box16955_8_gram1_run0 0 0 0 4 (46213457127133) false = box16955_8_gram1_left := by decide +kernel

private def box16955_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_8_gram1_run0 0 0 0 4 (46213457127133) true).map Grid.toRows)
private def box16955_8_gram1_right : Option (Grid 12) := box16955_8_gram1_rightRows.map Grid.ofRows
private theorem box16955_8_gram1_right_eq : splitChild? row16955Orientation.signs box16955_8_gram1_run0 0 0 0 4 (46213457127133) true = box16955_8_gram1_right := by decide +kernel

private def box16955_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram1_left.bind (run row16955Orientation.signs 7 0xa2545497b096a08660727042a041))).map Grid.toRows)
private def box16955_8_gram2_run0 : Option (Grid 12) := box16955_8_gram2_run0Rows.map Grid.ofRows
private theorem box16955_8_gram2_run0_eq : (box16955_8_gram1_left.bind (run row16955Orientation.signs 7 0xa2545497b096a08660727042a041)) = box16955_8_gram2_run0 := by decide +kernel

private theorem box16955_8_gram2_run : box16955_8_gram1_left.bind (run row16955Orientation.signs 7 0xa2545497b096a08660727042a041) = box16955_8_gram2_run0 :=
  box16955_8_gram2_run0_eq

private def box16955_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_8_gram2_run0 0 0 0 4 (34765431994523) false).map Grid.toRows)
private def box16955_8_gram2_left : Option (Grid 12) := box16955_8_gram2_leftRows.map Grid.ofRows
private theorem box16955_8_gram2_left_eq : splitChild? row16955Orientation.signs box16955_8_gram2_run0 0 0 0 4 (34765431994523) false = box16955_8_gram2_left := by decide +kernel

private def box16955_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_8_gram2_run0 0 0 0 4 (34765431994523) true).map Grid.toRows)
private def box16955_8_gram2_right : Option (Grid 12) := box16955_8_gram2_rightRows.map Grid.ofRows
private theorem box16955_8_gram2_right_eq : splitChild? row16955Orientation.signs box16955_8_gram2_run0 0 0 0 4 (34765431994523) true = box16955_8_gram2_right := by decide +kernel

private def box16955_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram2_left.bind (run row16955Orientation.signs 32 0x42bab286a295b2a48271b690b4909460a940b240a2409240b2a6b0a6b086b08390438072a042b4609460b0a6b3867164a25390436072614270428271a3419460a34063403240a140614021404310))).map Grid.toRows)
private def box16955_8_gram3_run0 : Option (Grid 12) := box16955_8_gram3_run0Rows.map Grid.ofRows
private theorem box16955_8_gram3_run0_eq : (box16955_8_gram2_left.bind (run row16955Orientation.signs 32 0x42bab286a295b2a48271b690b4909460a940b240a2409240b2a6b0a6b086b08390438072a042b4609460b0a6b3867164a25390436072614270428271a3419460a34063403240a140614021404310)) = box16955_8_gram3_run0 := by decide +kernel

private def box16955_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram3_run0.bind (run row16955Orientation.signs 7 0x42bab286a295b2a48271b690b490))).map Grid.toRows)
private def box16955_8_gram3_run32 : Option (Grid 12) := box16955_8_gram3_run32Rows.map Grid.ofRows
private theorem box16955_8_gram3_run32_eq : (box16955_8_gram3_run0.bind (run row16955Orientation.signs 7 0x42bab286a295b2a48271b690b490)) = box16955_8_gram3_run32 := by decide +kernel

private theorem box16955_8_gram3_run : box16955_8_gram2_left.bind (run row16955Orientation.signs 39 0x42bab286a295b2a48271b690b4909460a940b240a2409240b2a6b0a6b086b08390438072a042b4609460b0a6b3867164a25390436072614270428271a3419460a34063403240a140614021404310) = box16955_8_gram3_run32 :=
  run_from_eq row16955Orientation.signs 32 7 0x42bab286a295b2a48271b690b4909460a940b240a2409240b2a6b0a6b086b08390438072a042b4609460b0a6b3867164a25390436072614270428271a3419460a34063403240a140614021404310 box16955_8_gram3_run0_eq (box16955_8_gram3_run32_eq)

def box16955_8_gram3 : Tree 12 := .close 39 0x42bab286a295b2a48271b690b4909460a940b240a2409240b2a6b0a6b086b08390438072a042b4609460b0a6b3867164a25390436072614270428271a3419460a34063403240a140614021404310
private theorem box16955_8_gram3_checked : box16955_8_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box16955_8_gram3_run (by decide +kernel)

private def box16955_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram2_right.bind (run row16955Orientation.signs 23 0xa25454a3a243a382a8328271a321a340a186a0867164a25460726142704254326132a34163403240614021404310))).map Grid.toRows)
private def box16955_8_gram4_run0 : Option (Grid 12) := box16955_8_gram4_run0Rows.map Grid.ofRows
private theorem box16955_8_gram4_run0_eq : (box16955_8_gram2_right.bind (run row16955Orientation.signs 23 0xa25454a3a243a382a8328271a321a340a186a0867164a25460726142704254326132a34163403240614021404310)) = box16955_8_gram4_run0 := by decide +kernel

private theorem box16955_8_gram4_run : box16955_8_gram2_right.bind (run row16955Orientation.signs 23 0xa25454a3a243a382a8328271a321a340a186a0867164a25460726142704254326132a34163403240614021404310) = box16955_8_gram4_run0 :=
  box16955_8_gram4_run0_eq

def box16955_8_gram4 : Tree 12 := .close 23 0xa25454a3a243a382a8328271a321a340a186a0867164a25460726142704254326132a34163403240614021404310
private theorem box16955_8_gram4_checked : box16955_8_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_8_gram4_run (by decide +kernel)

def box16955_8_gram2 : Tree 12 := .split 7 0xa2545497b096a08660727042a041 0 4 (34765431994523) box16955_8_gram3 box16955_8_gram4
private theorem box16955_8_gram2_checked : box16955_8_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_8_gram2_run box16955_8_gram2_left_eq box16955_8_gram2_right_eq box16955_8_gram3_checked box16955_8_gram4_checked

private def box16955_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram1_right.bind (run row16955Orientation.signs 32 0x9043504385ba54978132827197609460b2957164b493b5639243904361428571659094609260b397857261726072654273426342714270425042543251328271324021404310))).map Grid.toRows)
private def box16955_8_gram5_run0 : Option (Grid 12) := box16955_8_gram5_run0Rows.map Grid.ofRows
private theorem box16955_8_gram5_run0_eq : (box16955_8_gram1_right.bind (run row16955Orientation.signs 32 0x9043504385ba54978132827197609460b2957164b493b5639243904361428571659094609260b397857261726072654273426342714270425042543251328271324021404310)) = box16955_8_gram5_run0 := by decide +kernel

private def box16955_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram5_run0.bind (run row16955Orientation.signs 3 0x9043504385ba))).map Grid.toRows)
private def box16955_8_gram5_run32 : Option (Grid 12) := box16955_8_gram5_run32Rows.map Grid.ofRows
private theorem box16955_8_gram5_run32_eq : (box16955_8_gram5_run0.bind (run row16955Orientation.signs 3 0x9043504385ba)) = box16955_8_gram5_run32 := by decide +kernel

private theorem box16955_8_gram5_run : box16955_8_gram1_right.bind (run row16955Orientation.signs 35 0x9043504385ba54978132827197609460b2957164b493b5639243904361428571659094609260b397857261726072654273426342714270425042543251328271324021404310) = box16955_8_gram5_run32 :=
  run_from_eq row16955Orientation.signs 32 3 0x9043504385ba54978132827197609460b2957164b493b5639243904361428571659094609260b397857261726072654273426342714270425042543251328271324021404310 box16955_8_gram5_run0_eq (box16955_8_gram5_run32_eq)

private def box16955_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_8_gram5_run32 0 0 0 4 (57661482259742) false).map Grid.toRows)
private def box16955_8_gram5_left : Option (Grid 12) := box16955_8_gram5_leftRows.map Grid.ofRows
private theorem box16955_8_gram5_left_eq : splitChild? row16955Orientation.signs box16955_8_gram5_run32 0 0 0 4 (57661482259742) false = box16955_8_gram5_left := by decide +kernel

private def box16955_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_8_gram5_run32 0 0 0 4 (57661482259742) true).map Grid.toRows)
private def box16955_8_gram5_right : Option (Grid 12) := box16955_8_gram5_rightRows.map Grid.ofRows
private theorem box16955_8_gram5_right_eq : splitChild? row16955Orientation.signs box16955_8_gram5_run32 0 0 0 4 (57661482259742) true = box16955_8_gram5_right := by decide +kernel

private def box16955_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram5_left.bind (run row16955Orientation.signs 24 0x32b8b397328782b6b795b295b583b283b563924375626542b34273428532543282716590976094609260324021404310))).map Grid.toRows)
private def box16955_8_gram6_run0 : Option (Grid 12) := box16955_8_gram6_run0Rows.map Grid.ofRows
private theorem box16955_8_gram6_run0_eq : (box16955_8_gram5_left.bind (run row16955Orientation.signs 24 0x32b8b397328782b6b795b295b583b283b563924375626542b34273428532543282716590976094609260324021404310)) = box16955_8_gram6_run0 := by decide +kernel

private theorem box16955_8_gram6_run : box16955_8_gram5_left.bind (run row16955Orientation.signs 24 0x32b8b397328782b6b795b295b583b283b563924375626542b34273428532543282716590976094609260324021404310) = box16955_8_gram6_run0 :=
  box16955_8_gram6_run0_eq

def box16955_8_gram6 : Tree 12 := .close 24 0x32b8b397328782b6b795b295b583b283b563924375626542b34273428532543282716590976094609260324021404310
private theorem box16955_8_gram6_checked : box16955_8_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box16955_8_gram6_run (by decide +kernel)

private def box16955_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram5_right.bind (run row16955Orientation.signs 15 0x32b8b397328782b6b286b795b295b283b5639243b3427342634232404310))).map Grid.toRows)
private def box16955_8_gram7_run0 : Option (Grid 12) := box16955_8_gram7_run0Rows.map Grid.ofRows
private theorem box16955_8_gram7_run0_eq : (box16955_8_gram5_right.bind (run row16955Orientation.signs 15 0x32b8b397328782b6b286b795b295b283b5639243b3427342634232404310)) = box16955_8_gram7_run0 := by decide +kernel

private theorem box16955_8_gram7_run : box16955_8_gram5_right.bind (run row16955Orientation.signs 15 0x32b8b397328782b6b286b795b295b283b5639243b3427342634232404310) = box16955_8_gram7_run0 :=
  box16955_8_gram7_run0_eq

def box16955_8_gram7 : Tree 12 := .close 15 0x32b8b397328782b6b286b795b295b283b5639243b3427342634232404310
private theorem box16955_8_gram7_checked : box16955_8_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box16955_8_gram7_run (by decide +kernel)

def box16955_8_gram5 : Tree 12 := .split 35 0x9043504385ba54978132827197609460b2957164b493b5639243904361428571659094609260b397857261726072654273426342714270425042543251328271324021404310 0 4 (57661482259742) box16955_8_gram6 box16955_8_gram7
private theorem box16955_8_gram5_checked : box16955_8_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box16955_8_gram5_run box16955_8_gram5_left_eq box16955_8_gram5_right_eq box16955_8_gram6_checked box16955_8_gram7_checked

def box16955_8_gram1 : Tree 12 := .split 2 0xa1867064 0 4 (46213457127133) box16955_8_gram2 box16955_8_gram5
private theorem box16955_8_gram1_checked : box16955_8_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_8_gram1_run box16955_8_gram1_left_eq box16955_8_gram1_right_eq box16955_8_gram2_checked box16955_8_gram5_checked

private def box16955_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram0_right.bind (run row16955Orientation.signs 23 0x97609460b39773647164607261427042402163402140431040216590214070649143617260425042402121404310))).map Grid.toRows)
private def box16955_8_gram8_run0 : Option (Grid 12) := box16955_8_gram8_run0Rows.map Grid.ofRows
private theorem box16955_8_gram8_run0_eq : (box16955_8_gram0_right.bind (run row16955Orientation.signs 23 0x97609460b39773647164607261427042402163402140431040216590214070649143617260425042402121404310)) = box16955_8_gram8_run0 := by decide +kernel

private theorem box16955_8_gram8_run : box16955_8_gram0_right.bind (run row16955Orientation.signs 23 0x97609460b39773647164607261427042402163402140431040216590214070649143617260425042402121404310) = box16955_8_gram8_run0 :=
  box16955_8_gram8_run0_eq

private def box16955_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_8_gram8_run0 0 0 0 4 (85946636903451) false).map Grid.toRows)
private def box16955_8_gram8_left : Option (Grid 12) := box16955_8_gram8_leftRows.map Grid.ofRows
private theorem box16955_8_gram8_left_eq : splitChild? row16955Orientation.signs box16955_8_gram8_run0 0 0 0 4 (85946636903451) false = box16955_8_gram8_left := by decide +kernel

private def box16955_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_8_gram8_run0 0 0 0 4 (85946636903451) true).map Grid.toRows)
private def box16955_8_gram8_right : Option (Grid 12) := box16955_8_gram8_rightRows.map Grid.ofRows
private theorem box16955_8_gram8_right_eq : splitChild? row16955Orientation.signs box16955_8_gram8_run0 0 0 0 4 (85946636903451) true = box16955_8_gram8_right := by decide +kernel

private def box16955_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram8_left.bind (run row16955Orientation.signs 18 0x32b8b397b386b795b295b283b56392437342634282719231946063403240914021404310))).map Grid.toRows)
private def box16955_8_gram9_run0 : Option (Grid 12) := box16955_8_gram9_run0Rows.map Grid.ofRows
private theorem box16955_8_gram9_run0_eq : (box16955_8_gram8_left.bind (run row16955Orientation.signs 18 0x32b8b397b386b795b295b283b56392437342634282719231946063403240914021404310)) = box16955_8_gram9_run0 := by decide +kernel

private theorem box16955_8_gram9_run : box16955_8_gram8_left.bind (run row16955Orientation.signs 18 0x32b8b397b386b795b295b283b56392437342634282719231946063403240914021404310) = box16955_8_gram9_run0 :=
  box16955_8_gram9_run0_eq

def box16955_8_gram9 : Tree 12 := .close 18 0x32b8b397b386b795b295b283b56392437342634282719231946063403240914021404310
private theorem box16955_8_gram9_checked : box16955_8_gram9.checkToFrom row16955Orientation.signs (fun _ => false) box16955_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box16955_8_gram9_run (by decide +kernel)

private def box16955_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_8_gram8_right.bind (run row16955Orientation.signs 13 0x32b8b396b386b2959254b283b563924363428271324021404310))).map Grid.toRows)
private def box16955_8_gram10_run0 : Option (Grid 12) := box16955_8_gram10_run0Rows.map Grid.ofRows
private theorem box16955_8_gram10_run0_eq : (box16955_8_gram8_right.bind (run row16955Orientation.signs 13 0x32b8b396b386b2959254b283b563924363428271324021404310)) = box16955_8_gram10_run0 := by decide +kernel

private theorem box16955_8_gram10_run : box16955_8_gram8_right.bind (run row16955Orientation.signs 13 0x32b8b396b386b2959254b283b563924363428271324021404310) = box16955_8_gram10_run0 :=
  box16955_8_gram10_run0_eq

def box16955_8_gram10 : Tree 12 := .close 13 0x32b8b396b386b2959254b283b563924363428271324021404310
private theorem box16955_8_gram10_checked : box16955_8_gram10.checkToFrom row16955Orientation.signs (fun _ => false) box16955_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box16955_8_gram10_run (by decide +kernel)

def box16955_8_gram8 : Tree 12 := .split 23 0x97609460b39773647164607261427042402163402140431040216590214070649143617260425042402121404310 0 4 (85946636903451) box16955_8_gram9 box16955_8_gram10
private theorem box16955_8_gram8_checked : box16955_8_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_8_gram8_run box16955_8_gram8_left_eq box16955_8_gram8_right_eq box16955_8_gram9_checked box16955_8_gram10_checked

def box16955_8_gram0 : Tree 12 := .split 5 0x40212140a8b665425142 0 4 (69109507392352) box16955_8_gram1 box16955_8_gram8
private theorem box16955_8_gram0_checked : box16955_8_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_8_start = true :=
  Tree.checkToFrom_split_eq box16955_8_gram0_run box16955_8_gram0_left_eq box16955_8_gram0_right_eq box16955_8_gram1_checked box16955_8_gram8_checked

def box16955_8 : CoherenceTree 12 := .box box16955_8_gram0

theorem box16955_8_checked : box16955_8.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box16955_8_gram0)
    box16955_8_start_eq box16955_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
